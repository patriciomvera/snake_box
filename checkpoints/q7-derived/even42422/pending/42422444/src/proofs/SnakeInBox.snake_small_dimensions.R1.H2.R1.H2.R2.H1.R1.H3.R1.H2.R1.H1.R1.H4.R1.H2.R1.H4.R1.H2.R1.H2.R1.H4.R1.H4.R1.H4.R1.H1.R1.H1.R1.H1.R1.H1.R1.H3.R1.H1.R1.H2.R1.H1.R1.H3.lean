import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s18409 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 9371954915616207143002) (lf 548883) (lf 548883)) (node (lf 16040583343) (lf 101166210596902) (lf 16040583343) (lf 16040583343)) (lf 12765570287955625001034) (lf 3424597)) (node (node (lf 1204243) (lf 1130517866417356832) (lf 1204243) (lf 1204243)) (lf 864795044787617948) (lf 1892455) (lf 100066027552796)) (node (node (lf 121506840682637) (lf 5903624713299868942348) (lf 121506840682637) (lf 121506840682637)) (lf 1630279) (lf 2023635) (lf 119858981978166)) (node (node (lf 1026915284114751620) (lf 936849887495585812) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 696403) (lf 140204511707326) (lf 8486511180285328752694))) (node (node (node (lf 1613957) (lf 1130496974353940492) (lf 1613957) (lf 1613957)) (node (lf 12282388627) (lf 882809992917844030) (lf 12282388627) (lf 12282388627)) (lf 6241820701) (lf 3375461)) (node (node (lf 116558232961156) (lf 1130514568285077542) (lf 116558232961156) (lf 116558232961156)) (lf 105015911309471) (lf 1892553) (lf 8043645193033766928412)) (node (node (lf 6375596055) (lf 7231817308207136849932) (lf 6375596055) (lf 6375596055)) (lf 14027399367) (lf 8523817079) (lf 119859653066816)) (node (node (lf 3959791659) (lf 6051252716781923729434) (lf 3959791659) (lf 3959791659)) (lf 117112149942421) (lf 3260687) (lf 9371954898024021098554))) (node (node (node (lf 95117487743109) (lf 137998642167828) (lf 95117487743109) (lf 95117487743109)) (node (lf 9076626847213796245654) (lf 7674755370644922777670) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 53332690018385) (lf 3359091)) (node (node (lf 1269787) (lf 1130534360165761072) (lf 1269787) (lf 1269787)) (lf 106115691421857) (lf 1630363544824922154) (lf 102266124582956)) (node (node (lf 123705863954589) (lf 7969786150348663422988) (lf 123705863954589) (lf 123705863954589)) (lf 120410416439491) (lf 2039929) (lf 119860995244116)) (node (node (lf 11068532857727317475340) (lf 7969885240535582031904) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 729173) (lf 3522857) (lf 136352864600136))) (node (node (node (lf 2214731789) (lf 138001058578458) (lf 2214731789) (lf 2214731789)) (lf 1414162721943142426) (lf 827491) (lf 3441021)) (node (node (lf 981886983952621714) (lf 1130514570432561222) (lf 981886983952621714) (lf 981886983952621714)) (lf 14161600707) (lf 1958097) (lf 8486340038001930223660)) (node (node (lf 11476967587) (lf 7231844334202947633172) (lf 11476967587) (lf 11476967587)) (lf 14027448523) (lf 2007261) (lf 139653278580836)) (node (node (lf 7449485359) (lf 972878685588357156) (lf 7449485359) (lf 7449485359)) (lf 136904298930389) (lf 3440961) (lf 126458870415456)))) (node (node (node (node (lf 1597573) (lf 9371981940512506298464) (lf 1597573) (lf 1597573)) (node (lf 106114751783085) (lf 828759099868315690) (lf 106114751783085) (lf 106114751783085)) (lf 121510733373595) (lf 3490135)) (node (node (lf 14161191059) (lf 1130534359092019232) (lf 14161191059) (lf 14161191059)) (lf 69823350956087) (lf 13208400238163494748198) (lf 119857237147676)) (node (node (lf 8117414157133615939724) (lf 6493920523659648335884) (lf 8117414157133615939724) (lf 8117414157133615939724)) (lf 1035941177416278210) (lf 2056371) (lf 139650191573046)) (node (node (lf 6912663591) (lf 828750302432985110) (lf 6912663591) (lf 6912663591)) (lf 14295916739) (lf 3318163) (lf 9371981917422762115126))) (node (node (node (lf 11074183301) (lf 1130514566540247052) (lf 11074183301) (lf 11074183301)) (node (lf 34638307680295) (lf 972885284000301124) (lf 34638307680295) (lf 34638307680295)) (lf 14832853149) (lf 3506533)) (node (node (lf 10604437650) (lf 1130507971483648042) (lf 10604437650) (lf 10604437650)) (lf 140200551833775) (lf 16711983305) (lf 116558702215196)) (node (node (lf 10671579287) (lf 828750301761896460) (lf 10671579287) (lf 10671579287)) (lf 1646791) (lf 8523800679) (lf 136352327729216)) (node (node (lf 102815948431523) (lf 7674566195271317061658) (lf 102815948431523) (lf 102815948431523)) (lf 9003002017000365523092) (lf 3162395) (lf 116561118134336))) (node (node (node (lf 85771571798148) (lf 134702523662358) (lf 85771571798148) (lf 85771571798148)) (node (lf 12886417590) (lf 8781623070961850581072) (lf 12886417590) (lf 12886417590)) (lf 12986944728738600517664) (lf 3375481)) (node (node (lf 10404369013426501156891) (lf 134704134553680) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 106115288670369) (lf 7315693613) (lf 119858310889516)) (node (node (lf 123708011454621) (lf 7969849200743446724620) (lf 123708011454621) (lf 123708011454621)) (lf 119860593516738) (lf 206716307144792) (lf 136353669906516)) (node (node (lf 103915460010125) (lf 6272640672762163413028) (lf 103915460010125) (lf 103915460010125)) (lf 8120901705) (lf 3326251) (lf 9371954905720602493000))) (node (node (node (lf 5436088337) (lf 1130517866014703642) (lf 5436088337) (lf 5436088337)) (lf 105015911211163) (lf 15369789603) (lf 3383707)) (node (node (lf 51129505521691) (lf 1130517869235929162) (lf 51129505521691) (lf 51129505521691)) (lf 1613893) (lf 15906513073) (lf 8486367059599694495788)) (node (node (lf 12013854883) (lf 6272631656766815633428) (lf 12013854883) (lf 12013854883)) (lf 16040714443) (lf 1810621) (lf 8043618185729653817398)) (node (node (lf 4228243495) (lf 7969876235535350530084) (lf 4228243495) (lf 4228243495)) (lf 123159866671304) (lf 3195205) (lf 136354743648356)))) (node (node (node (node (lf 106663500726404) (lf 138002266234954) (lf 106663500726404) (lf 106663500726404)) (node (lf 12953460909) (lf 972878686393663536) (lf 12953460909) (lf 12953460909)) (lf 9224362949183415074970) (lf 3490139)) (node (node (lf 12013756563) (lf 1130514568150859812) (lf 12013756563) (lf 12013756563)) (lf 96111964126363120197550110) (lf 16577781959) (lf 136349911810076)) (node (node (lf 2214846491) (lf 7305577262904345001996) (lf 2214846491) (lf 2214846491)) (lf 1646665) (lf 9224480056518695862450) (lf 116560715481146)) (node (node (lf 126456052375714) (lf 882806692101259286) (lf 126456052375714) (lf 126456052375714)) (lf 981901281160872082) (lf 3383707) (lf 119859250413626))) (node (node (node (lf 13422952580) (lf 1130491477332590612) (lf 13422952580) (lf 13422952580)) (node (lf 11437512784544503578646) (lf 108863999950918) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 6510338139) (lf 3457383)) (node (node (lf 2214780949) (lf 1130522265135022122) (lf 2214780949) (lf 2214780949)) (lf 9371810785588483047582) (lf 7449976875) (lf 126454307012636)) (node (node (lf 1318945) (lf 7969714092754625363980) (lf 1318945) (lf 1318945)) (lf 14564335817) (lf 7986798647) (lf 136352864600136)) (node (node (lf 102266125508770) (lf 7453223284083444187168) (lf 102266125508770) (lf 102266125508770)) (lf 5973270551) (lf 3326235) (lf 136352327729216))) (node (node (node (lf 1302673) (lf 1130514567211335702) (lf 1302673) (lf 1302673)) (lf 136352328261814) (lf 123709622460577) (lf 3473785)) (node (node (lf 102814874558611) (lf 16443179102) (lf 102814874558611) (lf 102814874558611)) (lf 869299194036617376) (lf 1957999) (lf 136350985551916)) (node (node (lf 1008911880453079196) (lf 7969669061156398088212) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6376005711) (lf 2056411) (lf 136354072559706)) (node (node (lf 8707655931444491223180) (lf 7969759141945038684196) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 66526963769429) (lf 3359031) (lf 125358553464916))) (node (node (node (lf 11879456909) (lf 1130494776672829472) (lf 11879456909) (lf 11879456909)) (lf 9224218816401005428890) (lf 13134604257418382426180) (lf 3506559)) (node (node (lf 10478164982626875818004) (lf 1103500669920936016) (lf 10478164982626875818004) (lf 10478164982626875818004)) (lf 117111478853827) (lf 811091) (lf 125355869110316)) (node (node (lf 8338730055520019054755) (lf 7453223277486374420500) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1513262256791076880) (lf 69826438225983) (lf 8486367065097252634678)) (node (node (lf 11879702695) (lf 972867685774458916) (lf 11879702695) (lf 11879702695)) (lf 1117015867454554312) (lf 3457353) (lf 139654620758136)))) (node (node (node (node (lf 4630618117) (lf 1130488178260787212) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 7969885249331675054128) (lf 1466419) (lf 1466419)) (lf 6241869909) (lf 3408225)) (node (node (lf 117108525670547) (lf 1130496976098770982) (lf 117108525670547) (lf 117108525670547)) (lf 140200686117047) (lf 9076870067985174806694) (lf 7084387479601361141788)) (node (node (lf 2080595991) (lf 666609716973174796) (lf 2080595991) (lf 2080595991)) (lf 48933703852101) (lf 2040053) (lf 126456320278586)) (node (node (lf 162730942447652) (lf 1071957876451164182) (lf 162730942447652) (lf 162730942447652)) (lf 102762974726248130400632852) (lf 3326221) (lf 139650460008506))) (node (node (node (lf 9887652997286160605188) (lf 138001058529300) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 101717107859607) (lf 118759604600920) (lf 101717107859607) (lf 101717107859607)) (lf 69825364451407) (lf 3457387)) (node (node (lf 1261056276323024916) (lf 1130512369932877872) (lf 1261056276323024916) (lf 1261056276323024916)) (lf 175926223028272) (lf 7449698347) (lf 9371927859933582409756)) (node (node (lf 4362346513) (lf 828753600296828940) (lf 4362346513) (lf 4362346513)) (lf 1663051) (lf 16712130743) (lf 1867876)) (node (node (lf 26941055131661) (lf 891813892027105312) (lf 26941055131661) (lf 26941055131661)) (lf 1777753) (lf 3309863) (lf 9150593972437638709312))) (node (node (node (lf 1695903) (lf 1130493676758532122) (lf 1695903) (lf 1695903)) (lf 34638576050203) (lf 123709555343520) (lf 3219847)) (node (node (lf 837756402579759250) (lf 1130517868430622782) (lf 837756402579759250) (lf 837756402579759250)) (lf 5033746499) (lf 17114718415) (lf 7379535393577343860780)) (node (node (lf 1335331) (lf 7305604288900155785236) (lf 1335331) (lf 1335331)) (lf 7449731147) (lf 2056429) (lf 136354475212896)) (node (node (lf 1433647) (lf 855785095276511268) (lf 1433647) (lf 1433647)) (lf 6510288969) (lf 3309887) (lf 123159932829786))) (node (node (node (lf 1712273) (lf 1130507970812559392) (lf 1712273) (lf 1712273)) (lf 12685107357) (lf 15369789605) (lf 7084324429206577840156)) (node (node (lf 103914654638235) (lf 134704670687320) (lf 103914654638235) (lf 103914654638235)) (lf 1026937276696404162) (lf 2007251) (lf 8486484153190006341676)) (node (node (lf 125905692565667) (lf 7969759133148945661972) (lf 125905692565667) (lf 125905692565667)) (lf 15101206729) (lf 140204310388927) (lf 8486457137089800208438)) (node (node (lf 12819226795) (lf 882806693175001126) (lf 12819226795) (lf 12819226795)) (lf 51133398212635) (lf 3211601) (lf 9371954912317672259668))))) (node (node (node (node (node (lf 1161964990027153412) (lf 9150621008329054142554) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1450033) (lf 1071957877524906022) (lf 1450033) (lf 1450033)) (lf 12765570287955625000986) (lf 3473749)) (node (node (lf 1812127763) (lf 1103500666699710496) (lf 1812127763) (lf 1812127763)) (lf 1564735) (lf 61029808136231) (lf 102265050841116)) (node (node (lf 6936696433977169445004) (lf 6051198665889813790732) (lf 6936696433977169445004) (lf 6936696433977169445004)) (lf 6912811079) (lf 2023603) (lf 123157516910646)) (node (node (lf 125355399856260) (lf 972878684514615316) (lf 125355399856260) (lf 125355399856260)) (lf 6107603027) (lf 3187075) (lf 9150593966940080570422))) (node (node (node (lf 10000375941) (lf 1130500272888872972) (lf 10000375941) (lf 10000375941)) (node (lf 12550824099) (lf 891817192172601406) (lf 12550824099) (lf 12550824099)) (lf 12839366271999406669852) (lf 3391845)) (node (node (lf 116558702747780) (lf 137999850127398) (lf 116558702747780) (lf 116558702747780)) (lf 140200551866551) (lf 16711999689) (lf 9150449837458353291292)) (node (node (lf 10805829787) (lf 7305604284502109274124) (lf 10805829787) (lf 10805829787)) (lf 14027399367) (lf 8121147495) (lf 123158187999296)) (node (node (lf 3959808043) (lf 828750302701420570) (lf 3959808043) (lf 3959808043)) (lf 9003002018649834406084) (lf 3293455) (lf 9371972912422530613306))) (node (node (node (lf 95118293082253) (lf 1130534358286712852) (lf 95118293082253) (lf 95118293082253)) (node (lf 9076653869361651826838) (lf 909835982688829510) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 53332690018337) (lf 3391859)) (node (node (lf 50031738724379) (lf 134703329247300) (lf 50031738724379) (lf 50031738724379)) (lf 106115691389105) (lf 1941613) (lf 105564659515436)) (node (node (lf 123708011454623) (lf 891813890684928012) (lf 123708011454623) (lf 123708011454623)) (lf 13826089154) (lf 1693419988264583256) (lf 123159530176596)) (node (node (lf 97318390292645) (lf 972865486751203360) (lf 97318390292645) (lf 97318390292645)) (lf 6510288969) (lf 3195179) (lf 9150539933640156676168))) (node (node (node (lf 3288473613) (lf 1130507970409906202) (lf 3288473613) (lf 3288473613)) (lf 105016045559963) (lf 843875) (lf 3473789)) (node (node (lf 1286173) (lf 1130517868967493702) (lf 1286173) (lf 1286173)) (lf 15235342531) (lf 1958065) (lf 9371783753541599313964)) (node (node (lf 12013838499) (lf 7305631310497920057364) (lf 12013838499) (lf 12013838499)) (lf 14027448519) (lf 2007229) (lf 136354877866086)) (node (node (lf 3154468903) (lf 101166076379172) (lf 3154468903) (lf 3154468903)) (lf 136903762026697) (lf 3522881) (lf 136354475212896)))) (node (node (node (node (lf 1335443) (lf 9372063005305799114848) (lf 1335443) (lf 1335443)) (node (lf 11879702701) (lf 7969786166841337839658) (lf 11879702701) (lf 11879702701)) (lf 1126020867820241098) (lf 3359067)) (node (node (lf 10403111059) (lf 1130496975964553252) (lf 10403111059) (lf 10403111059)) (lf 69823350956079) (lf 15504007367) (lf 123155772080156)) (node (node (lf 8117414155484147122316) (lf 828743704692031500) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 126457260597442) (lf 1859795) (lf 105565599039546)) (node (node (lf 10847144912193109418018) (lf 828752501456273430) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 14295916691) (lf 3449251) (lf 8043645209526441345082))) (node (node (node (lf 13221666949) (lf 137998105296908) (lf 13221666949) (lf 13221666949)) (node (lf 34638307581975) (lf 107764488323140) (lf 34638307581975) (lf 34638307581975)) (lf 15101305045) (lf 3539301)) (node (node (lf 12215050386) (lf 1130512369530224682) (lf 12215050386) (lf 12215050386)) (lf 140200551833759) (lf 2040009) (lf 119857237147676)) (node (node (lf 12819095707) (lf 7231844329804901122060) (lf 12819095707) (lf 12819095707)) (lf 14027399365) (lf 1040503) (lf 139650862661696)) (node (node (lf 837765199746654370) (lf 7969714100451206758426) (lf 837765199746654370) (lf 837765199746654370)) (lf 9003002018649834291348) (lf 3195163) (lf 119859653066816))) (node (node (node (lf 94567664820356) (lf 138001058545686) (lf 94567664820356) (lf 94567664820356)) (lf 136352328261814) (lf 12986944727638820388896) (lf 3408249)) (node (node (lf 10404369013426501148690) (lf 138002669437008) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 869299194305118384) (lf 1941733) (lf 123156845821996)) (node (node (lf 123708011454609) (lf 7969885229540465754124) (lf 123708011454609) (lf 123708011454609)) (lf 1695823) (lf 16711884985) (lf 123159932829786)) (node (node (lf 130303739076749) (lf 828753601907441700) (lf 130303739076749) (lf 130303739076749)) (lf 729161) (lf 3522861) (lf 9372062992111659581512))) (node (node (node (lf 5436219409) (lf 1130522264061280282) (lf 5436219409) (lf 5436219409)) (lf 9224227824150620029098) (lf 15504007363) (lf 3408255)) (node (node (lf 15944730714125) (lf 1130522267282505802) (lf 15944730714125) (lf 15944730714125)) (lf 55531042054213) (lf 1712305) (lf 109962706092076)) (node (node (lf 15235080355) (lf 6493992585651732906004) (lf 15235080355) (lf 15235080355)) (lf 16040714439) (lf 1126034063100707004) (lf 8486340043499488362550)) (node (node (lf 7449468967) (lf 7674737337554715590692) (lf 7449468967) (lf 7449468967)) (lf 136354476007636) (lf 3162439) (lf 139653278580836)))) (node (node (node (node (lf 1089541) (lf 16845283422) (lf 1089541) (lf 1089541)) (node (lf 11879686289) (lf 101166881685552) (lf 11879686289) (lf 11879686289)) (lf 1126020317460381850) (lf 3178845)) (node (node (lf 14161240211) (lf 1103500666968145956) (lf 14161240211) (lf 14161240211)) (lf 96114251522628260181950494) (lf 131407143526599) (lf 139648446742556)) (node (node (lf 2214846487) (lf 7453151215494289850380) (lf 2214846487) (lf 2214846487)) (lf 44535120453701) (lf 991349) (lf 119859250413626)) (node (node (lf 126456052433063) (lf 891813891356016662) (lf 126456052433063) (lf 126456052433063)) (lf 1744981) (lf 3178765) (lf 123157785346106))) (node (node (node (lf 1638532) (lf 1103472078591655956) (lf 1638532) (lf 1638532)) (node (lf 11437512780695877238806) (lf 1071965575314260038) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 69825498701915) (lf 3359083)) (node (node (lf 5972877333) (lf 138000118562858) (lf 5972877333) (lf 5972877333)) (lf 9371806279240076607646) (lf 7315480619) (lf 136349911810076)) (node (node (lf 4362346525) (lf 828752500785184780) (lf 4362346525) (lf 4362346525)) (lf 14564335817) (lf 974903) (lf 1736788)) (node (node (lf 102266259726498) (lf 738678306127511584) (lf 102266259726498) (lf 102266259726498)) (lf 6375923735) (lf 3490077) (lf 139650862661696))) (node (node (node (lf 1433745) (lf 137998776385558) (lf 1433745) (lf 1433745)) (lf 16644571321) (lf 123709823844560) (lf 3506553)) (node (node (lf 120409073885339) (lf 138004682702958) (lf 120409073885339) (lf 120409073885339)) (lf 869298094524989600) (lf 8523735143) (lf 139649520484396)) (node (node (lf 8265006124671624773776) (lf 6051225691885624573972) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 7449747535) (lf 2056379) (lf 139652607492186)) (node (node (lf 8707709976289488486540) (lf 828759099465662500) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526426865737) (lf 3522871) (lf 126458065109076))) (node (node (node (lf 14026940557) (lf 1130496975696117792) (lf 14026940557) (lf 14026940557)) (lf 9224227823600260169882) (lf 13134604257418382426148) (lf 3539327)) (node (node (lf 10478164982626875817996) (lf 134704133816400) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 125908377182403) (lf 13651122103079349665842) (lf 126455380754476)) (node (node (lf 1351717) (lf 7969732111551181389844) (lf 1351717) (lf 1351717)) (lf 12396644407632502259728) (lf 1720444884563640414) (lf 119858981978166)) (node (node (lf 12819243183) (lf 828755801064947750) (lf 12819243183) (lf 12819243183)) (lf 1794139) (lf 3195211) (lf 9371927890719907987540)))) (node (node (node (node (lf 1155205) (lf 1130491476795719692) (lf 1155205) (lf 1155205)) (node (lf 3959873587) (lf 7969930285327948841008) (lf 3959873587) (lf 3959873587)) (lf 6241869853) (lf 3440993)) (node (node (lf 117108525670533) (lf 1130500274633703462) (lf 117108525670533) (lf 117108525670533)) (lf 140200686117039) (lf 1892581) (lf 102265050841116)) (node (node (lf 4228112411) (lf 8781316788803793485836) (lf 4228112411) (lf 4228112411)) (lf 1477229061188665412) (lf 2007269) (lf 136351925076026)) (node (node (lf 19864616998) (lf 7969876227838769135638) (lf 19864616998) (lf 19864616998)) (lf 102762974726248130400518164) (lf 3162383) (lf 8265123232001670463546))) (node (node (node (lf 1206980094371930116) (lf 1130507970007253012) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 7010591510958326464662) (lf 1071975470918910040) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 105785658228184424664121374) (lf 3285391)) (node (node (lf 153937533648916) (lf 1130514568956166192) (lf 153937533648916) (lf 153937533648916)) (lf 175926223028256) (lf 1630363545496207434) (lf 8486511165991677591580)) (node (node (lf 6510092321) (lf 828755799320117260) (lf 6510092321) (lf 6510092321)) (lf 6107553867) (lf 17114783975) (lf 1884262)) (node (node (lf 24741897609229) (lf 936849888300892192) (lf 24741897609229) (lf 24741897609229)) (lf 6510288981) (lf 3408169) (lf 119860189937736))) (node (node (node (lf 1695919) (lf 1130494776270176282) (lf 1695919) (lf 1695919)) (lf 1414164371814629418) (lf 1013430876934635680) (lf 3375485)) (node (node (lf 981871590655615122) (lf 138001460740158) (lf 981871590655615122) (lf 981871590655615122)) (lf 13356277955) (lf 17114718383) (lf 102266124582956)) (node (node (lf 2885984291) (lf 7674539170375017906196) (lf 2885984291) (lf 2885984291)) (lf 6375989319) (lf 2056413) (lf 139653010145376)) (node (node (lf 3288719403) (lf 882806693040783396) (lf 3288719403) (lf 3288719403)) (lf 8120967257) (lf 3350935) (lf 126458467762266))) (node (node (node (lf 11879587985) (lf 1130512368859136032) (lf 11879587985) (lf 11879587985)) (lf 12953559213) (lf 15906676901) (lf 94568469331996)) (node (node (lf 121506840682651) (lf 138004682096734) (lf 121506840682651) (lf 121506840682651)) (lf 954873085387358340) (lf 2007219) (lf 9150611975841031946284)) (node (node (lf 125905692565637) (lf 7969786154746709934100) (lf 125905692565637) (lf 125905692565637)) (lf 14027399313) (lf 140204511772910) (lf 8486484158687564480566)) (node (node (lf 16040452267) (lf 891813892429758502) (lf 16040452267) (lf 16040452267)) (lf 52232909905947) (lf 3342673) (lf 9150611997831264501844))))) (node (node (node (node (node (lf 1204357) (lf 9371981937213971415130) (lf 1204357) (lf 1204357)) (node (lf 4362477613) (lf 7969885243834116915238) (lf 4362477613) (lf 4362477613)) (lf 12765570287955624935450) (lf 3490133)) (node (node (lf 10134659219) (lf 134700912590880) (lf 10134659219) (lf 10134659219)) (lf 35738356244535) (lf 13208400242012121219142) (lf 105563585773596)) (node (node (lf 8117288054694580748428) (lf 6124985642184786214924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (lf 12027736546106405347394) (lf 2056419) (lf 125356540198966)) (node (node (lf 125355869642884) (lf 7969849205141493235732) (lf 125355869642884) (lf 125355869642884)) (lf 745555) (lf 3195139) (lf 8486529194683838267446))) (node (node (node (lf 11074117765) (lf 134702523580428) (lf 11074117765) (lf 11074117765)) (node (lf 837769598262853778) (lf 972881985465417790) (lf 837769598262853778) (lf 837769598262853778)) (lf 15101305051) (lf 3424613)) (node (node (lf 450583) (lf 1130534359494672422) (lf 450583) (lf 450583)) (lf 140200551866543) (lf 2040037) (lf 9371810766343270563868)) (node (node (lf 10805829783) (lf 7674539165976971395084) (lf 10805829783) (lf 10805829783)) (lf 14564270279) (lf 991351) (lf 125357211287616)) (node (node (lf 10994520702001000833058) (lf 7231844337501482516506) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9003002018649834406036) (lf 3326223) (lf 9371981919621785370682))) (node (node (node (lf 95118293049477) (lf 1130488178931875862) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 936859779476357194) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 53332689952801) (lf 3506547)) (node (node (lf 10404224882845128286226) (lf 134703463465030) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 106115691389089) (lf 893029) (lf 1409068)) (node (node (lf 106113677893777) (lf 936849886958714892) (lf 106113677893777) (lf 106113677893777)) (lf 14631420107) (lf 206716307161204) (lf 125358553464916)) (node (node (lf 97318390292621) (lf 8781623044573571514400) (lf 97318390292621) (lf 97318390292621)) (lf 8120967257) (lf 3260715) (lf 9371900862525073948744))) (node (node (node (lf 5435957261) (lf 1130512368456482842) (lf 5435957261) (lf 5435957261)) (lf 105015911276715) (lf 15504023779) (lf 3506557)) (node (node (lf 18143888236565) (lf 138001997611078) (lf 18143888236565) (lf 18143888236565)) (lf 14161633475) (lf 16040730801) (lf 8265006130714777223212)) (node (node (lf 15235063971) (lf 7674566191972782178324) (lf 15235063971) (lf 15235063971)) (lf 16040730831) (lf 1941725) (lf 139653412798566)) (node (node (lf 4228243499) (lf 7305793448880598712356) (lf 4228243499) (lf 4228243499)) (lf 136904298930377) (lf 3547567) (lf 139653010145376)))) (node (node (node (node (lf 1597587) (lf 9372063008604333998182) (lf 1597587) (lf 1597587)) (node (lf 12953460911) (lf 972878685991010346) (lf 12953460911) (lf 12953460911)) (lf 1126020867820241050) (lf 3391835)) (node (node (lf 12013723795) (lf 1130500274499485732) (lf 12013723795) (lf 12013723795)) (lf 69823216705591) (lf 16040911047) (lf 125354795368476)) (node (node (lf 8117414157133615890572) (lf 7010429357724455305228) (lf 8117414157133615890572) (lf 8117414157133615890572)) (lf 126457663258823) (lf 1859763) (lf 109963645616186)) (node (node (lf 100067236438178) (lf 7969732112650693017622) (lf 100067236438178) (lf 100067236438178)) (lf 14698569923) (lf 3514795) (lf 9371810782835944980538))) (node (node (node (lf 1179780) (lf 1130534357749841932) (lf 1179780) (lf 1179780)) (node (lf 65425170161703) (lf 936857586492899398) (lf 65425170161703) (lf 65425170161703)) (lf 15101304989) (lf 3359079)) (node (node (lf 12215107735) (lf 1130514568553513002) (lf 12215107735) (lf 12215107735)) (lf 7084410014100092207262) (lf 136354878750920) (lf 123155772080156)) (node (node (lf 12819095703) (lf 7305631306099873546252) (lf 12819095703) (lf 12819095703)) (lf 14564270277) (lf 8523800631) (lf 1638472)) (node (node (lf 95669055742114) (lf 828753601236353050) (lf 95669055742114) (lf 95669055742114)) (lf 6376071239) (lf 3277083) (lf 123158187999296))) (node (node (node (lf 94568470126724) (lf 1130507970141470742) (lf 94568470126724) (lf 94568470126724)) (lf 136352328261814) (lf 123709890961569) (lf 3424633)) (node (node (lf 102815008792731) (lf 134704671424600) (lf 102815008792731) (lf 102815008792731)) (lf 869299194305118368) (lf 1941677) (lf 125355869110316)) (node (node (lf 864779649745649808) (lf 8781623033578455236620) (lf 864779649745649808) (lf 864779649745649808)) (lf 5436465227) (lf 1121531563521802424) (lf 125358956118106)) (node (node (lf 6936768500368374268044) (lf 828755800930730020) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 991321) (lf 3244337) (lf 119860995244116))) (node (node (node (lf 1187981) (lf 137999044821018) (lf 1187981) (lf 1187981)) (lf 9224227824150620029082) (lf 1035953273856082082) (lf 3441023)) (node (node (lf 18143888187405) (lf 138002266046538) (lf 18143888187405) (lf 18143888187405)) (lf 11953868501719538221060) (lf 130857723101360) (lf 119858310889516)) (node (node (lf 12013887651) (lf 828752501322055700) (lf 12013887651) (lf 12013887651)) (lf 1712209) (lf 2089087) (lf 9371783759039157452854)) (node (node (lf 7449600047) (lf 7969885242734605287460) (lf 7449600047) (lf 7449600047)) (lf 136354006204616) (lf 3211591) (lf 136354877866086)))) (node (node (node (node (lf 1409392645) (lf 1103463281961631756) (lf 1409392645) (lf 1409392645)) (node (lf 12953460881) (lf 7969849220534656024624) (lf 12953460881) (lf 12953460881)) (lf 1810525) (lf 3277151)) (node (node (lf 1220629) (lf 137999715909668) (lf 1220629) (lf 1220629)) (lf 106115691405495) (lf 135805726941383) (lf 100066027552796)) (node (node (lf 4228128799) (lf 7674512144379207122956) (lf 4228128799) (lf 4228128799)) (lf 48933166964805) (lf 958565) (lf 123157785346106)) (node (node (lf 1035927981531652258) (lf 936849887629803542) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 48933972254741) (lf 3195149) (lf 126456320278586))) (node (node (node (lf 1638544) (lf 1130496974890811412) (lf 1638544) (lf 1638544)) (node (lf 105015777091751) (lf 972888582535184458) (lf 105015777091751) (lf 105015777091751)) (lf 8523620447) (lf 3391851)) (node (node (lf 5972959255) (lf 1130534359763107882) (lf 5972959255) (lf 5972959255)) (lf 1581121) (lf 7449894987) (lf 139648446742556)) (node (node (lf 6509830173) (lf 7305649320498383061004) (lf 6509830173) (lf 6509830173)) (lf 1712329) (lf 17114800375) (lf 1785946)) (node (node (lf 1417261) (lf 828753601639006240) (lf 1417261) (lf 1417261)) (lf 12618104422856315781190) (lf 3178785) (lf 8265123235300205346880))) (node (node (node (lf 1695889) (lf 1130534358420930582) (lf 1695889) (lf 1695889)) (lf 1531963) (lf 123709823844512) (lf 3539321)) (node (node (lf 120409073901723) (lf 1130512370872401982) (lf 120409073901723) (lf 120409073901723)) (lf 4765294659) (lf 13503584176538181550126) (lf 8486322023603420708908)) (node (node (lf 1008911880453079184) (lf 828747003763834900) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 5302214727) (lf 893021) (lf 125359358771296)) (node (node (lf 8707709974640019669132) (lf 7305703376888051138596) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 5973385289) (lf 3391803) (lf 136353669906516))) (node (node (node (lf 1319057) (lf 1130500274231050272) (lf 1319057) (lf 1319057)) (lf 12953559227) (lf 13134604257418382180388) (lf 94568469331996)) (node (node (lf 88521223397525) (lf 138002668699728) (lf 88521223397525) (lf 88521223397525)) (lf 125908377215173) (lf 2023669) (lf 136350985551916)) (node (node (lf 6778363941) (lf 738671709057744916) (lf 6778363941) (lf 6778363941)) (lf 14027448521) (lf 1720444884563640382) (lf 126456051843126)) (node (node (lf 16040468655) (lf 828759099599880230) (lf 16040468655) (lf 16040468655)) (lf 52233044189259) (lf 3342667) (lf 8486511196778003169364)))) (node (node (node (node (lf 1220741) (lf 1130493675819008012) (lf 1220741) (lf 1220741)) (node (lf 12550856883) (lf 972874282844225584) (lf 12550856883) (lf 12550856883)) (lf 6510321749) (lf 3490145)) (node (node (lf 85771907383428) (lf 138001058676774) (lf 85771907383428) (lf 85771907383428)) (lf 140200686117023) (lf 15504023753) (lf 8043618171436002656284)) (node (node (lf 6375596059) (lf 828744804203675660) (lf 6375596059) (lf 6375596059)) (lf 13490512069) (lf 2007253) (lf 1572928)) (node (node (lf 19864616996) (lf 7969885235038023893014) (lf 19864616996) (lf 19864616996)) (lf 119311307530437) (lf 3211535) (lf 9371927876426256826426))) (node (node (node (lf 1206988890464952324) (lf 1130514567077117972) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 9076653869361651925158) (lf 130854232637534) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 1843297) (lf 3342703)) (node (node (lf 153937533730838) (lf 1130517867491098672) (lf 153937533730838) (lf 153937533730838)) (lf 175926222913568) (lf 1630363545496207402) (lf 9150593952646429409308)) (node (node (lf 87046201075363972919820304) (lf 7969759128750899150860) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 6107521091) (lf 17114783927) (lf 2031736)) (node (node (lf 26941055082509) (lf 972878685319921696) (lf 26941055082509) (lf 26941055082509)) (lf 5973385289) (lf 3424553) (lf 123158724870216))) (node (node (node (lf 113261375897744) (lf 1130496975293464602) (lf 113261375897744) (lf 113261375897744)) (lf 1414164371814629402) (lf 1859683) (lf 3391869)) (node (node (lf 981886983952629915) (lf 1130534361105285182) (lf 981886983952629915) (lf 981886983952629915)) (lf 13624713411) (lf 1144045712428351662) (lf 8043618180232095678508)) (node (node (lf 2886000675) (lf 7969687075554907602964) (lf 2886000675) (lf 2886000675)) (lf 7449731143) (lf 2056381) (lf 126459138850916)) (node (node (lf 3288719399) (lf 891813892295540772) (lf 3288719399) (lf 3288719399)) (lf 8120901705) (lf 3375425) (lf 136354072559706))) (node (node (node (lf 14027071633) (lf 1130514567882424352) (lf 14027071633) (lf 14027071633)) (lf 12953559197) (lf 15369543845) (lf 8043555121041219354652)) (node (node (lf 103914386186389) (lf 5534689831825006821388) (lf 103914386186389) (lf 103914386186389)) (lf 1026930679425286276) (lf 2056439) (lf 1490998)) (node (node (lf 94569074278532) (lf 882806691967041556) (lf 94569074278532) (lf 94569074278532)) (lf 15101206673) (lf 1148555360443678910) (lf 9150566945342316298294)) (node (node (lf 12819226791) (lf 936849888703545382) (lf 12819226791) (lf 12819226791)) (lf 52232909840411) (lf 3375445) (lf 9372062998708729348180))))) (node (node (node (node (node (lf 1335429) (lf 9150621011627589025888) (lf 1335429) (lf 1335429)) (node (lf 11215908654132681342992) (lf 972868785286086694) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 121510733439179) (lf 3359063)) (node (node (lf 10403094675) (lf 137999447474208) (lf 10403094675) (lf 10403094675)) (lf 69823350956091) (lf 13208400242012121219110) (lf 1277980)) (node (node (lf 8117414157133615939732) (lf 6272559594774731063308) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 113263121064130) (lf 2056403) (lf 136351656640566)) (node (node (lf 1368103) (lf 972858889681436692) (lf 1368103) (lf 1368103)) (lf 14698586323) (lf 3227907) (lf 9150620988537844842550))) (node (node (node (lf 13221601413) (lf 1130507969470382092) (lf 13221601413) (lf 13221601413)) (node (lf 1499191) (lf 891820490707484740) (lf 1499191) (lf 1499191)) (lf 14832853205) (lf 3457381)) (node (node (lf 100066162565266) (lf 1130500274902138922) (lf 100066162565266) (lf 100066162565266)) (lf 140200551866527) (lf 1876169) (lf 109961632350236)) (node (node (lf 12819112095) (lf 7969687071156861091852) (lf 12819112095) (lf 12819112095)) (lf 14564270279) (lf 8121147447) (lf 126456722931776)) (node (node (lf 102816082665643) (lf 7305631313796454940698) (lf 102816082665643) (lf 102816082665643)) (lf 9002984002601856041108) (lf 3490073) (lf 109964048269376))) (node (node (node (lf 774704907479523460) (lf 1130496975025029142) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 136902151184567) (lf 8781623067663315697738) (lf 136902151184567) (lf 136902151184567)) (lf 53332287299617) (lf 3252619)) (node (node (lf 10404368998033204142098) (lf 138002266783818) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 106115691323553) (lf 892973) (lf 116559775957036)) (node (node (lf 123705863938193) (lf 972878683977744396) (lf 123705863938193) (lf 123705863938193)) (lf 14631395522) (lf 1693419988264583256) (lf 126458065109076)) (node (node (lf 103915460059277) (lf 1071944679627145248) (lf 103915460059277) (lf 103915460059277)) (lf 794713) (lf 3309867) (lf 9150593976835685220424))) (node (node (node (lf 3288604689) (lf 1130514567479771162) (lf 3288604689) (lf 3288604689)) (lf 105015911276699) (lf 15369789635) (lf 3359103)) (node (node (lf 18143888236557) (lf 1130534361642156102) (lf 18143888236557) (lf 18143888236557)) (lf 15235375299) (lf 1941713) (lf 8412580083304722071596)) (node (node (lf 11476983971) (lf 7969714097152671875092) (lf 11476983971) (lf 11476983971)) (lf 13893198023) (lf 1941693) (lf 139654620758136)) (node (node (lf 7449468971) (lf 7674728330355460833316) (lf 7449468971) (lf 7449468971)) (lf 1117015867454554312) (lf 3178821) (lf 126459138850916)))) (node (node (node (node (lf 1597603) (lf 138000118751274) (lf 1597603) (lf 1597603)) (node (lf 106114751766673) (lf 936849889374634032) (lf 106114751766673) (lf 106114751766673)) (lf 1126020867820175514) (lf 3440987)) (node (node (lf 14161207443) (lf 1130507971080994852) (lf 14161207443) (lf 14161207443)) (lf 69823216705583) (lf 16040911015) (lf 126454307012636)) (node (node (lf 1302559) (lf 7231790286609372577804) (lf 1302559) (lf 1302559)) (lf 126457663250626) (lf 1728691) (lf 1523770)) (node (node (lf 126455515504802) (lf 828753600967917590) (lf 126455515504802) (lf 126455515504802)) (lf 14698569875) (lf 3547567) (lf 116560715481146))) (node (node (node (lf 13422952580) (lf 1130488178797658132) (lf 13422952580) (lf 13422952580)) (node (lf 11437512784544503578662) (lf 972886383511928902) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 14832803997) (lf 3424615)) (node (node (lf 100066162565266) (lf 1130517867088445482) (lf 100066162565266) (lf 100066162565266)) (lf 9371810785588751483038) (lf 7449976907) (lf 125354795368476)) (node (node (lf 855771900802187414) (lf 7674566187574735667212) (lf 855771900802187414) (lf 855771900802187414)) (lf 1646789) (lf 974951) (lf 126457259802696)) (node (node (lf 102266259734699) (lf 828752502127362080) (lf 102266259734699) (lf 102266259734699)) (lf 6376071191) (lf 3293467) (lf 126456722931776))) (node (node (node (lf 1216014783430770704) (lf 1130512368188047382) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 16644513974) (lf 123709890896033) (lf 3449251)) (node (node (lf 120407194837147) (lf 138003206307928) (lf 120407194837147) (lf 120407194837147)) (lf 869299194305052832) (lf 15906676909) (lf 126455380754476)) (node (node (lf 1008894837821505680) (lf 6051207677487115059220) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 5436465223) (lf 2089211) (lf 126458467762266)) (node (node (lf 8707709976289488486564) (lf 7305676355290286866468) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 53332287332425) (lf 3309873) (lf 123159530176596))) (node (node (node (lf 10805715085) (lf 1130534358689366042) (lf 10805715085) (lf 10805715085)) (lf 9224227824150619963546) (lf 1876069) (lf 3473791)) (node (node (lf 51129505521685) (lf 1130534361910591562) (lf 51129505521685) (lf 51129505521685)) (lf 11953940559313576148996) (lf 974947) (lf 123156845821996)) (node (node (lf 15235113123) (lf 7305649324896429572116) (lf 15235113123) (lf 15235113123)) (lf 12396644407632502259728) (lf 69826975227967) (lf 8043645207327418089526)) (node (node (lf 11879702699) (lf 7969930278730879074340) (lf 11879702699) (lf 11879702699)) (lf 136354476007624) (lf 3227975) (lf 139653412798566)))) (node (node (node (node (lf 2483134469) (lf 1130484879725854732) (lf 2483134469) (lf 2483134469)) (node (lf 864788446912544912) (lf 7969876242132420296752) (lf 864788446912544912) (lf 864788446912544912)) (lf 6510321755) (lf 3318163)) (node (node (lf 5704491029) (lf 1130534359360454692) (lf 5704491029) (lf 5704491029)) (lf 140200686117051) (lf 131407143297191) (lf 8264961085922410414108)) (node (node (lf 6375612447) (lf 7969660049559096819724) (lf 6375612447) (lf 6375612447)) (lf 48933703852103) (lf 958549) (lf 125356808634426)) (node (node (lf 3288653861) (lf 972878684648833046) (lf 3288653861) (lf 3288653861)) (lf 102762974726248130400632900) (lf 3244301) (lf 136351925076026))) (node (node (node (lf 1155085) (lf 134702523645972) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 972891881070067792) (lf 105015777091735) (lf 105015777091735)) (lf 8523604059) (lf 3441003)) (node (node (lf 5972959253) (lf 1130507971886301232) (lf 5972959253) (lf 5972959253)) (lf 35738356162593) (lf 7449894955) (lf 8486484144393913319452)) (node (node (lf 53330676293661) (lf 7969732107153134878732) (lf 53330676293661) (lf 53330676293661)) (lf 1777865) (lf 16712130791) (lf 1835104)) (node (node (lf 26941055131685) (lf 828759099197227040) (lf 26941055131685) (lf 26941055131685)) (lf 12618104422856315781142) (lf 3227941) (lf 9371927879724791709760))) (node (node (node (lf 1433759) (lf 1130491477735243802) (lf 1433759) (lf 1433759)) (lf 34638576115739) (lf 123709823778976) (lf 3187075)) (node (node (lf 120409073868947) (lf 1130514569895690302) (lf 120409073868947) (lf 120409073868947)) (lf 5033730115) (lf 17114718439) (lf 7084387488397454164012)) (node (node (lf 1008911880453062800) (lf 7231817312605183361044) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 6375989323) (lf 208914994790492) (lf 126458870415456)) (node (node (lf 8707709976289488437388) (lf 7969786163542802956324) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66526963769417) (lf 3277119) (lf 139652204838996))) (node (node (node (lf 1450129) (lf 134702523744288) (lf 1450129) (lf 1450129)) (lf 12685107373) (lf 15369789637) (lf 6862963500321660567580)) (node (node (lf 88521223397517) (lf 1130534362313244752) (lf 88521223397517) (lf 88521223397517)) (lf 125908377182341) (lf 2056437) (lf 139649520484396)) (node (node (lf 10773348923200854310916) (lf 6494019607249497178132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 15101206735) (lf 1720444884563509310) (lf 139650191573046)) (node (node (lf 11745452199) (lf 855785095410728998) (lf 11745452199) (lf 11745452199)) (lf 52233044189211) (lf 3178833) (lf 9150593983432754987092)))) (node (node (node (node (lf 1351813) (lf 1130494775330652172) (lf 1351813) (lf 1351813)) (node (lf 12282388643) (lf 8781623053369664536624) (lf 12282388643) (lf 12282388643)) (lf 6510321693) (lf 3514795)) (node (node (lf 116558702747794) (lf 1130507971215212582) (lf 116558702747794) (lf 116558702747794)) (lf 105015911309487) (lf 2040039) (lf 105563585773596)) (node (node (lf 4228112407) (lf 828747003226963980) (lf 4228112407) (lf 4228112407)) (lf 119311039013063) (lf 2023543) (lf 116561118134336)) (node (node (lf 1400875) (lf 972859989193064470) (lf 1400875) (lf 1400875)) (lf 121510330785989) (lf 3244303) (lf 8486511182484352008250))) (node (node (node (lf 1206988891270283277) (lf 1103500665894404116) (lf 1206988891270283277) (lf 1206988891270283277)) (node (lf 9076653869361651925142) (lf 7969903271426765963326) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 53332690051105) (lf 3482023)) (node (node (lf 153937533730836) (lf 138000521216048) (lf 153937533730836) (lf 153937533730836)) (lf 106115691421881) (lf 1630362445313294378) (lf 100067101294636)) (node (node (lf 106113677910173) (lf 828759097855049740) (lf 106113677910173) (lf 106113677910173)) (lf 1486237360290619458) (lf 16577781943) (lf 2080894)) (node (node (lf 11068532859376786292772) (lf 101165807943712) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 8120901717) (lf 3457321) (lf 126457259802696))) (node (node (node (lf 1187857) (lf 1130500273828397082) (lf 1187857) (lf 1187857)) (lf 1414164371814563866) (lf 6913040483) (lf 3416479)) (node (node (lf 981886983818403986) (lf 1103500669115629636) (lf 981886983818403986) (lf 981886983818403986)) (lf 13624729795) (lf 1958125) (lf 8264979109117012951084)) (node (node (lf 11208532131) (lf 828750302298767380) (lf 11208532131) (lf 11208532131)) (lf 7449862223) (lf 2007277) (lf 136354743648356)) (node (node (lf 4228259887) (lf 936849888569327652) (lf 4228259887) (lf 4228259887)) (lf 123709622493385) (lf 3408193) (lf 139652607492186))) (node (node (node (lf 14027202705) (lf 1103496268653133856) (lf 14027202705) (lf 14027202705)) (lf 12684992669) (lf 9003074083391570215076) (lf 8264916049926136627228)) (node (node (lf 103914654638221) (lf 5682263784414951669772) (lf 103914654638221) (lf 103914654638221)) (lf 1026937276696404100) (lf 2023651) (lf 116560447045686)) (node (node (lf 125355869642914) (lf 891813891221798932) (lf 125355869642914) (lf 125355869642914)) (lf 1008921229322158224) (lf 140204511772862) (lf 9371927874227233570870)) (node (node (lf 16040452263) (lf 972878685722574886) (lf 16040452263) (lf 16040452263)) (lf 50033349713947) (lf 3391829) (lf 8486511200076538052698))))))
set_option maxRecDepth 524288 in
private def p18409 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x297456c4b2990e6039441a484190a62104415808301d60312571cae310dd1ae62a8854f0ae20ff435c4a63888a298a24bc8db024e221a19ec54f092d000612c8001067a032a565cacb11ce0d544774b278b36013a36bc2b704b21b5a592cb1d03be22a2591c4e310bd2c8659081eb03da227a590c8a503d22372558cab111d908b62a8854f115222b42b883fd100908a611682290c81190e32f864309e52c662a8854f0aa62c6414282890f391dbe2a8854f0aa61dbc3db828d0f152276164889c963f0844167429184b20a42573c0570aa605640ae8ae6912f22d45878896963b07940ed88b6892f125c26e4b1b891e1372557c35f155d2c662a8854f0aa61dfc14387688b8f0d5c02745a38b46069430b85c6961f05845874b1782c2074a58ac125015107162a981c5035d2b46568804e962716740274a63809e0dcc531859a9623178415e4b0f8aa6070c0d84b0d84b20692585c417070a10c42014aed8a262bb254cc205057916f654c85bc961315742ac8553160f075c0ea81ef03652bf62a98afc8bab197c2ea4b058936060a581c01d02ad2c062fd85db0b310b6e16d83068bc319342f04aff866e00d257ec16703ee06ca57dc1f103192be62a28af78aae192c32f865c8b7f18fc2df4af5800a006c08680de95e718ec2d04af180a2173a577c08501552bb629085448c1b197c306464d8c9e1932575c5a3009d2ba61bc845a8c13182430f86708bff197c2ff4ae7836622a2572c149059d15de29584350aed199e3348667153d2b8e42e84b910cd222e00f888a95c30d9402e4adf80da011a418c0870cf920be418882f102e039440c482f81da039c41748319062215c075881a9117153c016803300aa128426e45898a9e162426e481d911620744104add803e29fa56dc079066a00d256cc551115a29f4455488b837a06e44454ad787fa228a52ec3fd116520760db881c91c3228424188e08b2b19642ca464189e6155c52e86408b2316442bb4ad58a26164454f4ad38cb2170a568c59b0cae164a023c01b008d00be0178acf8aba156c00d801d02152b2e1ac835d11c12b162cf804e957b191c2f748b98aa20d641ae88bb14fa22e2558ca7d11c9210e00f8a688b130d2c2c445cf803a00b22c4c04f0b46081c2c485ce8b5b134c36745838036012a27bc63b0b5900e601c8acb1571127624e8182807313dc5668ac5111215742ac803903aa160c09688550162210a2c1c4f7159a07cc2a9854f0b05210e42180291501160e55e82ae807320b427b8acd158a22240308ab103e606d42a985510a9e070c0d988970016003c00b867d10de039c01c85930b0616a456782af00b204b41a488fb10aa23bc04183fd018d2b3e27b8abd159b15742ac855303a6075c0fc8ac6959713dc2ae85590aa6153c0288053055e083c03681d31593075c563c161036517ae32b85ea958b049c2a9854f03e60b1c15744f789ee234a55fc5530aa2037227bc5530a9e2afc27b88c105860abc561c051042d2aee2a9854f024e0b1415744f7957622d427b81b7112e06e44168025158301b4016467d8256295227bcac111a60b0c460867d09ee154c2a7817f112e065c4528abf046a0aca560c67d0aa6153c1578abf89ee07f40f988a51182065c0bf88968cfb1544028812d0256049c47d88550cfa23bc53e83b311cd2af616188d29577154c0c245b98b1216e255cc01b00592ade33586358cbe18d20c2c1f9035d05fe0bf800703092ad619680329563043c2a985510222044c43788550116038233ec86f11122ac42ae855b0aa20ff433e81091567041c011804a9563038c07280e7108620b40118046955f15441ad8357155b239c53e88ee89ef129c01985590a0a13dc00f802108fd2aae03b802100612aa6290857514a7294c2a14aa785b60c2a552c009001e05f2195c02106552a8e29485750b23199c2c8865b8cb6155a52ac5530aa203822e9c52114a9163e2a9854f0402137402c82ae82d7163c2e9416982d205ac2884aa18a46150a54fc5210aed162e326858b0bc20ae21dac52f06060ed2123c5390a32091c2a6452d8a5a15da54ec2bb046217742e8c6690ba12a6e09b82ba9533162c2f04a97814a08c2300c64f0c01169e2a785350af916362c685a68c1719a430546078cd2181a54ac55304da09bc11181ac952711b4288420d842a083402e4a9189be15aa236c00b001a11b2547c533078e02941db4a8d84fa15aa0d5c1f903552a2e0fb81ac8c371934327861a9513145c1de8381072d2a1e1368a7b02c22a160fc81ac95070a5c1364a8180ee00b253fc337006529f61b382df069109c62a9827704e129ee2a9827094f3153c53bc27b0ad529d602a8059029d124603a802e89170c2424584910a2105962ab86250c9e19820b1c16302ca1442539c07d14e30ccc0174a6f80ea04940a64a6d80ea29ae092814e82af01d4016415182ae01440a84a69866a00c2533c5190a6a1532532c0770061298e32b85f694c3113c2b5432b80f20cac0174a5f86c60c8c18345478a4e0f6c2a34a5d8cd2196a52dc1fb035d2966289854508e6295e32586238cbe188a52ac5450aea294e3248a518cd2199a527c5130a4a0f342a34a4d8126036a525c5130a4e151a1c4c3890716004212dc21b050a096a0cac16703ee0652200c41708620e142004199831206622a1c5130a85) (ReplayFast.packedGroup 6 0x125e2ae855b0ab2154c0e98109092e096425784b507fa221c36b882a896b15442a9878b0dba0adc0dc881a895f15442a98875104622fc07383fd0d39125e2a888a7104221cc45980e7056e0ff435040c58006031444c8259092e0fe444d88990aba15642a981d3103e06e436d4497818a226412c8003113615742a88553059e21c415b8ad70f15031600180c507ff0c7c1fcc01b02ad0c7e2ae855903a60c7c12c83f9025f15742ac81d30aa2154c411882b07fa04bc36e43f98aa2154c36d879103720ff445f431f8aba15640e98551114e22cc1fe86ed025f2074064c01f02ad031600183fb0aba0b3c097806d0236071412c815d0646167432c85ab0b8606940da8047063e038c06480c50106214a191c323117a220447a80670b8d0c8e1a6804f00d601a443a431f80da15742ad8047020e0a3604280a8838b156c22b8551114e21cc45988af056e0ff422287b4825f157400182cf0ab604242a88553038a096409783fd0f2107162ad8457114e21cc45988af056e00be22287ac8007154c0178057021e000c431886710b607a41468ae310de2c3c0e281af03660d6442c8819036a001c00b830100ca0184434886d10ae04945398845075e21aa146c203164507be00f8a80800700bc0f78002845b0ff43ce8b3683df01440f742298ae2111440041ef865200d20acc22b0aa2153c2a982590ed210dc3b6412f8aa620ac44380e70d35000e017810f09c62b2c590812f11ae227c01c88d515ce0b640ac884d010612e44548b1b161e223c00b80030b0a19642ce804f0766018424b4159913e138c01c88d5090613f428284990aba156c2a8812511b621e41fe84b911522c6c0e280e702121ada097c4eb09fa00bc27185050932015c284854f0aa604bc45088ef11c20564122885104561dac3c48259050e22b459a877082b323a42ad854f024a21f422b88ed088a15c4404412f8a1213f418f8245005e138c282849900ae154c114812f045a2c3c0e281af03660c8c0da8159010607bc1ff83f907fa0a3444e876e863f00bc27180570aa604945a3831f045b08b4459428d8a9e08ac427879909060a343f743f98a9e1dd4269877683df215447b85d7112e239c04183f8805f154c01781ef063f06cc03b831e87ff23d4472889510560fe616c801700ca00f400185870b2d0c8e2a8854f0aa6214c3c887df051a1dca18fc00700590c06568803c805f00bc271828f15c500be01784e315c60c045a4850909fa09142a7855304b20c7c450885111de08ac594876c863f142427e8245063e2cec25c822b11490c7e12c85510aa60c7c3b4422984b2142427e8245168e08a418fc3fd097223ea180c4e315c6142427e802f048a22a44568899108e22d4115831f060215442a788b314ba15c43bf431f916a203c2a8850509fa153c2a988ab09322ce43b5877b0f12095e12b83ff07f215bc25a84af0c8108a62a885530ede1da416480a5109500be536831f09c62b8c3d28b3316920c045718259005e12e443e8ab1155e15c43ce87a104520c8c027863b00c220a2017c259060201dc2a8855311122ab459b8323005e18ec34e80e710592cde47d855b16811e963d28b3714df2ae45374b378a1213f459b47a58f4a2d265a288d68f4b09645a388ef16521e925a3c4b90ab623ec1fe84eb1683115c5a088f6968b12e401c4b418aa2154c12c879d0f3611144444b37859208f458cc8dd014d2ae6567815694db02a446ec00502ad0c9e46c806910f10c7e5a0831f00ee21742ad88b3045a055c01a8acf06460c9c2298a6c845b22d428284fd1156126459c822c863f22b45a088b506b201dc42e8b3310e6237418f804f00c22ae4410463b8036299218fc5a10c76185443988b506b201dc44c88a9116615c41fe843b088a2c6418f48dd90e622b445a83591666141427e88dd009e01a44578b3706c62ce4459849904592376459859d0cb216ac46e88a8968301dc0fa805d115a1394457834d16660dac5a0804f00ca20845a1c01b15812d0645688ab05b2217445983fd069a2cfe2ce86590be60cfa599cb3303ca078c44f4b33966622a246ec3fd11b92cf61a58355067a235259dcb3b10a92c96247818e963b2c7459288a6967712e44234b39916a120c44c4b3383d2226258cc5510a0a13f42a7830109061264402857116651dbe58c876e9563154455848b9917223023cec5510a9e154c12c85710f392cde457836311550db60d18a62851f046c08e88da83470db42ad8131088a115c2a8854f0aa61e6c40081a3051e22a259ac211035d2cce47a88b3166301fc0f7805c965f084c02e4b2d80f6053a594c57111d92c6e41381c511512376054811b00b6154c0058081010a06cc06580c704b22ca2408c55106911e662a785530f321e5626987948baf22d40e2882c867b07fc19e44b78a9e07fc58d43fb83be07a444d41c583de07121fbc361068900e601c88dc85271564276422987fa22842b88259096e12c440883f707f604742d0863b0bae08a414947a591de141427e854f0aa6126447087a48f4323a42ad854f0aa6115c43e84450f412cae41481d30daf06e436b4ad990aa2374041825901950c7e2d0863b0c2a22a44558873116622d42b8843b087a111422188af11620c7c1bf45a58b4a013a429c85307fa2142556c8fb07fa2ab22c3c6470b0d2ab62a88aac94bb)) (q (ReplayFast.packedGroup 6 0x193c31744f38c9e18921d2c65f074912de32385b6895f195c59344978bca178a23fc5e50b9511462f285c08877187c30e44398c3e1842211c61f0c09104e30f85b2882318fc31c440f8c7e18c2206c63f0be1102e31f862687ff19a431943fb8cd218b21fcc5db0c790eae2ed85fa875319642f443a78cca155a1d2c65d0aad0e8e331855686db19842ab43558c8a13ca19ec61308450cee2a78580864f153c2be426d8aa609b2191c54f0af50c062a7857e85b314741d242938aa21032148c551081d0a3e2a8841084e71544205426f8a3611fa135c51d0755095e28e83a6845b14741d142298a3a0ea20e2c5190a99068e2a9827282b3154c13741398aa609aa097c5510825047e00f8a64820b01e44214103820a15a408140a7824a2c6201cc5f706e1004e2ed85f48007195c2d44001800215442a98003024623740704003800200e4009855d0ab600b45608051000500e60438af114a900be028802c802700742ae855b0aa2154c57a4003821a2afa000c00315fa00044338ae3005e21941aa8039025e217c431886100ea2bf442e81e5019200b442c80050026006c0db80a710322114031811f060104be57e886310ae045442e81e510be019c15b81ff1116217c0ff8afd10ba21640db848f0b1100e6000800315fa138c5714001825e000c0008039116e01d457e88a90aba1564064802d111e073c00e801b159e06dc41d8159104d04be0d18001000604e40e28a6f045204bc469422983fe142427e823f091e064a0e2c0750ab600d40168acf02a2094c1f2833508a504e60008075034609640018afd02722c7408d855d0ab2154c15a82cb019200d401681cf000e001400e801b159e0714053822d044e0a442ec86170b5e08a445d883d105220740758676845b093c25181908453096408d884107fa1e7456c40a7824a08e405341c58006000403a802d000e07fc59241a38002000c57e813900ea229c2ae8559019200b40e7801d00362b3c41a8821103a0566075867a8273000401c8002825f12e4463403980f607c401c8007031e128401a404f824a017201cc07b005900060018afd0072000446b88a9168a2cf443c8111116e019c57e8b1d005e2354027859d0cb217cc16c88db07fa0cfa000c55d00720b3c0018afd000222ec43e88ad056e095a000c0030072000409c815904b204bc03c8a6882b315741678afd116a2bf44538873056e22cc2a8854f07fa056209cc039052600062708000825f154c00e801b159e20bc34d4001800607fc01c855d059e046c57e8b1d0ab212dc02a8059092e0714097801b064616742cf86590c8e16ac2f780010272063c0af856e82732bf4017811b090204e41888030827304e418288e511c621ec1fe806b06d904e61aa834d11c500e60018afd051e00e446b88a911b60ff45a288db06ae21e457e84e5005e236419388d503460b6459f804e818b0084016403980062bf401c88ed115a096406288ef0ae213ac3d040c591da21f42ad85510aa6139422b88e90f42111421b879a8073000c2718afd09d600e447a822d115d00e601c88fb097222ca01cc55b08ae15442a783fd045a22d41148872805f0dac19e4003805e00e4001885b10be03240cb8858805f000c01c88630aba0b3c42d885f10ae0adc0178079032e210c42c402f90da215c2ad886908ae00ba01cc003018a00e444f88b70192065c4474039818a000c46b813900720a4c25c88a900f215742ac8553066a210c01880070036075c0d8431f83f6137209ec01f006104e6270887911b60ff42ad855111b2115c222874a818b03140018139114222ec0648197112104e606281390aa601d4064802d000e006c58481b08273000c1ff80c58aba000c16780c507f604e445d887d056e019c476887d11de046c2ae855b0aa2153c2a98aaf0ae2013c3db878d0b36030c32b86a50b6a2b3c084813d00da111422188e914e223aa12bc259067504e600180c5095e0c7c00180c5168604e20acc5710f6d04e62ae82cf0ab604240ac8053027215742ad81091112221c35c85cf105d04e62a8854f0aa60adc1fc83590272204c41580e70d421a6412b86a487f3154447d882d07fa039c350431f8aba0b3c43a88b9118204e445f41598aba15642a98ac9035d04e61fd811b0aa2153c1fe85710f6e04ec09c843b009e2bcc30a40c5800603142ac855d03f6154c0d781b302c2075c0038ac0825f156c2a8854f0aa621d445f806d07fa01741b28457117a11143da879b050e2002062c0030a1213f4062831f114222b40978125048a21440ac88ec825f153c02c805709ba01442ae82cf10fa0fe4097431f8a9e031402c805709ba12bc18f805107f10c7e001831e87f3006c2508030818b000c1fd811b018a2284456815d04b211441fc88ad117615742a8854f0ab2154c0e988290372018c36e81a50dc6170c32c859d009e10e44764451915a096445d855d059e21f415b833b8aa2154c3c5854f0f1a10dc476412f915a22ec2ae85590aa62caa062c003018a12bc228858307f2096400183fb023615742a885590aa6074c09781b900c61b741fe833b1146013c0ae85a28b07096403e85510aba15642a988bf07fa03240e7888d0dba06ec2c1882288a322cc03e8ab9029e114445883af075a211c45580a9001a297a2b7c1cf009512d62d0804e895f157400182cf1686) (ReplayFast.packedGroup 6 0x14842f748f995ee152247bc4c50ebd220e441844511f123d612588cc91df0f142f7444b826e112a422c42d1089213e1ed884e90ab01d401a43a982460ea201ec0170079047608e88549053131441448db80ca00ea3b4c1f30ed1101620b840483cb079458645d38a26174a3cec42b0f3922f621488da869b109c45e42d7869a0b5a476c4c508e9218604588608a9b09d42a648eb8aa2154c06f800d01ba01641a4812b0001151e289854691d32354471804a91cf0d141a1838711cb0b741144639868a0d0c00782e50c7206c2471c007001223860d6805b068523762b2832306761404134829291b7034c14848d98ace159446bc0d30526143c53d48c78aca231a46ac05300aa06b4007834291a7140c09c48c787be114a460c64d0a8922fe0a48822917b034c34e48bb843a08f245cc29910ad22de0ba84c90cc522d60f881928b77188c2dd48b3801600140c148b18be2150a457c073008d062e0ae818a9137106421086aa8ee7226c3b989aa915b10ac16c480d8a5e1494295880c83a301b40e8469d870e0a4a19fc5210d390b5e16b833e9157123442c48a982ce2a2a453c07515fd1e6633a81750d190ea607d879901b50bfe21682fe85db0d3c16a8319003201941e083c705da0ea41b747f787820f1c1e687f6914b01dc57f48a3806a00cc02a8009060d228620c8383072d1a7652985728b17162c2a4444b8d3a112a44fc17d04dd227628e851907cd226e07680e5124d2266143888e912f142c114403d837a00f244ac0f70091096e0d0825a91232aec000488f8cce2bb201cc4af00712236069821d04d91e2e20c878a911711842628472911322244d380eb1259222607680e51245221e28d8656910314842b9487d850e2a7a43dc41d0891203e264880e876b0e041da487984f608441694875899e29e2439c4cf0ad521c61c0839690df0a2429686738572125c339486d852e09d4167486b885215aa434c4a50305219e003818c8233046408d8a9c82e3142c287817090cb0874431c27704d9218609480a890bf10bc11648518036214242ec0211569216e004800f0712095a42cc36b0611215e29e832690ab0ff4065485385ce14420c5c1e303152146036803080530bdc014826e909f04ec426c1470a91211e4218510908b09fc08485d7010e0382421c36905ce0d0a420c339052120f61d18411097520ee05482448ccb09d433248358d1a025c3a243b192de25cc1d8894e905f154c13a856a905b135c29d832290570074019482985d6209e2308470904710b422b48218a7a0a64180481f8ace2b9240ec1270d31180620e8600903714d418048198842025c1184813837a24ea407c17508e91fbe27183228f6f089428847b58d3a1122302c5250c090d561aa8423072d1e96050810a8f43257c4aa80e712151e761ef822c8f3310940a7478d88c211ca3c5c38307311e262998a9684630e041e0839882d7149c118854302d619523bfc43308051dee07680e5124918be317836c8c8f191c1cb47778ad20b4a3bac5130bdd1dce075893083ef07dc0b3818e8ee3131c2698aa282db05b40b785108c3310041e284310c1a1864224476f82be063a3b6c357095d1dae29485748ed301ec371c12700b91b6e1b5830c8daf049c0f982c70559199e33386488d73295c2a246b795ee292a2e4c24903890fe61fc85c88d4b00a405046a183e60ab234ec43b074d1a660fc805c834b056c0dd81a488d711ac29f85108cef001c01840af8252022c0574669897a0a0c0cf81388ccb0a5410e81388cc7117c239460187021802330c43b0ce118061dd857707321804336465f885615aa32ec42b0459028e04380d8813f028c002809e8cb30e1c1164657899615aa327c51905ff09fc266856a85f30be400482fe8c8f108c1d34645884e0e1c16c463f870e08a212fc28704bd12fe1d18411097d18f6141826c8c7710a431cc0d3052518ce30d8542880b10cc20246318ca6150a317c601073118b6290854287530ea42fc462788d2119c0084625870e09ca30fc50104e518761058b2e8c2f09dc2b5461589b6136402e814106fa115a309c4db00b9051e2f082ba8283051c0a0805c8c230ee42a14605877e17ba2fdc283057517d610884ec8be705840d645f18c9a18da2f7caf70a8503ce09b80f28bd32c2c307864d0a85179623084be8bc701bc02e45db800a05f2013c0270091176628d81828baf10b408645cf80ee03122e5c065003200f2049c0d901ba024c13945c7866600d22e1c12d0151125624a835106b6290224aca45069e290a249c493092a14422e0c42f0ad516de5a1810285c714f419142e185c60b8428845b582ae049400280a88b6713641914227844e02b22d7c12d03e60b0c11b82ac89cf0abc158827909cd16ae0fa82168b53015c0a645a3842e168602d837e8b3f008c024459d8562139e10e8a7a8397139c2b541c9839607242b5459b8a3215aa2c3c5870559165e01280488b13007c016458784020c8a2c2c2d50609074600d8048839b07442b381cc8b0701bc0254581825a02b22bfc073009503fe07f81010ad515f608e84ae8af7021457880a8848701f41bf423b8476140c121456f8aa62a1a2abc02902f915362a98a828737145c1cd43998a2e0e622a2c5130a8915262898548872f145c1cb44758a2a11d2238c51508e111ce28a847289fb))) (q (q (ReplayFast.packedGroup 6 0x191a301c17514b10e5e54e8603072d139e2738a9491b3106420e87d89003106420e88008dcf131c373459d81b616740ac416f87662462026c733009a238c52a816e8c73159446c863906d223720b7c5650abe2b6441684cb06721cf439c868702de2364325819f1485235626685670676234c1b484db11aa017256cc5530a6a206c53283230686210c172829304ce144252ac04d11c60ce4210882d0a2e132c26183a50c9605bc52a4ad1800e2bea55dc175155d238e02684cd15762b4426583390d0e10844714ad189961ce2565c4350ae52aee2b2869311b12ad626686c495630c0c1e485430ca2103c2424a6987a21d5a521c6350bc9255623184d312a9198621a86608c8f145c32348d78aa6290a458c19f11621792429c76709a61d8a260c4c10e5516b62d686d2828f14d4191404d828e0134534877110a61cca3b8c2a50ee1214e0a3804d11ae1a1c2a9842904f2214c520863891af01340a388d6953b102c4134a6984ea2b2a46bc82d0672235c210851714ab1cf439c853515620c8a46bc6f10842145c1d2864b02df1cec2918544809b01340b7873310a61cbe2108686809b1cbc3994025804a0132429c42904f2235a3d2c2e510a51dc652983428de31314378472f8a2e05bc0a387a5054a0d0c3978a550ad210240ac84a509360a0c36887670ee21d8a397c8e90a2e0ce41d184110936129c39f84bb11f60f4c3974a558a3620bc52942a5801e00241524a5380b6015444f44bb88c6134c25d48e9898e1b123d2c7a50672145c39f873d093e0992471c63111c51e9631887a50672238e28b873f04ca0db427984a110521cb23d2c51714d21d820b7c16f0e651a4e34988e311d21e92521c27901a60a4c27c856a82df051c0b788e911c61a4c20a84210f4a1a1a49dc275043a0a5413646f1898e1bc23d2c27901a61e92470c5010525227e10b89aa8fa30d8454e416f828e1a4c0b78ab48d27002c00688e082df238c0b7800f054b0b9c16e889e82df00440b78161034f09bc25382fa828f051c20a82770aa624ec0d38a4314a6185c15284f9052609a456c840784461aa420f87ce8447107421086ac834f24ec2a98277028e10542cd8339034e1a4c20387d50f521aa413b8555083e1f3c3eb8ad109f6146c09c87d1050611841118aec880f154c13b84150b36155420e84210d5a1ad4359869f15a2148427d851b02721abc14184611576088e32586550c6a125c25d82b909a2080c27681cf03a60df42cb41a79276051c19c819f0aa609dc20a859b034e1f54354841f0f9e1f5c568851b0fa223042f241a78aa609dc20a859b083a108435686b50d662b44290851b0d5e179431b864d1575051e13b85531276069c0a3859b0812056453d8223043a101c52a8a650686002430e8869039d295652a86930561101e028805906860024024886903a9051e399855304ee069c49d8a55080e234c1538ad9028e1a1a56cc4251482017430e837d03a6178c22b4147880e069c13b8acb0e3a09dc469828315821cf439b813707a2051c37e4ad786c2114a203c40715a2146c28b873d0e7e18c4534c3bf11f518c62628738880f1cdc13b81a712761a4c20386310d092956029805b04160d0c0e9800900911a4e10889ab039e074c1a18025001e012402980730bea2c1426e46318d220f4434985210a86192452886310d020a242bb463184ee087409c82830aed101e203871c8983134c39344078e7a0f4439f85210c6204dc21d84350891099639c873b09a620f20d3c93b04ee2ad428d8ad1098209945658617080e1024399873d105a2b040ca81a7049620b434a86ad0d6206241e884a707ce27fa0d3c82d034e080c39b871d0e76148c53441a78a36069c4d5834305ce29542818863054e15e402e807909d9130655a84a509821cca568c4250c2d29a61e8813714d1130655a851b033e185c21284c093570d844d544c186721cfc39e873707a2130424d873a959f0e3c06b82929597154c14b8a4306021024564c5030a99211e1b0834284cb154c28c85351036166c1918265080e211a560c2a3157f14f41804ab58672067c55a4abb877e150a55cc553043a11aa55ac8850e7124ee21480d31275167606d859c91a7234c1804ab189a220f2557c461098a2ab60b284729547131447d483d88c2131441e4a9d829a115a54bc389045a0b6416e809900212a2e28e86178aa6185a544c52b086e1642541c5470e112396008809d11c92916541868d148a1c92319c63308912a1e00482dd0452021c04e4a838a2614543af4a818512051a539c52511dd29c6005800d0366016c1a44a1380ae01645094a6f82560aba536c6a501c2042a534cb110a85248e0cf89228bcb13142f24a138366003c1a44931926219b2094c1290116036a460c521118218da4dbca0f136e11145094a658a6a16ca52eca510aed290652085b294ab154c28882650601294e2a982a71485271e26989c6948b248c3a687550ebe04dc30c4a438602290627a856a93570da427649a7841e075a4b7c05702a9199e333854292ab0c0c242487b82c209ba330c5770cc221ea4a7c2eb151124ee14984f90aa2185a0a3c147149524c63268aec925b144c28b8748924f0e943258aec89831484269846311621302492c5f11541221628a892281e304dc07848839106110422388849247131423084be91f7) (ReplayFast.packedGroup 6 0x108c21c873511d209e41c1875111ba0e6406082e9012a1bdc2b787d104de001c2b285828ea31d4439f477f89ce1cca2c1c1070b06042a17dc007001e0bea239c665115214f423947718f9e1d5e20b87cc8ddb131c376475187061dfa395c4c70ddd0f5e3fc83d70f891bde28684690fa11b9e10282b88ce70f143a846698a6a17d232ec369028d196e1e683c70eb1195e1f7822c8c9b10d421887528c6f10c439a46338a2623e2318c4170e69184613c83f701a209e41fb8611019a02a20acc26d0a06056230dcac90be9182e32d860b16151866083810b00de05520acc297152a05640fd83268c230874151853d107a09122fac297060117c616e83428b3b131c37b454788621ed409d87b289e7118c26986690ed5139e21784d584f2146c2a98656897f05141674499818209b2242c6730ae911ce14a821d10750fd657689270c9229441fa88e288d7149c4774405886a0f1419f42e584f20b92200c0950262041a1fbc21d054609b2173c21d054604e2172c26d0272033406888a91075099616e834681e3133430b40d5809a0354078842b07c2114c1b083f706860e1c16e865c81e303541328345093e12ac2528a6506721ce4262873f01e21cd42198a9d0e75099606a804d0a3a109c56c804d084e0d3406a838705262a1c28e834305ce127c261826481e31f8407887bc84cb013406a834d094a0ce430782e50e7e145413242e7905e185c52942e58ec21d543ae84351539035606a873c851301c427640d581aa01342a98345068e0d841b4800f05ca0b7414485b30676140c28f8283052e0b9c2158457090a08a407a82790fa2133452042e7868e0b741728009001a003c1a282e7098a10042178a9707721dd431b884f0e6d100626280590a260ce434480db09e613543e842e78a3a154c19c82e7085e09e42b584cb0eaa1eac3a686190e490b9e16e82e7001a016419c868901b60fe426682711356067c0e1826f14890fe628988e915f10a2606a834705ce0b94004800d001e0d141b4836100b629f40268339051209d42fa8ab90ee218c40d6866507f210bc54b83b9080a100449286110a261f9455144018ea61d6c541864b0c1a1002202c7550e9a1d8438284330a8e2a7432684050eb90fe61a2805b068e003c1b48361157206b433285f50c6209d4173800d00b229f419c868901b62a5424c828307f211cc55b87570e9e10cc56a43f98ec22adc3ae428981aa0d1c16e82e5001e0d141b0805900b6013428e855309ce03541a382dd05ce0b94004800f068a0da402c805b14fa013419c828907f212fc2178a9707721674290892508d617c4308c4a107dd17c629087270eae1d3c219813b0c6511ae458846a8b3b1cac3738884897f11842628277068e00341a2805900b6144c19c8689097d0fe606a834705ba0b94004800f068a0da402c8055009a0fe42ce842f152e0ee40aa873f0be2126c39a871d0e6e1cec219813b138d17c63a687250eaa10cc09d84490c362bb22cec0d5068a0d1c006828904ee016402d859d068e0b74173834506d20d8439c84cd04de070c27643f98672155420a86e70f5608b4290849b0fca12ec2f88610851303541a382dd05ce0b94004800d001e0d141b4805900b629f4026851d067223a415281ad051211ac1fc842f152e0ee40f3872b110b1d4c3ad8619827618621fcc05900aa016c1fc446b801e147420a860f0dce08b413c83b9124a29643f242898aa61eac3a687610eaa0a24219821d08d62a743ae483d915204e23f2c757082e1d3a144c5130e9a1d8439287550e0a10cc29082890b2112663e885030932295445481fd02b11f4653d8a8504d91eae3a684170ea91a26344868b08361d2a344c417083e1a223b8c42b117e2392202ca550a061012373c7e5082e1f7a273c42b08ae121411480f504f215ac26681ad09cd18de3d684170f5513ce4918270897f16740cf84be89ab15a411683b90ee9121602c842b0fa10fe62ce8567113d035606a873c81e314ac23084d309760c0c31b84fd0909035607880d5009a14742138ab5105d035602684270a3a20bc26580d507f21ce2239c6d307f3144c55d41a594ae150a06ac04d070e109c14980d5069a1474417860f09960fe426a83b90e7211840d284cd09861cfc36285210a86192c311817508e513562138387045a191416e802b05f9104e46084ba87f30de446341a5852e2352078c04d084e0694078436d89961dc20f3c51311f50696265877109962a2a078c73d01e201341c3842705260354567834d153e183a079c4c50dcd03c6078804d069a1a1a078ca81009a0d341c384270526035456782550de2144c0608339153e0db41d3864d09e6104c39b871d01e603c439c8095107a221416c822911ce079c1dc82e906962a8447d88ed09aa0fe40d24a9f8fa20d0c007800911c91f4602a87d095031334026842715151f8e359841f0fc514b61448a4b1502192421f8a510a59183e39b841f0d0d1016219860f0cda101431eca9f018218f2152c4cb05492ade26984bb156e1daa43dc87b035917d62658345068e0d841b485f505492ae626685f48d73131435c8826924b131449284ba953b12ec55b88e2872f0bac1cb416582ca209a52ccab9056204e42818a55831a126243dc46910f5290e20c8734809b01341a2834700aa002401648e389a614a42b948dd8706)) (q (ReplayFast.packedGroup 6 0x177c2ce86330ecd198614382ba8cb71b9c368463d944a28e42b88a3a856f271450f82b70ba518ee10f85108c170a1c5544499870e12622efc5df0c1518e61208615811e1442304c05300a20aba301c5e909d91796301833e843f087c2f2458f8b1e15aa301c6e91132180626986e08bd3014c02a84dc8bcb0884008458f8b1e00022cdc4c1069a1ca22c8c33f111e0a1c3ca458386fe13b226ac0cf05250f5e2c184d507ad160e3e587fd079e202a26ac3d307a21f2224cc42904e511ce0c4880688c3050402e804310891006216856a869b24c444042e584fe010c10781d284db0e341a1421987820f2c3e140d1829211ca066c0cd04321004136834d0a4a14542a1864b08c2034439a40cd84da1004066873f0a42200436240cd819a0b94026842d0a4a1ae424c82e9012a08a4280852c893314942a186530b1a1bf405280ba88031004136851d009a154c21682790396114a239c42d08a91006136804d07c21cf2158c05300a20ac21aac37706fa0172136c73306aa08741368693098a14545218472874f02944cb43558d8a0d5439984c50a2a09e42008419074e1cfa200c26d06aa13542f4875286ab09b439982e5093214542628355083211ca1aac6c908021c02172c53d05460b92136c26d0e7a0134287863b095609e421685530b36130c10e821908c21ccc5218355070622a21aaca430a2a1c042c883548ae72c041b8426d84da15cc06986f10e6a145413c873f0bca1cca2b9c04d04f210b42c143b78a560edc2b945e588320e9a136c4990bca09b43ee84190fa909b6066804d0a6a14b2066c279054e033413645fb8a9626422f2c6f10bca14d437a85350a7614543f683a3081622da2f2c73d04f2126428c8885019a14b4026459185d61eea296c42d0c2a0c8a24cc04d085a22f431c88d6874f10dc1d344398a2629ca026c04d0bf503461c28642809b20f4068804d043a1b2c38184018a4e151a068c439107a013410e84010c620342200c6c9078a1002068c439107a013410e859111aa196c06844398d2601321d3c385074e2a2421c82830932100a208c4370821013602683cd0a590136296804d0d961494400452d809a1fe21dbc609076d013641e83db0099104632586490c1a294431e8402809b1044026883d0bca131420b85150a5a23ec369452d8a4a14b22f2c83d0bca17a629088008bcb1044026883d0bca24ec06087d08bcb1044026883d0a4a179429687088bcb20f42928411009a10c42f2852d8a5a15322f2ca83070a1fca2a3c461098a180a296c0c10bd1104620885910cb511ae29086668823013441e84110c22131428a846b098a105c28a854688d7105c47d4411809a034441e44018d7e10c41c287f3149503462628417118d0136026883d0b22100428e842f069a1adc33980d10c621d4c28a8aa281a31b2413c829701a204e4380819f1496192c3118635097a1344193853b116e1d3a200c04d0e6a09e40698a7b01a610a431d84f90d6e067c27384290821013641e85150b2201342b68401069a1b2433984c90c621dc2200c04d0ada20f428a859108021b24339875709921dc2200c56d107a09e4069842904da0a0c23586c7078a1984200860088d709e40698a7b033e10a426484e7082314541d1841110821792026c04d08d60d345608752809b1f8441e85150b2201341a686c90ce61c8438084c90a59013641e8591009a1d0446c86c911ab19cc46a404d81a610a402647e188d620f42c8834d0d9219cc31888d48c830a8c29e86408d6f130c417452d8a5a1ada3e8c3c50fc111ae235873e8d27143c31d44d581a609e43498a7a88d711ac3e888e508d613543a2841d0a261bc430248e588d613542c8875e91bb2c041b748d58992145435b87008f1b1e342a44801898a05d4400446b88d61cda3fcc5910eb111ae26a86f108d620f429283d1083a1fe2463c51508e520f62c8873c88d716443a484c5107a2b043ab846a907b131413c80d307ee139c235c51508d520062a1878d94ae1e323fcc5150bdd1fce54786070c910d5629983548fa313543aa4641843a20f445d460b90021fe22c8c73709aa164439c45df883a105c3f945838b061f422c8c4d50bbe182c13c86f10b221cd2305c0d51179177e2ef873e8b2310cc20b851508c214ac1c285910c16190414180c1043209b205cc09501711ba626986e8897b118425e404d809a0a42349c42901a61a4c14846018c021b4a3abc41d0ead230603a810c916307ec2d346698312121a2efc6690bbe17ee26a87388bbf17ec2ef483b814a02f22fdc5530a3209e420a856b082e20ec39a45df89aa1bc438e8515074a177c09d85fb103522a6323889f85d61cb21cbc3cf072d22162a987d114f6002c44242e185c20c3a442c00f072205b2437c515155d213e0fd81ac8b07001c005858286ab0e041aa483b8852034c31c82908fc314942f444d5894a13523e7c05906fd1f1604780aa882702c422443f587ea104a2c1c0a10b051ef61c28431151d1ed611a81388f57002c00783908eff0814437446b88d61bfa273c41d0e65135626a84e682b30a5c0ac44d5885213523b8c8fb0ea51d4626883228def1bb447d40d184f203422b7c8d90ee1139e39e84e70ade1cdc3fb8631125a23a4239c6b70df903461fb80cd01a211ca2b7cac109ce1fdc3bf8737125a290c474821d074e) (q (ReplayFast.packedGroup 6 0xf7c4564797837606e44b54403870a100a38dc8890e35112e20f844a844b003c0068224834b069410747558a9e15aa038c1d500e20122365c075027919a63aa81750d9517ae46482ed1189179e28e874288870ee4441844310fd111e2f585e68887110c22388f282cb13140b243db87b61fd2130c1a104c114c629886688f27048c30d47918086075a2e0c51d04fe170231cc23d048204b431c80a88e1b01d40a746ef8a3a1544213856a8ccf15942b481d2898310bc333401b803613021e9c82907a60692015c02b045903b607686ef0e190a4e043808905251dc6217822881db03b4386476d83f606ca117c531031208ba1b1c36306191d5e2b783008ea7114c03e84548e9f1d3c07580e512551d3e49080ed13491c6e38d89108e8300240184723922e257407389668e43255c07389608e37258c07389588e1b24a4072891e8ddf03ac4d146e782ea1d7a36fc70502ea1afa35dc27d0211059e0b38b248d6f0fcc06d469781b20bf600282fc84bb086c12e42fd801a0bf22e3c0790b8d055603a812502a9186634b81890d75041e30c8125020d028600e80a08d3b01d40aa4693815a02ac028800500610b7e1b382df061d19f6212829283ff07fc0c9467395ae09ca1cdc421012e0e6a337c50b0525199e1c4822c8cb7103c337465984f62c7a31ec12301b118c6160856a8c27109c34e46098532093a2f7c2830601030e0618b0a8bcb10bc546422f84360a1411745df912e09ba25ec4c50979175e2a78886841f1314413403d80c600f208cc4270cb1044608881188413083c104805c8b57109422b45a38a6a0c8c100881a8b430074018459d870a030c201459b860628ba2c9c14b0add164626c86128b1f136c19d456f853a0a6c02e4449826e107c22445578086269a260c06d00951266318873688670a1c386440184fa05242eb438b870e0e2c07043d78b9e075a0bdc05312dd005600a817b002a09fc42884cb06af075c15cc213006900061a28000834f11a40d3420b899607540eb826f041611a40d94015802a1cf20dfc1a1037d040e5218732802b0f3400a873e81fb0e1c14780fd0451005639e8015020614842a18655092e146c265833f0e1e1b1415c871c867f154c13c840080770bdc01940158e7e126c0268103002a1ca438d82870ce61774528876310a61daa00ac33f009a0054081867d0d6e00ea19fc04d02060cfc00a810306ae1264026803b8e3a00ec3168655092e164415c851307ae1cac3cd83f50f3d0f5e21987908077179401d828715521a4c21986ee86af040c265834d94a617c219fc7290eb21c6c143865b14ba177215cc2870dcd005600a873c834f132c0d342b78aae13b208aca0910262732030c061141625040dd89d680c301840db81bd1279018649b81b913a100ee1a686de802b1cfc1ab8103009a0f5c2a48655092e126c030867d10a2132c07182b9067e164414883e701fa03e400a84d115520a1c2ce8115153210fc3c940158b22152432a849709da0adc2608571057615bc4c28a151292045c00a806703c21db42c9803a867f040c2c784d10bbe0cfa2c7c357020601341eb867d0522018426584ed020601342cd84c18c12168453742b986ae040c02685490caa125c24d80610cfa132c28d858f098216441f3859b05060aec09882b88b370f9c2cd42b9856e15c415c44c18a36132c081849b06ae19f42c783e70b360a0c2608aa88b37094c31e456f948e15c451f435780c20af626589ab0add0ae655486670b590a2e00f8032822b148428984c70bdd01862cd8103009a155c2b7849b0b56168c10188510a92195424b82b9057a1cfc08a8591051615c41f3830d129a29241ab80610073111401c459b8206126c3d985df0b3515be15283428aaf016c2ab43d78ade126c1eb46f7804200ca36ec0510f9d0f5e1eb86dd0e3919f6217867d020610b4214841509360f5c38e87f70dbb24b437b82870f2e16442b886dc8e0727844a381bd14211c06102819c8ddb015c56145a380fe168a2d5c5e90b5519f6216804c8aaf015410b410390a2132c28d827d020610b40a48401021204342ab8831163d040e13e88510996040c33e849502f705ec019467d899610bc39085568c03006446d45578a3609f42b58505105e1c0c2ab826e820709f442884cb0a361804081882f0ad6154433e8211159a074c0008a1314e229b233ec0c90aaf09f4084810d0cfa155a36ec6ed0e01040e30080c90c0209f442884cb0e46040c10881790dba074a2c1c05300b6160a352c12b01c1040e30085db0d4a18042ed87230852214408180e100a204f22edc00b0bb51c8e13e804d042221e41678295049d180613e88510996146c300882f0ad6141413787030e43051401a47038212043433e8087106200ac00082dd00211c0639589268ddb0cfc21986ed124d0d1e1a3846705ba09ba37bc92d0dee1cac47d87588def24b437b873c8c031fdc39f84cb10a209f424a8415125a180439e46f7911e10cc37b41a7800e003c0d344958422075a1abc35709291be649d824e8dd308440e786dd859e1b4e0fc81b28c0323a447d434d8c021b74219834c8cfb003c005855101c219f402c88110001170e12085c30479195e21786568d93141c2b546b7870e195a349c4d30df119ce143865a8ccf2bb432a84970dcd177e21a87228b3b10d436f43d787ae) (ReplayFast.packedGroup 6 0x16a634880970e910976142825c8b4b29443b545878a1a09022c2c091152603622abc5690ace19bc1374307860e18b2284c2fd04510c164218272821f140c27d85090a1e20a206fc0df051d01f603e810e844314a4182408b8442022a29fc52b159512fe13e84be837f131c0df44f7884a19ca25cc27d0aad033623780cc896b01dc40344958a822032232c4cd08c9124e213862486670ccc3e4407380e6009a1fac51307e9123e26686e88917145c302446b899a2c1a1cbc41d072d03f621480fc88cb09ec24a4219879a08620acc27502b111760bf818302c2199a21fc06f004d10460378894881307f40c943f3899a17021d3c285074d0f6e299830308be06242444325864a22aa1d6c4cd0422089c24a419b8312066a1d3c21b0f110e16289892686cf146c439410f86ca043a1adc3cd074d0d6619d84e5059d0d2e292845d09fe1d4455843458ea600d2196c54b10f10c862668a76863b147432f43078bc219820b4c27b02d10c1623184d3090d0b5e0eb81cd04ee1db2138c189014a08ca120c23f048207f401c42598a2e18ba12ac51315f108f610d864284730a1c0f3862d08d6195421f84970cc108de10680ca844f05fc0c184cd162d085e4e589d90456262a0f6c32d05f107ae24781fe81bf09cc06f41e9806e06e408a41e580a616a20f1c1bd037227220eec68f012e1d1a0ecc075103906962c38300823709ec08d41a3810e036a045c93b0cca0a5404581f70489063600680090139062e53483da830310d43ff416f8a02143c11f416984220b2a0b3c27d04ea03620aec3870a42191411483b905d20692092c4cf04dd04761c284108237133437741138a1a13fc11e410f84021b8a065c27d059d00e60b4818e802700e448d801312220ca4040c8ab001200ca009c0cb1212059c56d8915024a0d14480801311fa044c1a780b5122e0cdc56e8903158a2af40408197120900e648c8adb122a04941a9801311fa032c4848167068a2404089803881971f0c19483ac811b0d3c189858481030d3c01a885d0066014c487800706260b540c784810609004e009882680ff01fc412401381022444009816f11f90206194800d000a0c1a009c013000a014c01640138026023c046800d102e205404089110652122a040c10f0026063448287f90b6a2422033c3f30691004e009890d031a2414045808d00aa019c04080cb12221fe4484890b0b5e0b0c13882168197019c040890706ce0dac48984b91235019e0928915068a019c480408180262434040890b046e1fd2040c081001603540d94081811623fc0ec834b096a13dc040800b1232244c0ee811c8027022c47f808d0102002c1418013023613dc0ae8369019624620aec08b11fe0034046811b09ee0a0c040800b12320d0c065c913023a0964065411b801a02340478013011623fc08d81d902ba12d448c8817102a0d441ad891109260c8442c415d821e017c092805d06ca2452009c08b05060234005810f1236004c02f812500ba24541b089130972032e0f189068027246c065808b11fe076408d818d120a05742d2801315d616e400689190302120c48882df0616297c489831d122a0ff416b890e83030a0c0c68905011a022c005810f03c6241c113818a82bb0d741ac88108197043c065853f0159032e48d808b11fe046c141818d120a023c04680050016205c40a851108ca078c48381a302ba096406581e5036a0604481817512320c9c2b887a28197076404085c515a613dc58980cb06ba0d641f9891114fa244a0f1c1b310c606b20c6c2390319077612a81b2831b002c0c641d983ba0764005818d03ba078c48d81ed0ff9078e0ee81d900162c920eec1d90016043c48281dd03c6242448381e90c3a06b20f4c90503c6241c0ec800b036607ac48d836912262464204891503c6241c0ee890903d22434040825504d223fc1fe811d0b62004c16b85cf121d10260f5891b021e0d942044117822e202a413c10f01510eb64888337075920960fa8ae0902701e401a412580d2209a087c831107a245440988fd021e20944828125120201a4096890d03d22464188880a907b0cd4418c051006920a60b681b2904f0d1448047fd8ffa2432412c81311fa014402b802d000e08e40c64813868a240402880b5006a0cdc48b406780ce13ac484404f80f6013a1a2c813068a2442409c32910a9185604686149023244c16f891090170d445314321864224522dac07700b910260ee81e312122cc4483416783b2076c0ee81e1120e24140b3891a860f0c1c02a8030868b05bc2da88fc801f07ec1b48343068a003c20481b301e206b211cc2391215201e56880308ffb08d448547f9832e240c56e83ad922e0eb448c47f5821e02b23f9c27f008604323d0c5b300b91d6607687a08bcf19d404b86c689ab10a426a43af8a32084412985e710ee0ebc45388cc875f179c43b8759162a21241d788d08bcf179c2758131066e158428c851d08ae0f9a2f3c131042608442b0851904a600d44668ae90bcd1fb627584568fa314643e847e18a32094c41247d184a6230a3e7c51911e91d6600282130059179e28c851d0bce0eec1e287488bcf14643ac85e6861f0dac1874759877e1d623e5c51b0a3a0be2048c09101b11f2603c85a08f8701dc01a477388421f4a1ccc381077e0e62391c7730e451e7e21687548f37))))) (q (q (q (ReplayFast.packedGroup 6 0x1efc35843d78fbe1eec4aa87da878b1e9c4aa87ae874f1ab4354435b900e1a1a17fc7970a7a1094560832301060da41a1825d04e3003406c425b884a1152128c4c70c6508ce30e879100b908be2aa8660833715a42b385de81df21441eb40eb877e0f143a140bd89ce0952048c0910a21000e1e680030df902ee09a86e4817300d4428882b1181000e11780030cd202e405d85270a86195424b86510b7e02f40998a990d8902f633a82050336126c34740bb81721b0c26386850a4e150c329858d014a02ec05e80ef0c6502e612d854104a202e42a083ed0d2502e607584cb0a36149c2a186490ba210ac30b80b90fe903ae29385430c92174432585ff01d6132c28d85270856185c385821b014a08cc24d85b684b71504128854107de1a4a117c541000609441ad851b09960cfc17f84a70936149c2a186490ba2194420785bf0c961754138822f040a096c0cd8718845f08bc1d386e0845f118c0c4822f09120c0c36c42718a4e150c32485d10e161c9c10d827085ff10b413f82ff066e1f4a1adc0030a82129c1f7835a8133026c04c86268b0722d40c981ff0b051c4e25383ee8cd3129c00140cd885e03322dbc1890e4d033625387d280071ce438e80cd000613141e9c72f0c65000e29385430c96188c445851d07a610f4215800301e21e6405cc1330a4e150c329858d1075000e29385430c96188c10784c507260ba432a84970ca6163432485d10baa1fd4319841b00061c4c31f80a5026602e21e9c54104a2054434589bd066e0fba083c41f0c65033638e85270a8619242e881070b6e03342a0825107a60bfc19b872c8b6f15041f5835b8a8209441ad80af15de05542db41078a4e150c3258623041e0ba438e86490ba2041c33480cd819a0e9c40086c08cd310bc13f84cd0f39041e38e85270a86192c311888b0caa125c32485d1020e033433483a702762a643604107885e1504128827f020e029442583f281d71a14075871e85ff1f3c46782fe901705d4361479d863a141c114879d105507960f285e28d271a4c1ad468b82661a2a355c54f07e5105e20b86aa8feb1a141d3868286e710943fa406b80d60dca048c5030121123e13d848e83d3080c0f44397898a0e5a1e9c3d30e65041e57781068d1704ec345480788361cd2376c4cd0639143e376834300b2028c30940918a1e024433e469780b21a5a2d8c3b908b61fda27bc5b106010f7e0a4842d0802021c35d40cf80a2033a178c3df02320e1c27b86eb05e20d0a3ffc00d0685198644d86610d5b106c3e64417882e1ab23b9c7730d611ff61b282b28f0b26fc4dc83b313111e0629385230f09060621b81808ef31e041e8877889cf139c39b47f9849e0b2a3d4c6b508421f5a34fc7a908421a7a3fac14308ad1cbe39787328fcf084419e4305884a0c122cbc597039d0c1627f83048fa7175c00a47a380de074a375c6ed0c8913ce26386ea8123024418040df884a037a182c50b060a0c8a0f8c1f703e10aa615484db10ad090610e84f2810b13fc28685050a16146c12080850152015c09687a28f93014c01341f1831e07c40e747c7857e15aa3dfc41b0fb51e8e234818f0225165e2cb81d2889310d4224415380aa01640a947978a7a0aac18047898bde2a6a0b7c4250ad5012e002804a807305bc01c40cf827e09f421480cf0edd1a5e31f86970c251dbe55986ba8ddb0e1c21383af81be021c14743ad84f60eb21bdc01d04510dd61ba837b00b90b661d786ec805700ac16c475b886e21f21a0c273117e0d0442346a790c2091227cc4f90d4d1d560e88464825304a41224753903604ac3094509949a036c0d185088bcb14742f24751834212f230fc62107fe12f21c4c38905b113e620d87ba89d3032c30482d2897f038435d4451879a1cc203ec53500fa051a083c0af020d0cf614b80cb097e04fc2c8833a85130c9c281862c850b149412a419982ea22dc102862b08a20662136c4ff0645097633e826d052105ae4578289008d031e13e8429117e031c3aa84e906fa0ddc2b7881e8223187c19140e98a7a0c04155852c818f13e427a84d50a59020e04982908007086c12e828502d6044415d808301d2031c001833c83f306cc3b681f9064d06fe44581bf0c551d2e13d82d28e93148c12a46fb80fa0c8a007c5f509ea140414b833b04ea234c30d8425001e09ca30ac615015109661c08258847b0e0411e46ef935e278c22289de8dd31474371c42b0ea918fe213863e84f309e4446464d8a6e0712317c42b08a512761c38a4c888f07dc45d4399885e09aa075c421012e0e62072c0e501d6039c4b240e58026039449742ef8c9a18bc3a542d58ac2114a032c065128a01ac49f406580c6019450741bf88fe06fa0dbc1b712650ace19182b28033006418982d5011a111c177415f803e127401880530ede057c582413984ee04e2348c5510a2200461c7838d0021127600f802d00a61dbc0af849c8ce702c405989c08cc31aa4359889b09150dce1a9837280fb0c0422a807d08a5197e1be84ec84cf0da41a140918256099c04846438f7e1f4c17587e68c5f10dc3ad462d852e09d409c462581aa124a302c797002517861e683c70f8d171626284c70df5132626486c48b8309fc34845b980aa01640a641658a2a05922dac9e11422065c4ff453188c614c22d8c127034916be3a9814d08a9) (ReplayFast.packedGroup 6 0x5da0c3c42b0b5d05de29e854f0a36087c23b85108047008c2cf415b8a261524319815b0c9505ae3c4872a82530f3439f84950a86194c21d8651081e129c00b812902ee141401384cb002e02f42a0816b063a0216129808482ef005c24a85430ca610ec328840f094e132c137816b025304a41e2416b804e0ba40b58017094e146c21580f1092a150c328840f081a0c6c39d84d312aa10cc2e9416b817a005c24a8027094e05dc0c585430ca2103c0b58186831713fc28d85410856062c33788610199062e24a85430ca2103c0b583d7070905ae0b584f2830f183c1c24177804e129c265826f002e12542a18651081e0d34474838509260f5a06bc0d70c2505ae26389550de5056e1d28416819b094c06641018a7a09dc151844705cd009e3998027017a1504080822302630bfc1174101877e040401384cf0a92192c2ff887105d2129c137872d06961cea013c541004e1fdc24a8017004e1514329843b0e3a1cfc094c73708921a1a013c3cd0202125401382770252005c38e85430c92294438787350eb61cfa094c101004e09dc24a80170252155c060872f0a86192c2ea87750e3a1c3c39f828704be12c455441298202009c13b8569002e04a40ad869f0f5204c43c7415b85d2040401382770ad212542a1864b0bfe005c38e879d0fae04c618381310656115a094c49502521a7c3b987a90842134c305869a82530ba42a1864b0bfe21c2013c101004e069c0e8846a804f0404267802704de13fc28680170a3605bc05e871d034e07c4094828305420a7c1aa858b040613b42688aa90e7d009e05e84950a86192c28d8101099e05bc2a0822f0bfe069c174887102b6084c013846b043a1f3408e87d682b7075c38c80268203040420388e9031504062a081010996005c05e851b0a8223a409284150ee608bc2a4816f05fe192c32882810f5218d4207821d09a6088425d8aa9030e0ce414183a705221404353412591d218ca04cc50b01321dc2066c50b0a0a161a00bc4a7002d022e375864502320b742874017879a005a039c5410029012e025821880c70524216827d0edd005e00b82150069005e24d801680831b6431f40178a82005c0668017017a018c4108041024a133c13d81d70116123c0038647009201cc3014125899e09ec0eb851b0856177c282812500e610fc22b4041899e146c2a985df099e09ec0eb804109fe04940398603004d018e05e882100c5021634980850335022e2df8a7504861a5a031c01700c60af4249406391d212541ad8254802f005c05e85411042005200bc1e7017a005c267827b039e075c0458295008213fc092843f0cb1005e2a080bd002e056c0f383e71042018a0adc275052a0b2a00bc1e7017a005c10e8275052a199449d869110c2091427f869305f609940d6408b834e123c2df81b280c7069c0d884cb00c5005e2a081e707e20ad40d381b115be005a031c2b502d6005e04f846f00c2179c009897312f225ec00b815b03b6018c10385cd096e05da020c6650352133c0458275052a087428d81f102520914313804114d6196210cc149085a0f7c25f41e7899602f44108719006904062538218819b09f406640bd8dfa079c2a080bd04fe03341e881e7000602f4267851b0cbe29e423281a70202123a1e8c1e7017a000c3f3865e817b079c00180bd04fa150406640bd87a2149c47480bc8437149c2a2864b0baa1b1410d870e8cbf15043a443d183ce15041e8827d00050f4e474852287a3132c28d879f0e91079e3dc87330dfa079c001875511d1079e3dc81e701d60f4a0f3c0030f721cbc1df85270a86192c2ff8651081e126c0f383d10e7514c61bb835887a3132c29884d110e20ba413784ff064e16cc2b782150cbd079e3dc872f077e079c39f410787a2041a3dcc4a70f86000c2a0824f0dee00d4415807503360b4a36cc18d0a1d0e9636c83a48f6b21442e781cc8f4f15a40eb479d90e21e3a2cfc0710b3e014c0d941298252218a3c3c7c903651d2625380148d2307dc3da416b808e17a40b543a78a4209cc1d3431b8f5e1e9c181831a8317062c31946278c4e1a420c5c7490315074e5a181ef03a5187e1b2833a84c3187c445421b84360982370c8b501951b5626682328a47148c31945338a9e05b40fc45238dc20952277c4ef0a461e0435a81750da9106e359841b0fb90dd614d829d06ea2ae2297c5330a5e1e1a17ec29d01b109962df82ce81bf099417e80de8e9f0da419147218e9e1c8400947918ffe18f20c2ca5b030a0c9a06ec0dd02560c021d3c77511360e9a3bcc60512d11af609d86bc890f117c24346e18a46149c3bc46bd826619fa351c6e10d4604ec35e47198bd2197a351c6e10d45135626a805c8d2f1374276426584ca1a5c47346ad8aa221aa0c0c1810d5901c603881ce8dcb1b943fd82eb0fd11b9617587d48dc304d409987b882df15440b746d98836107c3ec46b58a2a2ab20c0c18108622012356c18110111a4e265826e8cd320a40e6466188fa12b21b5c36b0645191e265846904dd0d662b783588bc30f2c2f045fd8b7e0b422efc42b14ed1746004830a8b7f014c02b814e8b6f265c51c83b3145d145e1d98a3289f31b6c0a343fb87f617f212ec42504b913c618981648747145c1d1840b05d611c4278864689131544214836687af13e4292848907ae255420d86b48913)) (q (ReplayFast.packedGroup 6 0x18e25384cb002a1c64031814c84ab113c00984ec844b160418041e184fa17f206fc0970dfd012e159804b0a02037a0efc851010d076e09b85ef109906d60c4803c83170a2c12a4121824e1c32047c28d0152023c12b40e782820c8c100830081130c3c11282e080d316a40c586f4807b00f44fe833500d101ae04f809d011208b201ecb4300d627e401e80c480db0c840bf406b927200f401a8337065227fc17689fa80d300f401a405f8c26027a01fc8dd0c0100f601e8a0100f227f422282f0807b2804036893905e201e44fe82db00d201ac03c89fd06a201dc4fa81df03b627dc4f982fb0bf2165402f8053007a272c0b085f30eda06d413480e7007d01ae501830500f227f41a882db00be078403585f7095e15f409082ea81cf039c4d6430580ee27d217dc2db00f227f402f836e85e301d44da42db80f227f402a831105e227fc18c831713f20b6c4fd42f185f60c440408a03140201e44fe835300be01dc036807513ea24e44da82f1088a15ca17dc9fb140201dc4fa806d127201e44fe8075136a0bc42cc83ab069e017c222837085e300f456e89ca85d726b4430898e85d32a942ed8390834f093c0d342e7877a0ed2008c17100210006000856a84c328f428b8998805b215422c401388b22154229842508b218bc21682e70026129c04f80910ad2159425585a900ea074401684e3000a00240eb83a906920b344a9897505d225c2009c4a7013e024426885b90956074423285a909c6004c16687e90dea25ac0dc826085d30ff43ee42e789c6114c21685690aca1164253817f03ce058400f818285bb0f9403e418b83161de2160c5690582115a11bc237028a0172166c6e70da106a60d4804c821b247411589388143129c26580a104de0cac2e784ec8143041408f84ec810f0434084808701410af6405872484530cbc37b420f83d6051a096c3cd025a0ba42a4864b0c46083a096c12d04fe133415e842f0a3a1b24114412d825a05d4362412d88de1bc415e854109420b341748475081619440968548859b0e641dc878c857b128441541af809a06ba118c80303121df20b1c3bb086a10741c0853f076e19ac33885ff0876104c118408d80a601441564019811a17b42ca85cb02ea0062055c7ab02c500be05580ad000a00ba15bc12710350a864f88a1d032e281a14fc63d0cf90a56272814684e3133412a425f80a60144156881a84ab2d0c1ab41bd929627b40de8a1883e707cc2d34245881207fc2d34243861a0c2c02a8740846714e40e2422f86be0d7451842238db60c8a110c30b145d087e2f083ef02a21a8c4de421b930225f4189897e843300c4062837a81a30ee406887f6842b0d8c18686db056d081e390871b0626039607289a901ca1dec4ad41f78e421c8c18a871a83e3178c0eb41a7834e0b320bcc4cf08d205e4137418d831a216a0f3c7a30b2d06c629e854f0a3611dc0d841cf886a14ac471865b12a906c617b839d05e618ea0d3cb2d059500e629c8519007208ea0c5c0130c0a06f44bb41878c2a11b405441778ace0b4a0b5c2eb0e65038621b859c80c7015c02c84dc8097018c02580e0820304642a0846f020202f40ae821101160cf414d829d02d614ec2bc8375095905ae26687a105ca05840fc4101817a05cc39f810115d905760bf80bc82b71a0c210871082671d643cc41318cc6169431041198dfa149c089c09102e61514080c64b01af188c44540918122035a011c023160d024604884c5017f183c21c8736812302fc080815b098a1cfc2a7873f0a7a0244083c35b050902fe08080bd098a0e14343871d15da194c2c6852106b6044c35c809505d204641dc8133017d040608086870e661cdc26281068203056c2a0810102ba04c43d4415d8e66131424540918a3a0e1c182809082b702f4001412d87921142092c54f0bc9045e47585848227109c0ae406980d2045a087c271108d033e08680870d4902f605e8821002e02f40878541019e133410884b901160a7414d85910f420dd429d84ac819f049400b80bd021e04b426b80cf0de2126408940cf89b209f42a080cf02b61642096c125002e04b43788499050904b605e810f024a10a4026812c82b708340a2824f05a504b609480c104361bf2094c8e10645049605e810f029209f445f837d0a61043e3aa810e819b1494066411384aa149c277410f8a4a033406b40df885a0d0426a404188560e1c17886d901be0102080caed0c9617fc34388190e6502f605e8b4308c9035e00b8738819b151c36240bd8e7e1b1429080170a8e1ce204cc89f0e65022e13e87f8810b0de445f4073844a1e9201dc27d0d59009e13f8488802f126c25380bd00e614f42a78027002e146c2a084cb055200ec13f83f3034e07c437b826f04a60334089812d0b6608ca01dc4cb004e021401d809904dd00ee01d8085810a15043fb84e7024901ce0398026810b02f404287970a7a14b401340858cbe009e1e68101004e1504253808502b60fbc015c387084e1914045802b01ae0272042c0bd002e009c09484a70996146c2a086e30dee0212080c3cd0a92195424b84c3017a04a429e854f004e005c28d8541094e0aa40bb83ef098e05ac129810101160d1c51a84b3141a043c0d981f708d218e20b5c71d02d619ea0bbc129004e130c05e80170a3615043cb86e3010a0bdc1798187073a) (q (ReplayFast.packedGroup 6 0x129c10a853d0a6a092c0018063014214ec29a87630a7a07fc3e0803d0606017c5184025804a0bd437b40258996049428d8025084e0e1c31f882f075e0a94287402580c6098c01484d9099621ec04e8267053a129c106854f04ca126c28d82990112129401280af058a02b42f083ef0b6d02be1278776804b099c14c849b00c6132c131887b013a1294057854f04ca146c09280dd0bae18c43e3826b0d12066c01283f9028509ae253882a84cf0c04132c4cb09fe09862538260813b18b428185f48053132c131887b00520a5c144402980c6132c1368693094a00a41918501024a176c04e8264805309b445c84a50996018c131802904d60a7413382b284d7018c2658029094a0c9c133c50104cb1c4c12b42638536163a130c28b0dee09ba12ec17f0121096e1e783a281af05cc06b864b149d07260e4857e84ab0f6c1fd894e849b229c015412b8256206a11bc7970491062e2a583450ad2062a073c23701cd04ee428813a848f20a43d581b2848313840a342378a9600aa118c02b0b9101fe03f8146845f152c01e42258532206a0fec3e1005507de3c9886c80db018c2a7851d085601b20f9cac1000507a6029805508c1079642a81e4837704540f481bb13a507965a1827b0f860a2c0bb81d683c3059c0e1c53d0a6a093c034c0690595017e118843100bd06a60c48706834b0a5c19d807f10d905c603188f68197094c04f81510d46032a0abc06b046d050e3ac86b2826b2c5c0eb412983861b4c13281b28233159403885650f0e2c1a084c7370d1604d434240cb8b52257a052c3170e45026e41a81750bcd01ae09f80ca805b20dc41c856a8057127c2528109005a00ac0358247005e026c05282290956190c4cd4109805a01ac123802f168612ac0fa84a510560a2c42a872d08ca0c0c0d286731339026e5a1811908ca00b40358247005e1b7c25581f5131a20ac42a89ed07660792035c3c70e6d00ae01582290732026c0ab849f00d600ac114885f0732026c2608247028605c401681a9005608a442f839904fa10bc084406b805610bc035812908fa08b2094c06b0056141c23d85e480d700ac0bf822910be141c1f9402b80562d0c145801f03de12a422e822900d500ae11481290056091c0f982570f8a07820fac329114507ce1238aef005604a40f0c02d048e1cdc17783c7133e0294340813503c2270a094c22902521594135801d00d504a6094881b0586091c29a8225028e07ac28c85f503e62d0c01580dd057e09040eb84ab168620ac12b850b04de1cb40fb879907960a844c683b313d907ce2a7836b091a0222016c4ab102612ac01641e5930e267c05889c283c304a439b83c7048e0b242df82410192055c17788670541072e04f8b431606021a084cb4316062bc41c58108834b05fc4a88973014a1b7a0cec9ed13d20c4c4f74119823205fa06fc0df0d0103d623d80f482d71bdc415826a828710243704141968616240eb413b83ae007c22e41298252050439b41298c9a091c21e81290276091c0da86fc825304a42048193116a0782073c5190642133443c821101cd050625587c3006a0d140a587768277193439d4129881222d416541199686007c1d641118ed20c0207cc1f503e502ee35e80bb0cf103de271814681eb13340bf40ef840a04ec0ce85bd153103a632e834280d701ac13540e7889a0952063c16b1069019602c8064815f149429740a3865e03ba049c32f0f69020e13f86d480cb016c3fe405f88e61e0a025c27b007f0a2c138400f8a3621d2006c82d001e003427085aa801f1094191850104e6051c00685ab007e003c12d833111ce0fb201fc42506c20d94088400f801a096c19985aa801b1094007800d01ea19f414885010e9e039a006c425001e0a4c006803f009613dc280829e8097003c312809e807f003c3cb8ac10146017a007c00f01d20bfa007c00d084a154400785190a6a29940a3881b056e069412e82631521003e006800300c6109421e85510ec6012c09380930646020c28084f504e619f406a82df011a1b5c156805b03fa0534007824d01c603e401e822f0396120c2f888e700ca28b44a18a270dca00fa049c04b024e01d42c84083801a1094191850104e619f416f80af049a0982025c42506020cec28084d909b609cc33e814101aa1e42020c5a9023220d2007c0f703c90036006800f0286164c0a5858f00b9003e03180c7001e010421280c70b56003c049400d801a2084007842500b6015402c81290b560d8430f83650096020a094c059001e10940a4808306c21d3c2298501053e001419b8490801b003c212855104f60d9c09480c704ce09cc006805906c20da406c85ab0676002c0028411058e1b4c45981cc801b031c212800f0252099c139827b0686003406c863d00a20d641b942678a020e3c17e83008253109433e829102520e34133424194ce0b1440d41238546206a087c2770481024e1bb837904ba024c095812310360fb412d4093821e024a146cac1000621b414b806989c60cea031c4a700c6132c42884a515b61f0c01a8033051620ac22b882309da014c003801708560b5c0d6806880c7018c25386ca80c7129403140c588ce09ba031c06300f6129c01a4063894e018c0a5803480c7132c0318adb09d9018e24d806309b2136c0a080750936018c265814d024e0c0427f80c504dd) (ReplayFast.packedGroup 6 0xb408b4097805a03fa04ac02d067d024e0168616811700b45304087805a15aa03dc9b313420ff44d8407984fe00fa03ac02d01e101b6428828b10aa1194099896c80cb07d41148adb0435015e0ba8700808b131408740418d120a1412e82770d1207cc0488173149e192c311821d0082047444587ea808313143a6402d95b60104016855f09d9010628d85630abe010400f817f0bb205840e9404180820cdc022806d012a019402b85190a3a16a43fb851916861004129406d80ca00b428d85630a32157c44982cd00d32d0c0eb40458ac2158c28e81cb0abe00b42b18b4303ae019428d85190089010642a8065005a158428d85630a3214742af828b10a2077c0eb85a900820112032c05700ca01d4016851b0ac614642af814102ba094a032c0690a3a15842b1806480d301b419a80690a3214741f5806d00d201ec04380790a3a0e542218742810f010441f84430e6d01ee28e807b08860efc3a1407b865e237a036c0690e5a0f74036889d00f323c4441873680db01e41b2837e80d3158422b85c708a9015e02b80690a32147419b87f7119901a6270806901022312034c8c90e5a1f2c18988c280af13842b082d5066e015c46283250012124422b405785aa0cdc39688c90a36147418981ed1185013e18c872c8083147404f402d8f86158428d84f509f6158c28c851d0abe015c034809f00da013c16482c7008200b411f85a9012602a2036c07b05b20532034c0570a3214742e788a506520cd45a180690592034446640698a32094c3e887e10bd6233202bc5610ac6147402b80659686021a02bc51d013e146402b85610a32147403b8aff15b616c441f40578b5207bc048404f80b2015c27a84fb05920b1c027813f047e01062b0851b0ac6146428e855f013e0102022c2cd10650106020802c808715543b58131090a19b40cb84fd090d00ee2a589da8053027c4ed80c712d900961178a04804716cc30e400f804614f40078002804714d439e400b8bea008c0a4824d001e00340b882970f2609d428085030c5a153400585a9001e106c3ea83c104b1002e00680db0016068c374842b0f36142419d84cf109d008e126829704ea20840118793052e09d4410824d034d008e034808a802f04540dd81b7127d003e01d80af0076018c01d8017001e008c24d88210d120f4a011c0250075005e410803b002e11e401d8017004611ec0924023801e00ec00b80290bb6008c28d854f01560ba43db40298bea008e01d806304c6140c011829702b218b40d6800b03c21e4c14640238a3e0f342a1864b007600a4273853d0a76008c291403b80da00ec09f829d0cb2057201dc15d00762084036800f008a028c1808065008605142b7404380ca0a6c02e804300d6159404b84b8814717d4022c821008a0f3428f8101001e150c32486070e6e1c143de874c812f0a6c0328ac705ca15ba01dc06d0076051404b403b8076015404bc5911571024e45980bc80d709f406786ba8077082403685410075011603688bf00da20840ae806b0292003c0d281e9008a0c040328756808b01b40ae806b001e05240d28845008a10b42a784f5039202f2035c149085a0a743f6806a80db01b44168093001e1cd441081010f020f342a187370c96183434680c30e2d01b6416800f0e6a0f3441081010f02024403681010a8201042a1864b0bfe1e2c3a2409382ba024414b821103ee17d445981e10c3501a61648068807709f4274400f904204040078738804f0a5c13a81c30601008e2928513015a131c23186bf0d8208f4363400f8a36005c007847b0075003e007800d0a820fac011800f004e027c2a08821049e260a011c00f004e0034057802280e31a1c04b8732804f0034075402389ce09442f3400f884e003c012401580c602bc0118003149e1cdc3248607002a0f3429e84a70936024c013873b00e2027635580938e3a076c34340718e5a1ccc31b82e68047129439e4015802a133c24d84a7020a047c301813c802b129c25280c5004609fc00a8ac1099e028c428820a804703140118abf094a005c3b380630e6e126c25280170ec6129c0e787c08047129400b86b300c602bc25280170f62008c09b87368047018c25280170506008c15d87370bba29442bb87f08047129400b84a70e62008c06282a30a7a032c28d8071013a0e842998092813b15a401180cb018a027417b81b10711027624d84a5002e1d8c2e083030046031415582a3094e133c065809d061602bc031800b01b2024c0e3871b02a60762038c2f70a9e133c28d85d7023201c41cf816c8047031415184a7099e032c03184a502f21a4c28583ef045a095c2b480228197018c2528017015e032a062c4a5015e092c26780630936129c2c184a5002e00f40d487628093165c3b68007009204d2057c4a7009502b636784c70a820a14031873709ce107c347801b0e910286355801a80c3129405084a710a21e5c29e8ac1030a018c00d87f7015a01dc057847900c2005c37a40af89960982056c2a90a7a1e82050c06300360faa04ec2f30189006e253801b00bf017c044c0070065017e00f817c8037132c012801b094a018c00b826f0a16195c129821e80370094252805f0112006c24d84cb042a198400b80630e621d8c368873706060f0c0de4089894a018c1f7405f8fde00a6012836d09260094265853b09fe)))) (q (q (ReplayFast.packedGroup 6 0x4641080108027003c266800304fe02b439a86ab09561cb4005871f00260e0c1cb873680271294392400f801620b400184a50956003c15480151042006c00e82bd02fe06bc07987250cc6188431583ff08fe1c2c36181a10ea206fc4e681c1040608d401b81e309f2120c009401d801e20842528725001e005441084a501e6215c268801b057a198c31083ff0e161d44361401b905a1c9a00ac6110005003e001800b009a0042001c02500061cb400e8027002a20b40058095095a092c00d800f04460f9c3fb859a804b0114001872d003a20b400584a5048a1cdc382875d03120092022c01d004e0054416802d8e3a1cec37e81990d89000e00a882d0016129c2558091012a0114001809308be1ad2013c01d004e004200ec821003a153c17180c5002a2b04140401d802a018420a802d09560074001402d8a7a0c8c00a853d0ad200b44168061095a152c320818502fe088c005854f09c608940a8881b0556030c56f801701761e12016c53d105a088c00a806100160b8c270872d02fe12b4015815104522b7c01a80331056017402880050f32048c06c807e802b003c02084ab057200b402084cd002209dc2558015027601d2016c041105a12ac111800b1042054439680150e6e0f64084802d06061c9c3ae868f0a2a131420f84f1089500b64dc854b1381008e0058736803b024c43740118082004412f801d15fe299a00ec2490023010429a801d095600442a78a6510360a74106832309be179406e824d0056152c252832d02fe296c5a1882b00da03b400b867a803b010402c805b0055004602084ab008214d411880410a6a16cc008801d0b4e008c10686a08047016c41680410a9600742d380110a6a00b42528387084e0a3c0518023011a0862011c27d049a0b4a00ec011008200b429a84a5105a153c02d8387084e0a3c05180c5045203f2008c82d008200b427c872d00960124252800b00a20adc3a9812b0dba139c17c812f052210a4107817f008e004400e8207004500b629a854f005a03a202dc00b07d10166255804080970104255828b0092214402080f703990126020853503f2001c255803280471aa4357869504aa1ac2009c9cf126a06e44ea400b80460102000c04b00020cd455c4001894209ec10884cd0002002c3a586090bd20502005c001099a0844250827b0282080413d8055029617a40a2806f00d6002c0f38135025100062508169000217a4410824e800305a432c84cd0422128413d800100b601644d58891010e004c0a7827b010e025c07d8667026a1be40d940018cb209ec10884cd009201940348157012e00040fd8666809309ec024859700160c7a001c0030ebd01960018064812b000c3b1409380060b32048c0030b89022e00185a8808b000c3f1404180061cf2014c7290007000c014801511d100a62a080290006010414280a109cd010605f802980c6000e0018738801b18fc39a4003801a00a406680450082000c2668095025a022c3d687b30f5e134c2024045800600a406680450e3a022e03483f2808b00a4066804100061c7408d870f0e6a293c325860d0e7e1a1c1ad80e0808300a406686ab001b1494089400380820ad401480cd079a0034001873f0e6e14f404e400d80520334020873f098a0034355810680830104576864b0c4600a41e68045098a222c0b98091025a022c3ca84050e29022e11c8736808b2bb4325862300520334262888b02e6024413f84cd015e04b439a83f50e75010601480cd0aa609dc37682b500062bb43248a510c9618d42b6802908de033406a808b111e01142498041025a0602045c029019a0ad4001821d15da1924528864b0c6a1834311828310ca04e4060819f1116011425e81730ae2024409680d30e6a1f94201402981ae00a4262808a80530334048827f0051022e081828480d7049c3b481f0804b0c4429a83030786088c012406980d6156413e821100d101ae0f7855b0aa2154c13e80c9059e2d0c0354085810a01c203ec3e5005501c6216827d01710196071806480271334045844d00262ae2032c5c100531334056402380e20f941f0807d094a01c412083e50e5a0f84011817f0a9620ac42a80651046026c014407f81ca029438d407d894a0be2038c14709c2032a02ec19d00ba279c18a89ea80bb0c5c18c89e48047008c02e800d0a6a153c064801f020a116c21580ab10d1017601183e50515008e038821300e214d402e802b14ce08dc011405d80e2003429a83e507c201f418085b30aca15a407c85350a9e01741538851018e075203ec0930a6a0164180807f00fa115c160827f0b71024e29a8111052a115a03ec54f099a021a038c00d0a6a153c03e81cd019e01c416e86fb0602051c2d183e101260d9406384570bea09dc13485b90b42042a049c07d019e14d40e680710df60f842d18301001a153c06882a7018d01c61be80cb07c2014c03e80cf039a003429a854f00e2024c0634071801a0f94019800900fa033c3968855105601443f9800501b60f841c880530a6a153c2b380bd10da0fdc124807100c9034602e8699116101f603e842d03a101f603e83e510a1033e2b287a68197004c0a340a181421d22039c2790e6900b60168072818f00b41234001805a0002062c02d152102ae01680aa818700b40c340bd805a19a2057c02d02dd02b601686ac8147) (ReplayFast.packedGroup 5 0x2784012804f13ba2a9c4ed4011886e0042018c059008a2b6c0148037006201b201bc03b009a00dc010404d803e02240c1403790a2033c1a24031809e009403b8aab00621744513402d805a013401b402d80c61d94016806f00a6016401b805b0cee0642037c02d032601ae02d8036805b00f40c48063006e016c384402180422b6c0148229009e00b2010c0450076016401b805b00da01ac270808103d600a451780271452008404481830b6901b602c84eb005201dc555803114520024013822080d728ec02c806310a22b6c27684cd01ea1c0c2d64047843a011a016ca2b08821cda009c01302d50006000802c8083062c02040698bf60102033c64f0081019600082bc80c7299c020406180020ac202ec3e50081016e29c8040809b14dc020404b87c60102024c0010e39011e00082ae807f00040a840398a96010201bc1c5008100ae1f08040802300442294029805626ec0148a37016a02dc4ca857b130100a619b802b105600cc01a8981000a0144054802880570104465803710aa00e41f2802a80730004020885502f61a740aa8127094600e201bcb03014e21544c0899501660cdc51b402b808228dc119802b13022bbc4ca80b5160626ea015c0b7016626ec0538994801b1bdc415800c803b0004124401b8dee171c01a803312fa260402a8009004e0c244bf4001808212ac020802b0a96010400d801d013e00ac1f480010dee25f445185c712fe009c4c0401d8082006c015807107d1006e020802b07c61bdc020802b07c6006c2ae80370082006c0158add07c620ac0cd401b808200ac452854b003607f416981210595006e020842f04fa00ac1f180b8802701042558041094a20ac0fa80410dee095c217818d007e00ac21581510026074401a805100aa12740478067003a05fc3cc801b076201ec058898c808b127c020403f8ad200fa00ec7210e46007438d403b894a010201bc02b0a9607f44098b4303ca21544158035114a0a2c019817705a201441698007000a179413a816703561d6400b867f0f321bba000c085006e01140238001010a00dc031808b0056026c0bf883501160be404c803a808f021401b80450ab62b6c42a8456808b01f4045403783fa0102014c995016226ea013c3130e59009618b872c80470f54396401d862a1cb200dc3cb0e59005621487348027109c39a4011884a1cd2007c5510e69000607380008007000c474800e8007010425580790005003e00587370022000c00786ab0e65003e02084a50e721b14007817501dd004602084ab0e5a008c00584a50726139c12d8738801f003c0148003001600040268010801f000c00780130fce)) (q (ReplayFast.packedGroup 4 0x9c50c4003801a001401d874500061d84269816280130034002803b07821d12002c0030e7e00340228049001200143638747001e22da002c00900b200140228049113e008c00886cf08be14a42698013099211c2009c0490c4218a452884230aea22841cd8283050e19d403986c08023203c007c5bb00ad0026022873b001a01640048733113e0592004c4d30a520124004828700850026006841500ea1c440ad8419001e0022006c059000e004a000c0410001001e01c8000800b0074000c003008a0164000805b006a00cc0298051000e00140c780a90b86011c11d4001805e0002004c01500cd0006022800d002200ec00180010b8e00a45a1885d14fe001c004819100b22bfc029805100aa0184041830900321b7c4ee802713b5004601d8b43003e05fc0f7827f044d00360088001002e012c01f804510a220ac3e18035051600cc2e3800d00a6014400286b703261d6401e8619136e065c3774019807a06240008217004208ac08680690032264a00bc05900220fa40004011808a000401580110036037c0ee805d036a21440ca815f096a005c0e685e6803700040158011013e017400d40219442009c5114011800201742e388551045000656d804500b2008401480590062017c012806b005a00ec36f806500221dfc00086cc804b) (q (ReplayFast.packedGroup 1 0x1143ae4001800e01640248009040a000c39b800500761b3426680008013000c39b800b09020024002803b0ec2134c3e18a1f09c21bdc1218a1b142e) (ReplayFast.packedGroup 0 0x80050076))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18409 : (runProg 6 (evenMask 217) (s18409,get4 s18409 0) p18409).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h64 h68 h76 h84 h90 h102 h107 h111 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4269 u26 26) u38 38) u90 90) u102 102)
  have u67 := (R (R (R (R Z4270 u26 26) u38 38) u90 90) u102 102)
  have u5 := (R (R (R (R Z4271 u26 26) u38 38) u90 90) u102 102)
  have u69 := (R (R (R (R Z4272 u26 26) u38 38) u90 90) u102 102)
  have u12 := (R (R (R (R (R Z4788 u26 26) u38 38) u76 76) u90 90) u102 102)
  have u20 := (R (R (R (R (R Z5077 u26 26) u38 38) u84 84) u90 90) u102 102)
  have u43 := (R (R (R (R (R Z5364 u26 26) u38 38) u90 90) u102 102) u107 107)
  have u53 := (R (R (R (R (R Z5369 u26 26) u38 38) u90 90) u102 102) u117 117)
  have u61 := (R u62 (R u57 (R u53 Z3129 53) 57) 62)
  have good : Claims4 f s18409 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z5822,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z1175 71),(R (R Z7594 u28 28) u111 111),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2316 u61 61),Z3710⟩,⟨⟨Z387,Z6332,Z387,Z387⟩,(R Z1547 u90 90),Z2613,(R (R Z4937 u26 26) u90 90)⟩,⟨⟨Z693,Z6886,Z693,Z693⟩,Z1765,(R u121 Z2956 121),(R (R Z5319 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),(R Z7132 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u57 (R u43 Z2086 43) 57),(R (R Z3261 u111 111) u128 128),Z5489⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z6056,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u121 Z1277 121),(R Z7733 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u62 Z2367 62),Z3775⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z6428,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,Z1591,(R u120 (R u116 Z2698 116) 120),Z4983⟩,⟨⟨(R u7 Z723 7),Z6924,(R u7 Z723 7),(R u7 Z723 7)⟩,(R u116 Z1850 116),(R u57 Z3019 57),(R (R Z5344 u26 26) u90 90)⟩,⟨⟨(R u53 Z1032 53),Z7293,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2171,Z3386,Z5571⟩⟩,⟨⟨⟨Z285,(R Z6160 u111 111),Z285,Z285⟩,⟨Z1391,Z7818,Z1391,Z1391⟩,Z2459,Z3833⟩,⟨⟨Z599,Z6532,Z599,Z599⟩,Z1635,(R (R u53 Z2745 53) u61 61),(R (R Z5194 u26 26) u90 90)⟩,⟨⟨Z788,Z6988,Z788,Z788⟩,Z1908,Z3071,(R (R Z5374 u26 26) u90 90)⟩,⟨⟨(R Z1101 u30 30),Z7470,(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u43 (R u12 Z2246 12) 43),Z3515,(R (R Z5661 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R Z6256 u28 28),(R u7 Z336 7),(R u7 Z336 7)⟩,(R (R Z1472 u30 30) u61 61),(R u57 (R u53 Z2512 53) 57),Z3876⟩,⟨⟨(R Z651 u69 69),Z6632,(R Z651 u69 69),(R Z651 u69 69)⟩,(R u65 Z1700 65),(R u120 (R u116 Z2910 116) 120),Z5230⟩,⟨⟨(R u65 Z843 65),Z7074,(R u65 Z843 65),(R u65 Z843 65)⟩,(R u71 Z2007 71),(R u126 Z3205 126),(R (R Z5407 u26 26) u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z7527 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2280,Z3616,(R (R Z5733 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5846,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1210,(R Z7633 u28 28),Z1210,Z1210⟩,Z2330,Z3722⟩,⟨⟨(R u65 Z422 65),Z6348,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1560,(R Z2637 u52 52),(R (R Z4944 u26 26) u90 90)⟩,⟨⟨Z702,Z6890,Z702,Z702⟩,(R Z1814 u67 67),(R u121 Z2960 121),(R (R Z5326 u26 26) u90 90)⟩,⟨⟨(R u20 Z926 20),(R Z7192 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,(R u121 Z2117 121),Z3326,Z5502⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6080,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1352,(R Z7744 u28 28),Z1352,Z1352⟩,(R u126 Z2384 126),Z3782⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z6460,(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,Z1597,(R u116 Z2706 116),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨(R u71 Z742 71),(R Z6936 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u116 (R u68 Z1854 68) 116),(R u57 Z3029 57),(R (R Z5350 u26 26) u90 90)⟩,⟨⟨Z1054,Z7302,Z1054,Z1054⟩,Z2187,Z3441,(R (R Z5598 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),(R Z6194 u28 28),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7845,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R Z2477 u64 64),Z3858⟩,⟨⟨(R Z623 u5 5),(R Z6550 u28 28),(R Z623 u5 5),(R Z623 u5 5)⟩,Z1649,(R u62 Z2790 62),(R (R Z5200 u26 26) u90 90)⟩,⟨⟨Z800,Z7005,Z800,Z800⟩,(R (R Z1923 u69 69) u117 117),(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R Z5380 u26 26) u90 90)⟩,⟨⟨Z1119,Z7489,Z1119,Z1119⟩,(R u43 Z2250 43),Z3525,Z5692⟩⟩,⟨⟨⟨(R u7 Z343 7),Z6276,(R u7 Z343 7),(R u7 Z343 7)⟩,Z1487,(R u121 Z2542 121),Z3881⟩,⟨⟨Z656,Z6656,Z656,Z656⟩,Z1712,(R u120 Z2920 120),Z5242⟩,⟨⟨(R u65 Z851 65),Z7083,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u71 Z2019 71),(R u126 Z3209 126),Z5423⟩,⟨⟨(R u7 Z1146 7),Z7542,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R Z2290 u76 76) u107 107),Z3633,(R (R Z5741 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5930,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u120 Z1223 120),(R Z7693 u28 28),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2346,Z3739⟩,⟨⟨(R u65 Z430 65),Z6380,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1574,(R u116 Z2647 116),(R (R Z4950 u26 26) u90 90)⟩,⟨⟨(R u7 Z707 7),Z6894,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1818,(R u121 Z2964 121),(R (R Z5330 u26 26) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7249 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,(R Z2131 u107 107),Z3341,(R (R Z5534 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z6112,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R Z1364 u28 28),(R (R Z7751 u28 28) u111 111),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u43 Z2402 43),Z3789⟩,⟨⟨(R u12 Z547 12),Z6480,(R u12 Z547 12),(R u12 Z547 12)⟩,Z1604,(R u53 Z2723 53),(R (R Z5007 u38 38) u102 102)⟩,⟨⟨Z758,Z6942,Z758,Z758⟩,(R u116 Z1861 116),(R u57 Z3033 57),(R (R Z5361 u26 26) u90 90)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7405,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u43 Z2198 43),Z3449,(R (R Z5606 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6212,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R Z1445 u76 76) u84 84),Z2498,Z3862⟩,⟨⟨Z631,(R (R Z6558 u28 28) u111 111),Z631,Z631⟩,(R Z1657 u128 128),Z2825,(R (R Z5206 u26 26) u90 90)⟩,⟨⟨(R Z807 u76 76),Z7049,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u7 Z1986 7),(R u126 (R u121 Z3156 121) 126),(R (R Z5395 u26 26) u90 90)⟩,⟨⟨Z1125,Z7508,Z1125,Z1125⟩,Z2254,Z3572,(R (R Z5711 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z363 71),Z6300,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1498,(R Z2581 u52 52),Z3885⟩,⟨⟨(R Z675 u30 30),Z6674,(R Z675 u30 30),(R Z675 u30 30)⟩,Z1740,(R u57 Z2945 57),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨Z859,Z7089,Z859,Z859⟩,(R (R Z2054 u38 38) u56 56),Z3231,Z5438⟩,⟨⟨(R u71 Z1161 71),(R Z7561 u111 111),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R Z2294 u76 76),Z3656,(R (R Z5752 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z6040,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z7714,Z1235,Z1235⟩,(R u62 Z2354 62),Z3759⟩,⟨⟨Z473,Z6404,Z473,Z473⟩,Z1586,Z2665,Z4966⟩,⟨⟨(R u7 Z716 7),(R Z6898 u111 111),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1829,(R u126 (R u121 Z2992 121) 126),(R (R Z5335 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R Z7256 u28 28),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,Z2159,Z3380,(R (R Z5541 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z6132 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1375,(R (R Z7763 u28 28) u111 111),Z1375,Z1375⟩,Z2415,Z3806⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z6508,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u53 Z2735 53),Z5035⟩,⟨⟨(R u12 Z775 12),(R Z6961 u28 28),(R u12 Z775 12),(R u12 Z775 12)⟩,Z1871,(R u121 Z3048 121),(R (R (R (R Z5367 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1079,(R Z7446 u28 28),Z1079,Z1079⟩,Z2242,Z3505,Z5636⟩⟩,⟨⟨⟨(R u71 Z331 71),Z6240,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1461,(R (R Z2505 u111 111) u128 128),Z3868⟩,⟨⟨(R Z646 u69 69),Z6584,(R Z646 u69 69),(R Z646 u69 69)⟩,(R u1 Z1672 1),(R u120 Z2859 120),Z5223⟩,⟨⟨Z811,Z7061,Z811,Z811⟩,(R u7 Z1993 7),(R u126 Z3197 126),(R (R Z5401 u26 26) u90 90)⟩,⟨⟨Z1129,(R Z7522 u28 28),Z1129,Z1129⟩,(R u12 Z2260 12),Z3611,(R (R Z5725 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u68 Z367 68) 71),Z6316,(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,(R u126 Z1536 126),(R u116 Z2590 116),Z4924⟩,⟨⟨Z681,(R Z6690 u111 111),Z681,Z681⟩,(R Z1759 u102 102),(R u121 Z2952 121),Z5287⟩,⟨⟨Z897,Z7114,Z897,Z897⟩,(R u120 Z2073 120),Z3255,Z5468⟩,⟨⟨(R u71 Z1169 71),(R Z7589 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2304,Z3690,Z5773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z5830,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1182,(R Z7596 u28 28),Z1182,Z1182⟩,(R Z2318 u61 61),Z3712⟩,⟨⟨(R u1 Z398 1),Z6334,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1553,Z2632,(R (R Z4938 u26 26) u90 90)⟩,⟨⟨Z699,Z6887,Z699,Z699⟩,(R u43 Z1773 43),(R u121 Z2957 121),(R (R Z5320 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z7133 u28 28),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u57 Z2089 57),Z3318,Z5492⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6060,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1279 121),(R Z7734 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2370 u38 38),Z3776⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z6440 u111 111),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,Z1592,(R u116 Z2700 116),Z4989⟩,⟨⟨(R u71 Z733 71),Z6925,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u68 Z1851 68),(R u57 Z3020 57),(R (R Z5345 u26 26) u90 90)⟩,⟨⟨(R u53 Z1038 53),(R Z7297 u28 28),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2183,Z3388,Z5576⟩⟩,⟨⟨⟨Z287,Z6168,Z287,Z287⟩,⟨Z1392,(R Z7820 u111 111),Z1392,Z1392⟩,Z2461,Z3835⟩,⟨⟨Z609,(R Z6538 u28 28),Z609,Z609⟩,Z1637,Z2772,(R (R Z5195 u26 26) u90 90)⟩,⟨⟨Z794,(R Z6994 u28 28),Z794,Z794⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R Z3092 u52 52) u64 64),(R (R Z5375 u26 26) u90 90)⟩,⟨⟨Z1103,(R Z7483 u111 111),Z1103,Z1103⟩,(R u43 Z2247 43),Z3519,Z5670⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6260,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1476,(R u57 (R u53 Z2518 53) 57),Z3877⟩,⟨⟨Z652,Z6636,Z652,Z652⟩,(R u65 Z1701 65),(R u120 (R u116 Z2911 116) 120),Z5234⟩,⟨⟨(R u65 Z845 65),Z7075,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u71 Z2010 71),(R u126 Z3206 126),(R (R Z5410 u26 26) u90 90)⟩,⟨⟨(R u7 Z1141 7),(R (R Z7528 u28 28) u111 111),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2282,Z3619,(R (R Z5736 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5852,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 Z1212 120),Z7639,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2342 u111 111),Z3733⟩,⟨⟨(R u65 Z424 65),Z6356,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1562,(R u116 Z2642 116),(R (R Z4945 u26 26) u90 90)⟩,⟨⟨Z703,(R Z6891 u28 28),Z703,Z703⟩,(R (R Z1815 u67 67) u107 107),(R u121 Z2961 121),(R (R Z5327 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),(R Z7205 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,(R u121 Z2119 121),Z3333,Z5513⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6092 u111 111),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1358,(R (R Z7745 u28 28) u111 111),Z1358,Z1358⟩,(R u126 Z2386 126),Z3783⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z6468,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,Z1598,(R u120 (R u116 Z2709 116) 120),(R (R Z5004 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),Z6938,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u68 Z1857 68),(R u57 (R u43 Z3030 43) 57),(R (R Z5351 u26 26) u90 90)⟩,⟨⟨(R Z1070 u69 69),Z7303,(R Z1070 u69 69),(R Z1070 u69 69)⟩,Z2188,Z3443,(R (R Z5600 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),(R Z6196 u28 28),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R (R Z1442 u84 84) u90 90),(R Z2480 u64 64),Z3859⟩,⟨⟨(R Z625 u5 5),(R Z6552 u28 28),(R Z625 u5 5),(R Z625 u5 5)⟩,(R Z1654 u128 128),(R u126 (R u120 Z2809 120) 126),(R (R Z5201 u26 26) u90 90)⟩,⟨⟨Z804,Z7018,Z804,Z804⟩,Z1977,(R u116 Z3117 116),(R (R Z5390 u26 26) u90 90)⟩,⟨⟨Z1121,(R Z7491 u28 28),Z1121,Z1121⟩,(R u43 (R u12 Z2251 12) 43),Z3534,Z5707⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6280,(R u7 Z344 7),(R u7 Z344 7)⟩,Z1495,(R u121 Z2547 121),Z3882⟩,⟨⟨Z657,Z6660,Z657,Z657⟩,Z1726,(R u120 (R u116 Z2923 116) 120),(R (R Z5247 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),Z7084,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u71 Z2022 71),(R (R u126 Z3210 126) u128 128),Z5426⟩,⟨⟨(R u7 Z1148 7),Z7547,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2291 u76 76) u107 107),Z3642,(R (R Z5742 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5942 u111 111),Z35,Z35⟩,⟨(R u120 Z1224 120),(R (R Z7694 u28 28) u111 111),(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R Z2347 u111 111),Z3742⟩,⟨⟨(R u65 Z431 65),Z6386,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1579,Z2651,(R (R Z4951 u26 26) u90 90)⟩,⟨⟨(R u7 Z710 7),Z6895,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1819,(R u62 (R u57 Z2966 57) 62),(R (R Z5332 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7250 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2136,Z3372,(R (R Z5535 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z6114,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1365 u28 28),(R Z7753 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2404,Z3801⟩,⟨⟨(R u12 Z550 12),(R Z6484 u111 111),(R u12 Z550 12),(R u12 Z550 12)⟩,Z1605,(R u53 Z2729 53),(R (R Z5010 u38 38) u102 102)⟩,⟨⟨(R u12 Z770 12),(R Z6949 u28 28),(R u12 Z770 12),(R u12 Z770 12)⟩,(R u68 Z1862 68),(R u57 (R u43 Z3034 43) 57),(R (R (R (R Z5363 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),(R Z7408 u111 111),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u43 Z2207 43),Z3456,(R (R Z5607 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6224 u111 111),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z2501 u111 111) u128 128),Z3863⟩,⟨⟨Z635,(R Z6568 u28 28),Z635,Z635⟩,(R Z1658 u128 128),(R u53 Z2836 53),(R (R Z5207 u26 26) u90 90)⟩,⟨⟨Z808,Z7054,Z808,Z808⟩,(R u7 Z1987 7),(R u126 (R u121 Z3157 121) 126),(R (R Z5396 u26 26) u90 90)⟩,⟨⟨Z1126,(R Z7512 u28 28),Z1126,Z1126⟩,Z2256,Z3579,(R (R Z5712 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z364 71),Z6304,(R u71 Z364 71),(R u71 Z364 71)⟩,Z1499,(R Z2582 u52 52),Z3886⟩,⟨⟨(R Z676 u30 30),(R Z6678 u111 111),(R Z676 u30 30),(R Z676 u30 30)⟩,Z1746,(R (R u57 Z2948 57) u61 61),(R (R Z5263 u38 38) u102 102)⟩,⟨⟨Z864,Z7091,Z864,Z864⟩,(R Z2055 u56 56),(R (R Z3232 u61 61) u64 64),(R (R Z5456 u38 38) u102 102)⟩,⟨⟨(R u71 Z1163 71),(R Z7568 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2295,Z3663,Z5767⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z6044,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u57 Z1248 57),Z7723,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2358 62),Z3760⟩,⟨⟨Z484,Z6408,Z484,Z484⟩,Z1588,(R u120 (R u116 Z2693 116) 120),(R (R Z4968 u38 38) u102 102)⟩,⟨⟨(R u7 Z719 7),Z6900,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1842 u4 4) u52 52),(R u126 (R u121 Z2996 121) 126),(R (R Z5338 u26 26) u90 90)⟩,⟨⟨(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),Z7268,(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z995 u4 4) 20) u28 28) u52 52)⟩,Z2162,Z3382,Z5559⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6136,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1388,(R Z7765 u28 28),Z1388,Z1388⟩,Z2425,Z3823⟩,⟨⟨(R (R u12 (R Z570 u4 4) 12) u28 28),Z6512,(R (R u12 (R Z570 u4 4) 12) u28 28),(R (R u12 (R Z570 u4 4) 12) u28 28)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R u53 Z2740 53) u61 61),Z5037⟩,⟨⟨(R u12 Z777 12),(R Z6972 u28 28),(R u12 Z777 12),(R u12 Z777 12)⟩,(R u53 Z1885 53),(R u121 Z3055 121),(R (R (R (R Z5368 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1082,(R Z7448 u28 28),Z1082,Z1082⟩,(R u43 Z2243 43),Z3509,(R (R Z5655 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6244,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1469 u30 30) u61 61),(R Z2506 u128 128),Z3873⟩,⟨⟨(R Z647 u69 69),(R Z6592 u111 111),(R Z647 u69 69),(R Z647 u69 69)⟩,(R u65 Z1689 65),(R u120 Z2860 120),(R (R Z5224 u38 38) u102 102)⟩,⟨⟨(R u1 Z817 1),Z7063,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1995 7),(R u126 Z3198 126),(R (R Z5402 u26 26) u90 90)⟩,⟨⟨(R u7 Z1132 7),(R Z7523 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u12 Z2261 12),Z3613,(R (R Z5727 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z368 71),Z6324,(R u71 Z368 71),(R u71 Z368 71)⟩,(R u126 Z1541 126),(R u116 Z2599 116),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨Z682,(R Z6708 u111 111),Z682,Z682⟩,(R Z1760 u102 102),(R u121 Z2953 121),Z5301⟩,⟨⟨Z909,Z7124,Z909,Z909⟩,(R u120 Z2075 120),(R (R Z3258 u111 111) u128 128),Z5483⟩,⟨⟨(R u71 Z1171 71),(R Z7590 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2308,Z3696,Z5777⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u20 Z1193 20),Z7614,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R Z2319 u61 61),Z3713⟩,⟨⟨(R u65 Z415 65),(R Z6338 u111 111),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1554,(R Z2634 u52 52),(R (R Z4939 u26 26) u90 90)⟩,⟨⟨Z700,Z6888,Z700,Z700⟩,(R Z1788 u3 3),(R u121 Z2958 121),(R (R Z5321 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z7141,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u57 (R u43 Z2095 43) 57),Z3319,Z5494⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6062 u28 28),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1282 u90 90),(R Z7737 u28 28),(R Z1282 u90 90),(R Z1282 u90 90)⟩,(R u126 Z2377 126),Z3778⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z6448,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,Z1594,(R u120 (R u116 Z2703 116) 120),Z4990⟩,⟨⟨(R u71 Z736 71),Z6927,(R u71 Z736 71),(R u71 Z736 71)⟩,(R u116 Z1852 116),(R u57 (R u43 Z3021 43) 57),(R (R Z5346 u26 26) u90 90)⟩,⟨⟨(R Z1044 u5 5),Z7299,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2185,Z3390,Z5580⟩⟩,⟨⟨⟨Z290,Z6172,Z290,Z290⟩,⟨Z1393,(R Z7834 u111 111),Z1393,Z1393⟩,Z2463,Z3840⟩,⟨⟨(R Z620 u5 5),(R Z6542 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,Z1638,(R u62 (R u53 Z2777 53) 62),(R (R (R (R Z5197 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z798,(R Z6996 u28 28),Z798,Z798⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z5376 u26 26) u90 90)⟩,⟨⟨Z1105,Z7485,Z1105,Z1105⟩,(R u43 Z2248 43),Z3522,Z5671⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6268,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1484,(R u121 Z2535 121),Z3878⟩,⟨⟨Z653,(R Z6644 u111 111),Z653,Z653⟩,(R u65 Z1703 65),(R u120 Z2914 120),Z5240⟩,⟨⟨(R u65 Z847 65),Z7077,(R u65 Z847 65),(R u65 Z847 65)⟩,(R u71 Z2013 71),(R u126 Z3207 126),(R (R Z5411 u26 26) u90 90)⟩,⟨⟨(R u7 Z1143 7),Z7539,(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2285,Z3620,(R (R Z5737 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1217 120),(R Z7648 u28 28),(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2344 u111 111),Z3735⟩,⟨⟨(R u65 Z427 65),Z6360,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1566,(R u116 Z2645 116),(R (R Z4946 u26 26) u90 90)⟩,⟨⟨Z704,Z6892,Z704,Z704⟩,(R (R Z1816 u67 67) u107 107),(R u121 Z2962 121),(R (R Z5328 u26 26) u90 90)⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z7211,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u121 Z2126 121),Z3337,Z5520⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z6100,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1359,(R Z7749 u28 28),Z1359,Z1359⟩,(R u126 Z2390 126),Z3784⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),Z6472,(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,Z1600,(R u116 (R Z2716 u84 84) 116),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),Z6939,(R u71 Z748 71),(R u71 Z748 71)⟩,(R u68 Z1859 68),(R u57 Z3031 57),(R (R (R (R Z5352 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),(R Z7322 u28 28),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u43 Z2194 43),Z3446,(R (R Z5601 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),Z6200,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,(R (R Z1443 u76 76) u90 90),Z2493,Z3860⟩,⟨⟨Z628,(R Z6554 u28 28),Z628,Z628⟩,(R Z1655 u128 128),(R u126 (R u120 Z2813 120) 126),(R (R Z5202 u26 26) u90 90)⟩,⟨⟨(R Z805 u76 76),Z7033,(R Z805 u76 76),(R Z805 u76 76)⟩,(R u7 Z1981 7),(R Z3120 u128 128),(R (R Z5391 u26 26) u90 90)⟩,⟨⟨Z1123,(R Z7502 u28 28),Z1123,Z1123⟩,(R u43 (R u12 Z2252 12) 43),Z3547,(R (R Z5709 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u68 Z361 68) 71),(R Z6284 u111 111),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,Z1496,(R Z2556 u117 117),Z3883⟩,⟨⟨Z663,(R Z6664 u111 111),Z663,Z663⟩,(R Z1734 u38 38),(R (R u120 Z2928 120) u128 128),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z7085 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2030,Z3211,Z5430⟩,⟨⟨(R u7 Z1149 7),Z7548,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2292 u76 76) u107 107),Z3644,(R (R Z5745 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6030,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u120 Z1228 120),Z7701,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2348,Z3754⟩,⟨⟨Z440,(R Z6392 u111 111),Z440,Z440⟩,Z1580,Z2656,(R (R Z4955 u38 38) u102 102)⟩,⟨⟨(R u7 Z713 7),Z6896,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1820,(R u62 (R u57 Z2970 57) 62),(R (R Z5333 u26 26) u90 90)⟩,⟨⟨(R Z969 u67 67),(R Z7252 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2151,Z3373,(R (R Z5537 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z6124,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1372,(R Z7755 u28 28),Z1372,Z1372⟩,(R u43 Z2407 43),Z3803⟩,⟨⟨(R u12 Z553 12),Z6492,(R u12 Z553 12),(R u12 Z553 12)⟩,Z1606,(R u53 Z2731 53),(R (R Z5011 u38 38) u102 102)⟩,⟨⟨(R u12 Z771 12),Z6952,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u116 (R u68 Z1863 68) 116),(R u121 Z3045 121),(R (R (R (R Z5365 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1076,(R Z7413 u28 28),Z1076,Z1076⟩,(R u43 Z2210 43),Z3469,Z5625⟩⟩,⟨⟨⟨(R u71 Z322 71),Z6232,(R u71 Z322 71),(R u71 Z322 71)⟩,Z1447,(R (R Z2503 u111 111) u128 128),Z3864⟩,⟨⟨Z641,Z6576,Z641,Z641⟩,(R u1 Z1663 1),(R Z2850 u56 56),Z5217⟩,⟨⟨(R Z809 u76 76),(R Z7058 u28 28),(R Z809 u76 76),(R Z809 u76 76)⟩,(R u7 Z1990 7),(R u62 Z3191 62),(R (R Z5397 u26 26) u90 90)⟩,⟨⟨Z1127,Z7515,Z1127,Z1127⟩,(R u12 Z2257 12),Z3591,(R (R Z5715 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u68 Z365 68) 71),Z6308,(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,(R u126 Z1530 126),(R Z2586 u52 52),(R (R Z4921 u26 26) u90 90)⟩,⟨⟨Z679,(R Z6680 u111 111),Z679,Z679⟩,Z1752,(R u121 Z2949 121),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R u20 Z877 20),(R Z7092 u111 111),(R u20 Z877 20),(R u20 Z877 20)⟩,(R u120 Z2062 120),(R (R Z3233 u61 61) u64 64),(R (R Z5459 u38 38) u102 102)⟩,⟨⟨(R u71 Z1165 71),(R Z7578 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2297,Z3670,Z5769⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z6048,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1274 121),(R Z7727 u111 111),(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R u62 Z2360 62),Z3762⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z6412 u28 28),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,Z1589,(R u116 Z2695 116),Z4971⟩,⟨⟨(R u7 Z720 7),(R Z6907 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,(R u116 Z1847 116),(R u126 (R u121 Z2997 121) 126),(R (R (R (R Z5341 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),Z7274,(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52),(R (R (R u20 (R Z996 u4 4) 20) u28 28) u52 52)⟩,Z2164,Z3384,Z5565⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6148,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1389,(R (R Z7767 u28 28) u111 111),Z1389,Z1389⟩,Z2454,Z3825⟩,⟨⟨(R (R u12 (R Z571 u4 4) 12) u28 28),Z6516,(R (R u12 (R Z571 u4 4) 12) u28 28),(R (R u12 (R Z571 u4 4) 12) u28 28)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R u53 Z2741 53) u61 61),Z5040⟩,⟨⟨Z782,Z6978,Z782,Z782⟩,(R u53 Z1888 53),(R u121 Z3057 121),(R (R (R (R Z5371 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1088,(R Z7449 u28 28),Z1088,Z1088⟩,(R u43 Z2244 43),Z3510,(R (R Z5656 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6248,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R (R Z1470 u30 30) u61 61),Z2507,Z3874⟩,⟨⟨(R Z649 u69 69),Z6600,(R Z649 u69 69),(R Z649 u69 69)⟩,(R u65 Z1692 65),(R Z2877 u117 117),Z5227⟩,⟨⟨(R u1 Z823 1),Z7064,(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1996 7),(R u126 Z3199 126),(R (R Z5403 u26 26) u90 90)⟩,⟨⟨(R u7 Z1135 7),(R Z7524 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u12 Z2262 12),Z3614,(R (R Z5730 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z369 71),Z6328,(R u71 Z369 71),(R u71 Z369 71)⟩,(R u126 Z1542 126),(R u116 Z2602 116),Z4929⟩,⟨⟨Z684,Z6884,Z684,Z684⟩,(R Z1761 u102 102),(R u121 Z2954 121),(R (R (R (R Z5316 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7129 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u120 Z2076 120),(R Z3259 u128 128),Z5486⟩,⟨⟨(R u71 Z1172 71),(R Z7592 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2310,Z3707,Z5788⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z5845,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1206 u56 56),(R Z7627 u111 111),(R Z1206 u56 56),(R Z1206 u56 56)⟩,Z2326,Z3716⟩,⟨⟨(R u65 Z418 65),(R Z6340 u111 111),(R u65 Z418 65),(R u65 Z418 65)⟩,Z1557,(R Z2635 u52 52),(R (R (R (R Z4941 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z701,Z6889,Z701,Z701⟩,(R (R Z1813 u67 67) u107 107),(R u121 Z2959 121),(R (R Z5325 u26 26) u90 90)⟩,⟨⟨Z917,(R Z7167 u111 111),Z917,Z917⟩,(R u121 Z2115 121),Z3321,Z5501⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6068,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1341,(R Z7741 u28 28),Z1341,Z1341⟩,(R u126 Z2380 126),Z3780⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6452,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1595,(R u120 (R u116 Z2704 116) 120),(R (R Z4991 u38 38) u102 102)⟩,⟨⟨(R u71 Z739 71),Z6928,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u68 Z1853 68),(R u57 Z3022 57),(R (R Z5347 u26 26) u90 90)⟩,⟨⟨Z1051,Z7300,Z1051,Z1051⟩,Z2186,Z3437,(R (R Z5587 u38 38) u102 102)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6188,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1427,Z7839,Z1427,Z1427⟩,Z2472,Z3854⟩,⟨⟨(R Z621 u5 5),(R Z6548 u28 28),(R Z621 u5 5),(R Z621 u5 5)⟩,Z1640,(R u62 (R u53 Z2781 53) 62),(R (R Z5198 u26 26) u90 90)⟩,⟨⟨Z799,(R Z6997 u28 28),Z799,Z799⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R Z3094 u28 28) u64 64),(R (R Z5377 u26 26) u90 90)⟩,⟨⟨Z1110,(R Z7487 u111 111),Z1110,Z1110⟩,(R u43 (R u12 Z2249 12) 43),Z3524,Z5691⟩⟩,⟨⟨⟨(R u7 Z342 7),Z6272,(R u7 Z342 7),(R u7 Z342 7)⟩,Z1485,(R u121 Z2541 121),Z3880⟩,⟨⟨Z654,Z6652,Z654,Z654⟩,(R u65 Z1704 65),(R u120 (R u116 Z2916 116) 120),Z5241⟩,⟨⟨(R u65 Z849 65),Z7078,(R u65 Z849 65),(R u65 Z849 65)⟩,(R u71 Z2016 71),(R u126 Z3208 126),(R (R Z5417 u26 26) u90 90)⟩,⟨⟨(R u7 Z1145 7),Z7541,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2289 u107 107),Z3632,(R (R Z5738 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5906,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1222,(R Z7692 u28 28),Z1222,Z1222⟩,(R Z2345 u111 111),Z3737⟩,⟨⟨(R u65 Z428 65),Z6368,(R u65 Z428 65),(R u65 Z428 65)⟩,Z1568,(R u116 Z2646 116),(R (R Z4947 u26 26) u90 90)⟩,⟨⟨Z705,Z6893,Z705,Z705⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2963 121),(R (R (R (R Z5329 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7217 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,(R u121 Z2128 121),Z3339,(R (R Z5532 u38 38) u102 102)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z6108,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R Z1363 u28 28),(R Z7750 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u126 Z2393 126),Z3787⟩,⟨⟨(R (R Z545 u67 67) u107 107),Z6476,(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,Z1603,(R u53 Z2722 53),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R Z754 u111 111),Z6941,(R Z754 u111 111),(R Z754 u111 111)⟩,(R u116 (R u68 Z1860 68) 116),(R u57 (R u43 Z3032 43) 57),(R (R Z5358 u26 26) u90 90)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),(R Z7401 u28 28),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u43 Z2196 43),Z3447,(R (R Z5603 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6208,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,(R (R (R Z1444 u76 76) u84 84) u90 90),Z2495,Z3861⟩,⟨⟨Z629,(R Z6556 u28 28),Z629,Z629⟩,(R Z1656 u128 128),(R u126 Z2816 126),(R (R Z5203 u26 26) u90 90)⟩,⟨⟨(R Z806 u76 76),Z7039,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u7 Z1984 7),(R u126 (R u121 Z3151 121) 126),(R (R Z5392 u26 26) u90 90)⟩,⟨⟨Z1124,Z7505,Z1124,Z1124⟩,Z2253,Z3550,(R (R Z5710 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z362 71),Z6292,(R u71 Z362 71),(R u71 Z362 71)⟩,Z1497,Z2560,Z3884⟩,⟨⟨Z665,Z6672,Z665,Z665⟩,(R Z1735 u38 38),(R u57 Z2939 57),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),Z7088,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2052 u38 38),Z3229,Z5435⟩,⟨⟨(R u71 Z1158 71),Z7557,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2293 u76 76) u107 107),Z3645,(R (R Z5746 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6032,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1229 u84 84),Z7708,(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2351 62),Z3756⟩,⟨⟨(R u12 Z453 12),Z6400,(R u12 Z453 12),(R u12 Z453 12)⟩,Z1583,Z2658,Z4959⟩,⟨⟨(R u7 Z714 7),Z6897,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1823,(R u62 (R u57 Z2971 57) 62),(R (R Z5334 u26 26) u90 90)⟩,⟨⟨(R u20 Z971 20),(R Z7253 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2157,Z3375,(R (R Z5540 u38 38) u102 102)⟩⟩,⟨⟨⟨Z247,(R Z6130 u28 28),Z247,Z247⟩,⟨Z1373,(R Z7759 u28 28),Z1373,Z1373⟩,(R u43 Z2413 43),Z3805⟩,⟨⟨(R u12 Z559 12),Z6500,(R u12 Z559 12),(R u12 Z559 12)⟩,Z1614,(R u53 Z2732 53),Z5031⟩,⟨⟨Z774,Z6955,Z774,Z774⟩,(R u116 (R u68 Z1864 68) 116),(R u121 Z3046 121),(R (R (R (R Z5366 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨Z1077,(R Z7434 u28 28),Z1077,Z1077⟩,(R u43 Z2212 43),Z3491,Z5631⟩⟩,⟨⟨⟨(R u71 Z330 71),Z6236,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1459,(R (R Z2504 u111 111) u128 128),Z3866⟩,⟨⟨Z644,Z6580,Z644,Z644⟩,(R u1 Z1666 1),(R u120 Z2856 120),Z5222⟩,⟨⟨(R Z810 u76 76),Z7060,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u7 Z1992 7),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R Z5398 u26 26) u90 90)⟩,⟨⟨Z1128,Z7518,Z1128,Z1128⟩,Z2259,Z3610,(R (R Z5716 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u68 Z366 68) 71),(R Z6310 u28 28),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,(R u126 Z1535 126),(R u116 Z2589 116),Z4923⟩,⟨⟨Z680,Z6688,Z680,Z680⟩,Z1758,(R u121 Z2950 121),(R (R Z5267 u38 38) u102 102)⟩,⟨⟨(R Z889 u26 26),Z7107,(R Z889 u26 26),(R Z889 u26 26)⟩,(R u120 Z2064 120),(R (R Z3234 u61 61) u64 64),(R (R Z5463 u38 38) u102 102)⟩,⟨⟨(R u71 Z1167 71),(R Z7588 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2299,Z3689,Z5772⟩⟩⟩,⟨⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z6052,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1276 121),Z7729,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u62 Z2364 62),Z3763⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z6416,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,Z1590,(R u120 (R u116 Z2697 116) 120),(R (R Z4980 u38 38) u102 102)⟩,⟨⟨(R u7 Z722 7),(R Z6922 u28 28),(R u7 Z722 7),(R u7 Z722 7)⟩,Z1849,Z3018,(R (R Z5342 u26 26) u90 90)⟩,⟨⟨Z1023,(R Z7287 u111 111),Z1023,Z1023⟩,Z2167,Z3385,Z5567⟩⟩,⟨⟨⟨(R (R Z271 u5 5) u38 38),Z6154,(R (R Z271 u5 5) u38 38),(R (R Z271 u5 5) u38 38)⟩,⟨Z1390,Z7783,Z1390,Z1390⟩,Z2458,Z3830⟩,⟨⟨(R (R u12 (R Z572 u4 4) 12) u28 28),(R Z6524 u111 111),(R (R u12 (R Z572 u4 4) 12) u28 28),(R (R u12 (R Z572 u4 4) 12) u28 28)⟩,Z1633,(R (R u53 Z2744 53) u61 61),(R (R Z5193 u26 26) u90 90)⟩,⟨⟨Z787,(R Z6982 u28 28),Z787,Z787⟩,(R (R Z1893 u5 5) u38 38),(R u121 Z3059 121),(R (R (R (R Z5372 u26 26) u38 38) u90 90) u102 102)⟩,⟨⟨(R Z1098 u30 30),(R (R Z7450 u28 28) u111 111),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u43 Z2245 43),Z3512,(R (R Z5658 u38 38) u102 102)⟩⟩,⟨⟨⟨Z334,Z6252,Z334,Z334⟩,(R (R Z1471 u30 30) u61 61),(R u57 Z2509 57),Z3875⟩,⟨⟨(R Z650 u69 69),Z6614,(R Z650 u69 69),(R Z650 u69 69)⟩,(R u65 Z1698 65),(R u120 (R u116 Z2905 116) 120),Z5228⟩,⟨⟨(R u65 Z840 65),(R Z7072 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u7 Z1997 7),(R u126 Z3204 126),(R (R Z5406 u26 26) u90 90)⟩,⟨⟨(R u7 Z1137 7),(R Z7526 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2279,Z3615,(R (R Z5731 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 Z370 71),Z6330,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u126 Z1546 126),Z2611,Z4930⟩,⟨⟨Z692,Z6885,Z692,Z692⟩,(R Z1764 u102 102),(R u121 Z2955 121),(R (R Z5317 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7130 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R Z2078 u102 102),(R (R Z3260 u111 111) u128 128),Z5487⟩,⟨⟨(R u71 Z1174 71),(R Z7593 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2313,Z3708,Z5818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18409 ok18409)
