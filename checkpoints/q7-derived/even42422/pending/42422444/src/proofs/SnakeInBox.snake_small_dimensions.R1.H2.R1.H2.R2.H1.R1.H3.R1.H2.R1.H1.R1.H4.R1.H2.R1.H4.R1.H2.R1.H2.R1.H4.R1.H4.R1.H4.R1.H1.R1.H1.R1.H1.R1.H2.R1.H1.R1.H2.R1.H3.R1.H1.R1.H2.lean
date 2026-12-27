import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27600 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10201686040) (lf 90117) (lf 90117)) (node (lf 123705863954585) (lf 15033172020) (lf 123705863954585) (lf 123705863954585)) (node (lf 15570960585) (lf 720650713075810312) (lf 15570960585) (lf 15570960585)) (node (lf 7315693613) (lf 111063023042628) (lf 7315693613) (lf 7315693613))) (node (node (lf 900803497552822404) (lf 981901273039798283) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 90067113590792198824411146) (lf 8412697194487219961932) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724066449) (lf 7453151215494289850380) (lf 114912724066449) (lf 114912724066449)) (lf 17248805055)) (node (node (lf 14026940557) (lf 7527172385566955733016) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 1103496267042521096) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999920078253867162) (lf 720658408449245206) (lf 999920078253867162) (lf 999920078253867162)) (lf 3309861)) (node (node (lf 101715094462601) (lf 15435874344) (lf 101715094462601) (lf 101715094462601)) (node (lf 1564859) (lf 1103496269726875696) (lf 1564859) (lf 1564859)) (node (lf 15369789603) (lf 87966836375584) (lf 15369789603) (lf 15369789603)) (lf 3277145))) (node (node (node (lf 1204359) (lf 1008900883859898412) (lf 1204359) (lf 1204359)) (node (lf 12013838499) (lf 9150539925943575281722) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 747672309497905160) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 974931) (lf 1044949469739221062) (lf 974931) (lf 974931))) (node (node (lf 9887797121270128132100) (lf 1026943867054456843) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 11068532859376786292772) (lf 8486511196778003169364) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1728707) (lf 8560054939110678544396) (lf 1728707) (lf 1728707)) (lf 3252619)) (node (node (lf 12013723795) (lf 8265123213309972791320) (lf 12013723795) (lf 12013723795)) (node (lf 11363716796102272647188) (lf 1103509461987557396) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 15101305037) (lf 8781442895090918227990) (lf 15101305037) (lf 15101305037)) (lf 3211569)) (node (node (lf 14698111123) (lf 112161729380396) (lf 14698111123) (lf 14698111123)) (node (lf 869299194036617376) (lf 134706147213380) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1099008066820260004) (lf 8560081973902582349860) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 136348770959412) (lf 4630618117) (lf 4630618117)) (node (lf 125905692565667) (lf 119859653066816) (lf 125905692565667) (lf 125905692565667)) (node (lf 1062970472298815690) (lf 8560081958509419560968) (lf 1062970472298815690) (lf 1062970472298815690)) (lf 991349)) (node (node (lf 647199) (lf 15436177510) (lf 647199) (lf 647199)) (node (lf 3288719403) (lf 125358956118106) (lf 3288719403) (lf 3288719403)) (node (lf 14967005335) (lf 7010438369321756573716) (lf 14967005335) (lf 14967005335)) (lf 3260685)) (node (node (lf 14295408773) (lf 900814488306286632) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 134700912394272) (lf 12953526425) (lf 12953526425)) (node (lf 14967070927) (lf 7453232287984164061210) (lf 14967070927) (lf 14967070927)) (lf 3309887)) (node (node (lf 120957017686156) (lf 125355869110316) (lf 120957017686156) (lf 120957017686156)) (node (lf 55530505183301) (lf 630578719320277000) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857454854310) (lf 909828290939273254) (lf 130857454854310) (lf 130857454854310)) (lf 3252619))) (node (node (node (lf 1122439) (lf 954873081225707592) (lf 1122439) (lf 1122439)) (node (lf 1035923583015338118) (lf 119860189937736) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 909801897425715208) (lf 7449862223) (lf 7449862223)) (lf 136905574121656)) (node (node (lf 1695919) (lf 8043555118842196099096) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 136354877866086) (lf 16040452267) (lf 16040452267)) (node (lf 12691792317210304249880) (lf 6494019607249497178132) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3277079)) (node (node (lf 13745439023113) (lf 13422362664) (lf 13745439023113) (lf 13745439023113)) (node (lf 104466155389082) (lf 101166210834470) (lf 104466155389082) (lf 104466155389082)) (node (lf 141302345490641) (lf 6494001599448057430048) (lf 141302345490641) (lf 141302345490641)) (lf 3342663)) (node (node (lf 10671579287) (lf 112157300195380) (lf 10671579287) (lf 10671579287)) (node (lf 48933703852103) (lf 828744803935240200) (lf 48933703852103) (lf 48933703852103)) (node (lf 136904835899593) (lf 8560081977201117233194) (lf 136904835899593) (lf 136904835899593)) (lf 3383707)))) (node (node (node (node (lf 155659) (lf 9060122664) (lf 155659) (lf 155659)) (node (lf 12953329809) (lf 1117018059967332404) (lf 12953329809) (lf 12953329809)) (node (lf 127557309112456) (lf 828752500516749320) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906480301) (lf 936859785516154954) (lf 15906480301) (lf 15906480301))) (node (node (lf 221195) (lf 116557561544788) (lf 221195) (lf 221195)) (node (lf 102816082649251) (lf 9150593979034708475980) (lf 102816082649251) (lf 102816082649251)) (node (lf 8265082710607389065360) (lf 8559955859918876213260) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 17181687998)) (node (node (lf 11879587985) (lf 109961363914776) (lf 11879587985) (lf 11879587985)) (node (lf 105564995960976) (lf 1103472078054785036) (lf 105564995960976) (lf 105564995960976)) (node (lf 1810525) (lf 6125057705276382412822) (lf 1810525) (lf 1810525)) (lf 3260711)) (node (node (lf 101715631349897) (lf 1008900880973856812) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564831) (lf 16443179076) (lf 1564831) (lf 1564831)) (node (lf 1876069) (lf 828753601907441700) (lf 1876069) (lf 1876069)) (lf 3473755))) (node (node (node (lf 1335435) (lf 11543863340) (lf 1335435) (lf 1335435)) (node (lf 15235080355) (lf 9150593969139103825978) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 8191102041038283653128) (lf 44535388921925) (lf 44535388921925)) (node (lf 1007667) (lf 1044949469739286608) (lf 1007667) (lf 1007667))) (node (node (lf 11610988677) (lf 1117015860944044039) (lf 11610988677) (lf 11610988677)) (node (lf 95119232770189) (lf 125358553464916) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933972254741) (lf 101164465553420) (lf 48933972254741) (lf 48933972254741)) (lf 3449251)) (node (node (lf 1220629) (lf 8486511163792654336024) (lf 1220629) (lf 1220629)) (node (lf 12416606359) (lf 1103478675795738646) (lf 12416606359) (lf 12416606359)) (node (lf 1810637) (lf 82468070260758) (lf 1810637) (lf 1810637)) (lf 3391797)) (node (node (lf 10805797005) (lf 954857686116761644) (lf 10805797005) (lf 10805797005)) (node (lf 1153027619828400288) (lf 134706147213382) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 61029942616103) (lf 90165859631140) (lf 61029942616103) (lf 61029942616103)) (lf 3457383))) (node (node (node (lf 9463472261) (lf 981886982677020730) (lf 9463472261) (lf 9463472261)) (node (lf 125355399856260) (lf 125357211287616) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970472097464460) (lf 101164197281800) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 2040053)) (node (node (lf 1187975) (lf 136348770959466) (lf 1187975) (lf 1187975)) (node (lf 3154468903) (lf 136354072559706) (lf 3154468903) (lf 3154468903)) (node (lf 1818774) (lf 6125039689778361270292) (lf 1818774) (lf 1818774)) (lf 3211535)) (node (node (lf 10256524826167014998022) (lf 11543085096) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136352328261784) (lf 1103475378200330276) (lf 136352328261784) (lf 136352328261784)) (node (lf 1827023) (lf 765696603746287642) (lf 1827023) (lf 1827023)) (lf 3440961)) (node (node (lf 4228128799) (lf 136350985551916) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 5903624711100845686792) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 1044936279760633894) (lf 57731273498697) (lf 57731273498697)) (lf 3473785))) (node (node (node (lf 40134926016521) (lf 13422911560) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 8486529204579442917448) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966972619) (lf 8781695088973470040072) (lf 14966972619) (lf 14966972619)) (lf 1007675)) (node (node (lf 2214731789) (lf 9150359763266782461976) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 1103463281693196296) (lf 1450033) (lf 1450033)) (node (lf 52232909840411) (lf 101165002588180) (lf 52232909840411) (lf 52232909840411)) (lf 3162395)) (node (node (lf 48929945346057) (lf 981901273039798312) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732417495893935505438) (lf 1103496269055787046) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1153045214564942032) (lf 828755800662294560) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3178833)) (node (node (lf 14966579351) (lf 1008922871206674484) (lf 14966579351) (lf 14966579351)) (node (lf 48933166964745) (lf 6051225685288554807304) (lf 48933166964745) (lf 48933166964745)) (node (lf 136355080077512) (lf 101166881636400) (lf 136355080077512) (lf 136355080077512)) (lf 83571943735320)))) (node (node (node (node (lf 548883) (lf 123154362794024) (lf 548883) (lf 548883)) (node (lf 8265006124671624741008) (lf 105565599039546) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 58829979639883) (lf 7674584199774221926408) (lf 58829979639883) (lf 58829979639883)) (node (lf 1648378493358686254) (lf 5906153540) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1269899) (lf 1117009264881107028) (lf 1269899) (lf 1269899)) (node (lf 837764100167843978) (lf 1117004865827848268) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1008921229187940496) (lf 720652910891106316) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 2105537)) (node (node (lf 1543675923) (lf 112160387203096) (lf 1543675923) (lf 1543675923)) (node (lf 3557187619) (lf 1103509461450686476) (lf 3557187619) (lf 3557187619)) (node (lf 6510321749) (lf 828753600967917590) (lf 6510321749) (lf 6510321749)) (lf 3457321)) (node (node (lf 828750302635278472) (lf 1116987273641361452) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 175926223028256) (lf 134705745166440) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678076771388835266596) (lf 8560036937906308562980) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3277151))) (node (node (node (lf 7158066364012550996100) (lf 116553870114827) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351717) (lf 12483117114) (lf 1351717) (lf 1351717)) (node (lf 44535388872717) (lf 765686708141637640) (lf 44535388872717) (lf 44535388872717)) (lf 111830139851395718072385586)) (node (node (lf 139275) (lf 15301927012) (lf 139275) (lf 139275)) (node (lf 130304007577741) (lf 1117009263874359380) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974708232082422267924) (lf 936825693676290060) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3211529)) (node (node (lf 46732801122309) (lf 1026904285038542872) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819259543) (lf 134700241453078) (lf 12819259543) (lf 12819259543)) (node (lf 15101321435) (lf 82469278236694) (lf 15101321435) (lf 15101321435)) (lf 3359035)) (node (node (lf 14832328845) (lf 981879283881033772) (lf 14832328845) (lf 14832328845)) (node (lf 5033746499) (lf 134705073340504) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798886) (lf 828759099599880230) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391851))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 10846892702916925472774) (lf 136352327729216) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 5436465223) (lf 74771488866312) (lf 5436465223) (lf 5436465223)) (lf 2039929)) (node (node (lf 1302667) (lf 774702701744554008) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 126458870415456) (lf 7449468967) (lf 7449468967)) (node (lf 53332287332377) (lf 7674566191972782178324) (lf 53332287332377) (lf 53332287332377)) (lf 3326223)) (node (node (lf 10268893331) (lf 136347495333928) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909034) (lf 134701180813348) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 53332690018337) (lf 7453277323980437848090) (lf 53332690018337) (lf 53332690018337)) (lf 3195205)) (node (node (lf 6375596059) (lf 102261695397940) (lf 6375596059) (lf 6375596059)) (node (lf 12027736542807803314182) (lf 828743704423596040) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 66527500738633) (lf 91265371242534) (lf 66527500738633) (lf 66527500738633)) (lf 3219847))) (node (node (node (lf 79791760605864921497911300) (lf 981896878281670732) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727649128485) (lf 13422641224) (lf 57727649128485) (lf 57727649128485)) (node (lf 53331750395977) (lf 6051198665889813790732) (lf 53331750395977) (lf 53331750395977)) (lf 2105589)) (node (node (lf 3288473609) (lf 10200973336) (lf 3288473609) (lf 3288473609)) (node (lf 35737416605713) (lf 1103472077786349576) (lf 35737416605713) (lf 35737416605713)) (node (lf 104576584825608357357895706) (lf 81369766592532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3293467)) (node (node (lf 48930482233353) (lf 1008926169741606952) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575611) (lf 134701583466538) (lf 12953575611) (lf 12953575611)) (node (lf 1153045214564843680) (lf 101165807747104) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3342673)) (node (node (lf 10625612834976808763408) (lf 14227767348) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 57730333745221) (lf 693629114103578632) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176133265261609002) (lf 936845484885573680) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 918817891967762443)))) (node (node (node (node (lf 1138821) (lf 1105960) (lf 1138821) (lf 1138821)) (node (lf 3422855203) (lf 112162668904506) (lf 3422855203) (lf 3422855203)) (node (lf 120410416455883) (lf 8781388844198808289288) (lf 120410416455883) (lf 120410416455883)) (node (lf 958563) (lf 114355115524164) (lf 958563) (lf 958563))) (node (node (lf 9887652990688889487364) (lf 119856096428122) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 26941055131661) (lf 981901274113589332) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698586323) (lf 828753600296828940) (lf 14698586323) (lf 14698586323)) (lf 3162371)) (node (node (lf 10403094675) (lf 8486457120597125791768) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 1103478675661520916) (lf 12550824099) (lf 12550824099)) (node (lf 14832853205) (lf 792716002353086486) (lf 14832853205) (lf 14832853205)) (lf 3391789)) (node (node (lf 10404368998033136959498) (lf 9150449846254446313516) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691323553) (lf 1103509464806129726) (lf 106115691323553) (lf 106115691323553)) (node (lf 130307766132901) (lf 828759099465662500) (lf 130307766132901) (lf 130307766132901)) (lf 3514795))) (node (node (node (lf 2483101701) (lf 126453166161972) (lf 2483101701) (lf 2483101701)) (node (lf 55528357437477) (lf 9150503900445091135552) (lf 55528357437477) (lf 55528357437477)) (node (lf 114912724082829) (lf 792708305905909768) (lf 114912724082829) (lf 114912724082829)) (lf 1859795)) (node (node (lf 253963) (lf 1117018061242564708) (lf 253963) (lf 253963)) (node (lf 1062946280693907596) (lf 123159932829786) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098999269653364884) (lf 6051207677487115059220) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3326217)) (node (node (lf 10268876947) (lf 10201415704) (lf 10268876947) (lf 10268876947)) (node (lf 104465954128022) (lf 1103473178908606496) (lf 104465954128022) (lf 104465954128022)) (node (lf 1843423) (lf 6272613645666841002010) (lf 1843423) (lf 1843423)) (lf 3522875)) (node (node (lf 87971266199692) (lf 8486511174787770613804) (lf 87971266199692) (lf 87971266199692)) (node (lf 42336097181763) (lf 1103512766159634536) (lf 42336097181763) (lf 42336097181763)) (node (lf 131407143526567) (lf 8560081975002093977638) (lf 131407143526567) (lf 131407143526567)) (lf 3285391))) (node (node (node (lf 73735) (lf 900825487650652224) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 8265096218100487585864) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 1044909887320522760) (lf 6375989323) (lf 6375989323)) (lf 1693419988264583256)) (node (node (lf 1433735) (lf 10200875032) (lf 1433735) (lf 1433735)) (node (lf 12819243183) (lf 126459138850916) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769417) (lf 6272631656766815633428) (lf 66526963769417) (lf 66526963769417)) (lf 3326229)) (node (node (lf 1237139) (lf 12885426216) (lf 1237139) (lf 1237139)) (node (lf 105015911211163) (lf 1103509463061299236) (lf 105015911211163) (lf 105015911211163)) (node (lf 12986944728738600452128) (lf 6125057710773940551712) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211591)) (node (node (lf 10805829787) (lf 1116998268757737524) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 5903633718300100444168) (lf 44535120453701) (lf 44535120453701)) (node (lf 13282128667113555558440) (lf 1044926379995103270) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3441021))) (node (node (node (lf 110511187435657) (lf 13691314252) (lf 110511187435657) (lf 110511187435657)) (node (lf 10920940892388331913224) (lf 954875278302806092) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912858317001) (lf 828743704692031500) (lf 114912858317001) (lf 114912858317001)) (lf 2007261)) (node (node (lf 5436219409) (lf 102264782405656) (lf 5436219409) (lf 5436219409)) (node (lf 11215908654132681342992) (lf 134702523547656) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 122610245066907) (lf 6272586621870053474326) (lf 122610245066907) (lf 122610245066907)) (lf 3277089)) (node (node (lf 84122774184073) (lf 1117015860944044072) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953575599) (lf 134702523875376) (lf 12953575599) (lf 12953575599)) (node (lf 7181475939) (lf 936836688792551456) (lf 7181475939) (lf 7181475939)) (lf 3490133)) (node (node (lf 10805829785) (lf 14630469684) (lf 10805829785) (lf 10805829785)) (node (lf 48933703852041) (lf 828750301493461000) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742821) (lf 936845485422542896) (lf 7315742821) (lf 7315742821)) (lf 1026904284635267083))))) (node (node (node (node (node (lf 155653) (lf 1116976279532273688) (lf 155653) (lf 155653)) (node (lf 10805780625) (lf 1117015860944044084) (lf 10805780625) (lf 10805780625)) (node (lf 13960290440) (lf 6125057697579801018376) (lf 13960290440) (lf 13960290440)) (node (lf 7315497005) (lf 114361557975108) (lf 7315497005) (lf 7315497005))) (node (node (lf 900803498022609030) (lf 1008922873824018516) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 90068884478223274941366282) (lf 119860458373196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085556881) (lf 7674512144379207122956) (lf 123709085556881) (lf 123709085556881)) (lf 16040845503)) (node (node (lf 10805715081) (lf 7822320290746845429784) (lf 10805715081) (lf 10805715081)) (node (lf 105564995961004) (lf 134699301928968) (lf 105564995961004) (lf 105564995961004)) (node (lf 999920078253801626) (lf 7674566193072293806102) (lf 999920078253801626) (lf 999920078253801626)) (lf 3162407)) (node (node (lf 88520954912905) (lf 868392) (lf 88520954912905) (lf 88520954912905)) (node (lf 12819325103) (lf 134701986283568) (lf 12819325103) (lf 12819325103)) (node (lf 15504007363) (lf 936836689329520672) (lf 15504007363) (lf 15504007363)) (lf 3342681))) (node (node (node (lf 1335431) (lf 94567328989228) (lf 1335431) (lf 1335431)) (node (lf 15235063971) (lf 981886980462428218) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 747672309632122888) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 974899) (lf 122052099637318) (lf 974899) (lf 974899))) (node (node (lf 11611021453) (lf 15033491552) (lf 11611021453) (lf 11611021453)) (node (lf 11068532857727317475340) (lf 123159530176596) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1728659) (lf 792710504794947596) (lf 1728659) (lf 1728659)) (lf 3260675)) (node (node (lf 12013756563) (lf 981868288764755992) (lf 12013756563) (lf 12013756563)) (node (lf 1387172460461588500) (lf 1103469879702585366) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1843421) (lf 855766397136388118) (lf 1843421) (lf 1843421)) (lf 3244337)) (node (node (lf 14698373275) (lf 9150503889449974857772) (lf 14698373275) (lf 14698373275)) (node (lf 1153027620231119024) (lf 16442392646) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1099008067021611172) (lf 8781442902787499622436) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 3457381))) (node (node (node (lf 2483200005) (lf 918836583665713163) (lf 2483200005) (lf 2483200005)) (node (lf 125905692565637) (lf 9150566950839874437184) (lf 125905692565637) (lf 125905692565637)) (node (lf 990906280989769868) (lf 8781442887394336833544) (lf 990906280989769868) (lf 990906280989769868)) (lf 958565)) (node (node (lf 647215) (lf 1106026) (lf 647215) (lf 647215)) (node (lf 3288719399) (lf 126458467762266) (lf 3288719399) (lf 3288719399)) (node (lf 1818834) (lf 675621313871790100) (lf 1818834) (lf 1818834)) (lf 3293453)) (node (node (lf 954846693886673028) (lf 918828887084204072) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16711688377) (lf 134700912541728) (lf 16711688377) (lf 16711688377)) (node (lf 1827035) (lf 6494019610548032061466) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 1302559) (lf 9150611975841031946284) (lf 1302559) (lf 1302559)) (node (lf 55531042054213) (lf 7453115184498247565320) (lf 55531042054213) (lf 55531042054213)) (node (lf 130857387704486) (lf 936849888703545382) (lf 130857387704486) (lf 130857387704486)) (lf 3408249))) (node (node (node (lf 1237127) (lf 954873077803057163) (lf 1237127) (lf 1237127)) (node (lf 26940786663461) (lf 8412724213885960978504) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 936823495189987336) (lf 14027448523) (lf 14027448523)) (lf 1153058410180968632)) (node (node (lf 7600842271574581133446) (lf 8264916047727113371672) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819226791) (lf 16643981418) (lf 12819226791) (lf 12819226791)) (node (lf 12691900403601361141784) (lf 828755799856988180) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 3293463)) (node (node (lf 48929945346069) (lf 1008918473160097832) (lf 48929945346069) (lf 48929945346069)) (node (lf 102816283967642) (lf 1103486373450989606) (lf 102816283967642) (lf 102816283967642)) (node (lf 123710025113761) (lf 828753601639006240) (lf 123710025113761) (lf 123710025113761)) (lf 3162443)) (node (node (lf 12819095707) (lf 13690830900) (lf 12819095707) (lf 12819095707)) (node (lf 57729796874311) (lf 675614715459846152) (lf 57729796874311) (lf 57729796874311)) (node (lf 136355080093924) (lf 93464394498090) (lf 136355080093924) (lf 136355080093924)) (lf 83571943604235)))) (node (node (node (node (lf 286731) (lf 105562176487464) (lf 286731) (lf 286731)) (node (lf 15100813457) (lf 15435874356) (lf 15100813457) (lf 15100813457)) (node (lf 127557309112456) (lf 738665110243147784) (lf 127557309112456) (lf 127557309112456)) (node (lf 130307430383788) (lf 114361558040656) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 352267) (lf 14228185172) (lf 352267) (lf 352267)) (node (lf 6862972516324592599178) (lf 125358016593996) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 941365585509941392) (lf 8781316788803793485836) (lf 941365585509941392) (lf 941365585509941392)) (lf 15973728446)) (node (node (lf 14027071633) (lf 9150485864056349065240) (lf 14027071633) (lf 14027071633)) (node (lf 105564995944592) (lf 1103473177566429196) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510321755) (lf 6493992586751244533782) (lf 6510321755) (lf 6510321755)) (lf 3309863)) (node (node (lf 720660063086346376) (lf 1026915279751774252) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1581121) (lf 16443179078) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 747687702794911780) (lf 57731139018789) (lf 57731139018789)) (lf 3490139))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 1335443) (lf 1335443)) (node (lf 12013887651) (lf 1026922976736215098) (lf 12013887651) (lf 12013887651)) (node (lf 44535388921869) (lf 8560036922513145774088) (lf 44535388921869) (lf 44535388921869)) (lf 811091)) (node (node (lf 13758472325) (lf 1117015861950873696) (lf 13758472325) (lf 13758472325)) (node (lf 130303739125901) (lf 9150611997831264501844) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132995510293) (lf 909828289194442764) (lf 51132995510293) (lf 51132995510293)) (lf 3514795)) (node (node (lf 46732801122323) (lf 1008889886529028120) (lf 46732801122323) (lf 46732801122323)) (node (lf 12819308711) (lf 134702523662358) (lf 12819308711) (lf 12819308711)) (node (lf 1826911) (lf 82469278220310) (lf 1826911) (lf 1826911)) (lf 3424565)) (node (node (lf 14832378011) (lf 116559775957036) (lf 14832378011) (lf 14832378011)) (node (lf 1597507) (lf 1103509465611436106) (lf 1597507) (lf 1597507)) (node (lf 57731273252903) (lf 1044925280483475492) (lf 57731273252903) (lf 57731273252903)) (lf 3309929))) (node (node (node (lf 10000343173) (lf 1026922976333217803) (lf 10000343173) (lf 10000343173)) (node (lf 1026915284114751620) (lf 126456722931776) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1062970472298815628) (lf 1044936277747367944) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 2007269)) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 4228243499) (lf 1026943867457142880) (lf 4228243499) (lf 4228243499)) (node (lf 14899888278) (lf 828750302298767380) (lf 14899888278) (lf 14899888278)) (lf 3244303)) (node (node (lf 1252013892092182534) (lf 1116987273641295912) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1531963) (lf 1103478676735262756) (lf 1531963) (lf 1531963)) (node (lf 1826975) (lf 7453250302382673575962) (lf 1826975) (lf 1826975)) (lf 3522881)) (node (node (lf 6375612447) (lf 954865381221548084) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 6051198663690790535176) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273498665) (lf 1071957877524906022) (lf 57731273498665) (lf 57731273498665)) (lf 3506553))) (node (node (node (lf 40134926082057) (lf 954875276826345483) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 125357748158536) (lf 57727649128487) (lf 57727649128487)) (node (lf 16040714443) (lf 5534689831825006821388) (lf 16040714443) (lf 16040714443)) (lf 1007725)) (node (node (lf 3288473613) (lf 954846689523826712) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 1103464381204840456) (lf 35737416622125) (lf 35737416622125)) (node (lf 50033349713947) (lf 81368558632980) (lf 50033349713947) (lf 50033349713947)) (lf 3195163)) (node (node (lf 18143619751945) (lf 1008922871206674472) (lf 18143619751945) (lf 18143619751945)) (node (lf 1432179870104141854) (lf 134701315194918) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1013431976714698912) (lf 765699902281170976) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3211601)) (node (node (lf 14966841503) (lf 1026937269984591924) (lf 14966841503) (lf 14966841503)) (node (lf 57729259986953) (lf 6125012661583527231496) (lf 57729259986953) (lf 57729259986953)) (node (lf 61030211084363) (lf 1044936280431722544) (lf 61030211084363) (lf 61030211084363)) (lf 83571943833624)))) (node (node (node (node (lf 548899) (lf 125351036780555) (lf 548899) (lf 548899)) (node (lf 1335331) (lf 9150449853951027707962) (lf 1335331) (lf 1335331)) (node (lf 99739700883462732043010058) (lf 738665111585325064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911055) (lf 122052099489860) (lf 16040911055) (lf 16040911055))) (node (node (lf 1400971) (lf 1008926172627337306) (lf 1400971) (lf 1400971)) (node (lf 837765199679471754) (lf 136353133035596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1728595) (lf 7453205258689818394636) (lf 1728595) (lf 1728595)) (lf 17249018081)) (node (node (lf 1812111379) (lf 9150503878454858579992) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 1103464382010146836) (lf 1532083) (lf 1532083)) (node (lf 6510321741) (lf 747680006213517334) (lf 6510321741) (lf 6510321741)) (lf 3195179)) (node (node (lf 1269787) (lf 837764095804915756) (lf 1269787) (lf 1269787)) (node (lf 175926222913568) (lf 134706147819630) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076773038304034852) (lf 8781397866791225835556) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3318163))) (node (node (node (lf 1089541) (lf 119852807651339) (lf 1089541) (lf 1089541)) (node (lf 29139809902627) (lf 1116994970223198266) (lf 29139809902627) (lf 29139809902627)) (node (lf 59928551661581) (lf 765686709349597192) (lf 59928551661581) (lf 59928551661581)) (lf 2007267)) (node (node (lf 253969) (lf 15301640203) (lf 253969) (lf 253969)) (node (lf 130303739076749) (lf 136353669906516) (lf 130303739076749) (lf 130303739076749)) (node (lf 102762974726246480931749908) (lf 909804096448970764) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227913)) (node (node (lf 10182836929063844724740) (lf 125354526933016) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 12013854871) (lf 1103509462121775126) (lf 12013854871) (lf 12013854871)) (node (lf 123710025195727) (lf 999881586957139990) (lf 123710025195727) (lf 123710025195727)) (lf 3391803)) (node (node (lf 10805747853) (lf 119858310889516) (lf 10805747853) (lf 10805747853)) (node (lf 14161633475) (lf 134705744511064) (lf 14161633475) (lf 14161633475)) (node (lf 131407277777123) (lf 792724798580326438) (lf 131407277777123) (lf 131407277777123)) (lf 3441003))) (node (node (node (lf 11074183301) (lf 12482723851) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 7822338331533634011208) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6376005711) (lf 909801896486141960) (lf 6376005711) (lf 6376005711)) (lf 66528440295513)) (node (node (lf 1433739) (lf 83566373699608) (lf 1433739) (lf 1433739)) (node (lf 7449600047) (lf 15033253984) (lf 7449600047) (lf 7449600047)) (node (lf 66526426865737) (lf 720657310145576980) (lf 66526426865737) (lf 66526426865737)) (lf 3178773)) (node (node (lf 10268893331) (lf 1008908577555300392) (lf 10268893331) (lf 10268893331)) (node (lf 11585104751532957909018) (lf 134701180829732) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332689952801) (lf 792718202718519322) (lf 53332689952801) (lf 53332689952801)) (lf 3227973)) (node (node (lf 4228112407) (lf 12482723892) (lf 4228112407) (lf 4228112407)) (node (lf 12027736546106405347334) (lf 666607516205088776) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 66527500738601) (lf 936839987327451174) (lf 66527500738601) (lf 66527500738601)) (lf 3375485))) (node (node (node (lf 79791760605869319544422404) (lf 1008918476045942860) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112224777) (lf 136352864600136) (lf 57727112224777) (lf 57727112224777)) (node (lf 101553310987325458780586000) (lf 6124985642184786214924) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2105581)) (node (node (lf 5435957257) (lf 7822257240352062128152) (lf 5435957257) (lf 5435957257)) (node (lf 35737416572945) (lf 1103473177297993736) (lf 35737416572945) (lf 35737416572945)) (node (lf 104576584816600607743361050) (lf 81369766608916) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3178785)) (node (node (lf 10330573015638421454868) (lf 14630469672) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12953575599) (lf 134701583482922) (lf 12953575599) (lf 12953575599)) (node (lf 1153045214430625952) (lf 101165807894560) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3391829)) (node (node (lf 10625756950164884619280) (lf 1117009263874179124) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933166948361) (lf 6051252706886319079432) (lf 48933166948361) (lf 48933166948361)) (node (lf 109412288176133265261412394) (lf 96762929381424) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 954846692946640920)))) (node (node (node (node (lf 1204357) (lf 327691) (lf 1204357) (lf 1204357)) (node (lf 2886000675) (lf 8265096210403906191418) (lf 2886000675) (lf 2886000675)) (node (lf 120410282221763) (lf 6272640657369000624136) (lf 120410282221763) (lf 120410282221763)) (node (lf 958547) (lf 122052099637316) (lf 958547) (lf 958547))) (node (node (lf 9887797105876965343236) (lf 14630838362) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 24741897609229) (lf 119860995244116) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916739) (lf 828755799320117260) (lf 14295916739) (lf 14295916739)) (lf 3187075)) (node (node (lf 12013707411) (lf 954846691000483864) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 134702523645972) (lf 12550824083) (lf 12550824083)) (node (lf 14832853197) (lf 7453277321781414592534) (lf 14832853197) (lf 14832853197)) (lf 3457325)) (node (node (lf 12550660251) (lf 109962706092076) (lf 12550660251) (lf 12550660251)) (node (lf 106115288670369) (lf 16442245188) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099008067021611234) (lf 792723699068698660) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 3539297))) (node (node (node (lf 4630585349) (lf 1105972) (lf 4630585349) (lf 4630585349)) (node (lf 55528894308389) (lf 8412670166292385923136) (lf 55528894308389) (lf 55528894308389)) (node (lf 121509793849485) (lf 7453277314084833198088) (lf 121509793849485) (lf 121509793849485)) (lf 1859763)) (node (node (lf 385035) (lf 126453166194790) (lf 385035) (lf 385035)) (node (lf 1062944631225090188) (lf 9150593986731289870426) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 134154714497172) (lf 6124994653782087483412) (lf 134154714497172) (lf 134154714497172)) (lf 3178765)) (node (node (lf 14295408787) (lf 1116976278525526040) (lf 14295408787) (lf 14295408787)) (node (lf 101167016493206) (lf 1103478676466827296) (lf 101167016493206) (lf 101167016493206)) (node (lf 15101321375) (lf 7453223280784909303834) (lf 15101321375) (lf 15101321375)) (lf 3162431)) (node (node (lf 120957017735316) (lf 1008900881645305900) (lf 120957017735316) (lf 120957017735316)) (node (lf 46734143692867) (lf 5460866824533992112136) (lf 46734143692867) (lf 46734143692867)) (node (lf 130857454854370) (lf 855785095410728998) (lf 130857454854370) (lf 130857454854370)) (lf 3309935))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (node (lf 11745419427) (lf 8412670170690432434248) (lf 11745419427) (lf 11745419427)) (node (lf 7449731147) (lf 936823494653034504) (lf 7449731147) (lf 7449731147)) (lf 1693419988130267224)) (node (node (lf 1695879) (lf 1116976278524985368) (lf 1695879) (lf 1695879)) (node (lf 16040468655) (lf 15301689444) (lf 16040468655) (lf 16040468655)) (node (lf 53332287234073) (lf 6493992585651732906004) (lf 53332287234073) (lf 53332287234073)) (lf 3162391)) (node (node (lf 1302679) (lf 1116998268757737512) (lf 1302679) (lf 1302679)) (node (lf 102816351084699) (lf 1103478676869480486) (lf 102816351084699) (lf 102816351084699)) (node (lf 12986944728738332016672) (lf 6493992592248802672672) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227975)) (node (node (lf 10805829783) (lf 13422362676) (lf 10805829783) (lf 10805829783)) (node (lf 48933166964805) (lf 6051207670890045292552) (lf 48933166964805) (lf 48933166964805)) (node (lf 136904835916005) (lf 8781695105466144456742) (lf 136904835916005) (lf 136904835916005)) (lf 3473789))) (node (node (node (lf 684626317392527492) (lf 13690830859) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1400875) (lf 116561923440716) (lf 1400875) (lf 1400875)) (node (lf 123709085573325) (lf 7010429357724455305228) (lf 123709085573325) (lf 123709085573325)) (lf 1941725)) (node (node (lf 9731940489) (lf 9150422813661565763608) (lf 9731940489) (lf 9731940489)) (node (lf 11215908654132681310224) (lf 1103486371437723656) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245001371) (lf 6125039690877872898070) (lf 122610245001371) (lf 122610245001371)) (lf 3326241)) (node (node (lf 101715094462613) (lf 1035953265466703912) (lf 101715094462613) (lf 101715094462613)) (node (lf 12953575583) (lf 1103486374122078256) (lf 12953575583) (lf 12953575583)) (node (lf 7181492323) (lf 87966836359200) (lf 7181492323) (lf 7181492323)) (lf 3539285)) (node (node (lf 12953329823) (lf 1026943867054456884) (lf 12953329823) (lf 12953329823)) (node (lf 57729796874249) (lf 720650711733633032) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315742797) (lf 1044931877553242160) (lf 7315742797) (lf 7315742797)) (lf 1026904287253135384))))) (node (node (node (node (node (lf 286725) (lf 94567060045864) (lf 286725) (lf 286725)) (node (lf 12953329817) (lf 125351439925300) (lf 12953329817) (lf 12953329817)) (node (lf 127557309112456) (lf 6272631650169745866760) (lf 127557309112456) (lf 127557309112456)) (node (lf 15906676941) (lf 12348751940) (lf 15906676941) (lf 15906676941))) (node (node (lf 1138699) (lf 1026937269984591879) (lf 1138699) (lf 1138699)) (node (lf 102816082665643) (lf 1008918473831350348) (lf 102816082665643) (lf 102816082665643)) (node (lf 123709085524113) (lf 666609716570521612) (lf 123709085524113) (lf 123709085524113)) (lf 17181819102)) (node (node (lf 11879456905) (lf 8265042148516679974936) (lf 11879456905) (lf 11879456905)) (node (lf 97318457409680) (lf 1103509461182251016) (lf 97318457409680) (lf 97318457409680)) (node (lf 990912328639266970) (lf 720658409657204758) (lf 990912328639266970) (lf 990912328639266970)) (lf 3211559)) (node (node (lf 101715631349909) (lf 16643981352) (lf 101715631349909) (lf 101715631349909)) (node (lf 12819325087) (lf 1103509463866605616) (lf 12819325087) (lf 12819325087)) (node (lf 15504007331) (lf 1044923081460219936) (lf 15504007331) (lf 15504007331)) (lf 3359067))) (node (node (node (lf 1597575) (lf 11543830572) (lf 1597575) (lf 1597575)) (node (lf 11476983971) (lf 119859250413626) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 7674593206973476683784) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1007715) (lf 127550328864838) (lf 1007715) (lf 1007715))) (node (node (lf 13758505101) (lf 15033171979) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292645) (lf 9150593983432754987092) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698569923) (lf 792710506137124876) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 14161240211) (lf 119856968712216) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 1103472078725873686) (lf 12819308723) (lf 12819308723)) (node (lf 14832804045) (lf 855766398478565398) (lf 14832804045) (lf 14832804045)) (lf 3309873)) (node (node (lf 8043618172539877081226) (lf 8412670155297269645356) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1153027620231119008) (lf 134705073340486) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1892455) (lf 1044936279626416164) (lf 1892455) (lf 1892455)) (lf 3506533))) (node (node (node (lf 4630683653) (lf 954865381221548043) (lf 4630683653) (lf 4630683653)) (node (lf 94569074278532) (lf 123158187999296) (lf 94569074278532) (lf 94569074278532)) (node (lf 1062963875027697804) (lf 101164197117960) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 958549)) (node (node (lf 81605370723245044590002182) (lf 868363) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228259887) (lf 14630600794) (lf 4228259887) (lf 4228259887)) (node (lf 14899888278) (lf 8559964871516177481748) (lf 14899888278) (lf 14899888278)) (lf 3326221)) (node (node (lf 1237015) (lf 1008900880973791272) (lf 1237015) (lf 1237015)) (node (lf 16711622809) (lf 1103509462792863776) (lf 16711622809) (lf 16711622809)) (node (lf 14967070927) (lf 828755800259641370) (lf 14967070927) (lf 14967070927)) (lf 3375425)) (node (node (lf 2214846491) (lf 11543593004) (lf 2214846491) (lf 2214846491)) (node (lf 55531042086981) (lf 630578720528236552) (lf 55531042086981) (lf 55531042086981)) (node (lf 1908841) (lf 101166210547750) (lf 1908841) (lf 1908841)) (lf 3424633))) (node (node (node (lf 1368199) (lf 1008916276754251848) (lf 1368199) (lf 1368199)) (node (lf 22542605918217) (lf 123158724870216) (lf 22542605918217) (lf 22542605918217)) (node (lf 14966989007) (lf 8560226073697495678984) (lf 14966989007) (lf 14966989007)) (lf 1007723)) (node (node (lf 1187857) (lf 8412490000317058220056) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 134705744666728) (lf 16040452263) (lf 16040452263)) (node (lf 1794139) (lf 828759098391920660) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 18143619768329) (lf 13690830888) (lf 18143619768329) (lf 18143619768329)) (node (lf 855786745484361882) (lf 134701315031078) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890896033) (lf 747685503771656224) (lf 123709890896033) (lf 123709890896033)) (lf 3195211)) (node (node (lf 14966579355) (lf 1117004865827602484) (lf 14966579355) (lf 14966579355)) (node (lf 44535120453641) (lf 675614715594063880) (lf 44535120453641) (lf 44535120453641)) (node (lf 128108541542600) (lf 1044928579018358826) (lf 128108541542600) (lf 128108541542600)) (lf 9060024331)))) (node (node (node (node (lf 548875) (lf 112159246352424) (lf 548875) (lf 548875)) (node (lf 15101075617) (lf 868404) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 738665110377365512) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 127555697705048) (lf 1957999) (lf 1957999))) (node (node (lf 614411) (lf 14227767307) (lf 614411) (lf 614411)) (node (lf 783720904639398026) (lf 126457528238156) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1008921229322190992) (lf 6272586616372495335436) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2105593)) (node (node (lf 14027202705) (lf 7822338305145354944536) (lf 14027202705) (lf 14027202705)) (node (lf 1466419) (lf 1103478675124649996) (lf 1466419) (lf 1466419)) (node (lf 6241869909) (lf 738672808166719510) (lf 6241869909) (lf 6241869909)) (lf 3326247)) (node (node (lf 828750302635278484) (lf 94565113954348) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356162593) (lf 134704134553680) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076773038304280644) (lf 7674593222366639472676) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3539291))) (node (node (node (lf 1597587) (lf 112155286732811) (lf 1597587) (lf 1597587)) (node (lf 15235113123) (lf 125356808634426) (lf 15235113123) (lf 15235113123)) (node (lf 42336231399437) (lf 8781397851398063046664) (lf 42336231399437) (lf 42336231399437)) (lf 811059)) (node (node (lf 13758734477) (lf 1117015860944044043) (lf 13758734477) (lf 13758734477)) (node (lf 97318390243469) (lf 126458065109076) (lf 97318390243469) (lf 97318390243469)) (node (lf 102762974726248130400632900) (lf 936849886958714892) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3383707)) (node (node (lf 29138736029701) (lf 123155503644696) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819308695) (lf 1103486372377247766) (lf 12819308695) (lf 12819308695)) (node (lf 12913153249393756454942) (lf 1044917583901917206) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3473717)) (node (node (lf 10403094669) (lf 9150539918246993887276) (lf 10403094669) (lf 10403094669)) (node (lf 4765294659) (lf 134704133767248) (lf 4765294659) (lf 4765294659)) (node (lf 65428391780423) (lf 8781695104366632828964) (lf 65428391780423) (lf 65428391780423)) (lf 3342697))) (node (node (node (lf 11074084997) (lf 1035930178205564986) (lf 11074084997) (lf 11074084997)) (node (lf 125355869642884) (lf 12885770304) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 855758700689211400) (lf 1695823) (lf 1695823)) (lf 2007253)) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 7449468971) (lf 125359358771296) (lf 7449468971) (lf 7449468971)) (node (lf 53332287332425) (lf 720657308803399700) (lf 53332287332425) (lf 53332287332425)) (lf 3260687)) (node (node (lf 1252017190694215686) (lf 123151745187880) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 34638576050203) (lf 792723702625468452) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 7674611231267590848538) (lf 1843297) (lf 1843297)) (lf 3547567)) (node (node (lf 2080595991) (lf 981886979388424244) (lf 2080595991) (lf 2080595991)) (node (lf 12027628456416746422278) (lf 6124985639985762959368) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 66527500755017) (lf 91264163282982) (lf 66527500755017) (lf 66527500755017)) (lf 3539321))) (node (node (node (lf 79790579942186610048679940) (lf 954875280517398604) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 9150611991234194735176) (lf 57727112241161) (lf 57727112241161)) (node (lf 16040845519) (lf 5682263784414951669772) (lf 16040845519) (lf 16040845519)) (lf 893021)) (node (node (lf 5435957261) (lf 1008889885857579032) (lf 5435957261) (lf 5435957261)) (node (lf 35737416622121) (lf 1103466580228128776) (lf 35737416622121) (lf 35737416622121)) (node (lf 104576584825608357357961290) (lf 909808493555908628) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3244315)) (node (node (lf 48930482233365) (lf 14227767336) (lf 48930482233365) (lf 48930482233365)) (node (lf 1432179320012783646) (lf 1103509463195516966) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 1153045214564941984) (lf 792721500045443104) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3244369)) (node (node (lf 1318945) (lf 1035944469373550644) (lf 1318945) (lf 1318945)) (node (lf 48933703852101) (lf 6272586614173472079880) (lf 48933703852101) (lf 48933703852101)) (node (lf 61030076604459) (lf 855780690787549232) (lf 61030076604459) (lf 61030076604459)) (lf 900803497418096664)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 2617548835) (lf 109963645616186) (lf 2617548835) (lf 2617548835)) (node (lf 99740291179273090748661770) (lf 8191093033839028895752) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911023) (lf 127550328717380) (lf 16040911023) (lf 16040911023))) (node (node (lf 1663115) (lf 1026940568519524363) (lf 1663115) (lf 1663115)) (node (lf 1417261) (lf 8265123246295321624660) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 738667310608580620) (lf 6107603027) (lf 6107603027)) (lf 17249018049)) (node (node (lf 1812127763) (lf 8265096191712208519192) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 1103472078591655956) (lf 1466531) (lf 1466531)) (node (lf 6241820749) (lf 747680007421476886) (lf 6241820749) (lf 6241820749)) (lf 3309867)) (node (node (lf 50031738740763) (lf 102266124582956) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691389105) (lf 134702925660222) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307766132963) (lf 765702102512386084) (lf 130307766132963) (lf 130307766132963)) (lf 3408225))) (node (node (node (lf 872488965) (lf 123154362794036) (lf 872488965) (lf 872488965)) (node (lf 29140078338083) (lf 136351925076026) (lf 29140078338083) (lf 29140078338083)) (node (lf 121510062301387) (lf 828759097586614280) (lf 121510062301387) (lf 121510062301387)) (lf 2007251)) (node (node (lf 385041) (lf 15301959780) (lf 385041) (lf 385041)) (node (lf 792728653582860428) (lf 8412724223781565628506) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400518164) (lf 5682272796012252938260) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3260681)) (node (node (lf 10182981044251920580612) (lf 9150611964845915668504) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 12819161239) (lf 1103475377529241626) (lf 12819161239) (lf 12819161239)) (node (lf 15101321435) (lf 936831191771381782) (lf 15101321435) (lf 15101321435)) (lf 3440955)) (node (node (lf 14832378005) (lf 9150566939844758159404) (lf 14832378005) (lf 14832378005)) (node (lf 15235375299) (lf 134706147213400) (lf 15235375299) (lf 15235375299)) (node (lf 128108608643239) (lf 7674638259462424887334) (lf 128108608643239) (lf 128108608643239)) (lf 3457387))) (node (node (node (lf 738671712145571973) (lf 12483387450) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 10847144904496058220550) (lf 8265060189303468556360) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7449747535) (lf 936823494653018120) (lf 7449747535) (lf 7449747535)) (lf 13872496543863466164312)) (node (node (lf 1695883) (lf 837753097467265048) (lf 1695883) (lf 1695883)) (node (lf 11879702699) (lf 1117015860944126048) (lf 11879702699) (lf 11879702699)) (node (lf 48933972287513) (lf 8560009907512451268628) (lf 48933972287513) (lf 48933972287513)) (lf 3195157)) (node (node (lf 10671562903) (lf 102261695397928) (lf 10671562903) (lf 10671562903)) (node (lf 11585104749883086422042) (lf 1103496268921569316) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 53332287299617) (lf 909811792090808346) (lf 53332287299617) (lf 53332287299617)) (lf 3342661)) (node (node (lf 6375596055) (lf 981890277923356724) (lf 6375596055) (lf 6375596055)) (node (lf 12027736546106338197510) (lf 666607516339306504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 57731139051561) (lf 91265371258918) (lf 57731139051561) (lf 57731139051561)) (lf 3391869))) (node (node (node (lf 79791760605869320014209030) (lf 1035940073810214988) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128457) (lf 8043735291414593568844) (lf 57727649128457) (lf 57727649128457)) (node (lf 12396576851988690042896) (lf 6272559594774731063308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 2105565)) (node (node (lf 3288604689) (lf 8264979098121896673304) (lf 3288604689) (lf 3288604689)) (node (lf 91880723694654925561987088) (lf 1103475376321282056) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 104576584825607806998102042) (lf 7674755343157132083220) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3211553)) (node (node (lf 10330573015638421454856) (lf 1026943867054456872) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 12953575583) (lf 1103509463463952426) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 855771894828744736) (lf 1859683) (lf 1859683)) (lf 3424597)) (node (node (lf 10625756967207516225552) (lf 1008926169741606964) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 57729259970569) (lf 6125039683181291503624) (lf 57729259970569) (lf 57729259970569)) (node (lf 109412288167125515646877738) (lf 936845484885590064) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 981868287690473483)))) (node (node (node (node (lf 1335429) (lf 1138728) (lf 1335429) (lf 1335429)) (node (lf 11208532131) (lf 954865382698156090) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 6494001586253917896712) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007735) (lf 127550328864836) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 14630469643) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 9150566961834990714964) (lf 59926403964965) (lf 59926403964965)) (node (lf 14295916691) (lf 7453250294686092181516) (lf 14295916691) (lf 14295916691)) (lf 3195139)) (node (node (lf 14161191059) (lf 116558433779736) (lf 14161191059) (lf 14161191059)) (node (lf 1387172460461703204) (lf 134700107071508) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1810651) (lf 792716003695263766) (lf 1810651) (lf 1810651)) (lf 3522861)) (node (node (lf 14698143899) (lf 7822338316140471222316) (lf 14698143899) (lf 14698143899)) (node (lf 141300197695665) (lf 16442392644) (lf 141300197695665) (lf 141300197695665)) (node (lf 9003074085041039229092) (lf 7453277329477995986980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 425995) (lf 1409392645) (lf 1409392645)) (node (lf 55528894341157) (lf 116561118134336) (lf 55528894341157) (lf 55528894341157)) (node (lf 121510062301325) (lf 7674638242969750470664) (lf 121510062301325) (lf 121510062301325)) (lf 1728691)) (node (node (lf 647179) (lf 15436144742) (lf 647179) (lf 647179)) (node (lf 1062946280693858444) (lf 8486529214475047567450) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1098999269653364884) (lf 6493929535256949604372) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195149)) (node (node (lf 10268876933) (lf 136349643374616) (lf 10268876933) (lf 10268876933)) (node (lf 104465954029718) (lf 792721503602212896) (lf 104465954029718) (lf 104465954029718)) (node (lf 15101321423) (lf 6272640667264605274138) (lf 15101321423) (lf 15101321423)) (lf 3244351)) (node (node (lf 120957017735308) (lf 123156845821996) (lf 120957017735308) (lf 120957017735308)) (node (lf 46734412128323) (lf 6124949611188743929864) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071984270166999206) (lf 101166210383910) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3482023))) (node (node (node (lf 319495) (lf 12885426187) (lf 319495) (lf 319495)) (node (lf 15503515811) (lf 116561655005256) (lf 15503515811) (lf 15503515811)) (node (lf 6375989319) (lf 74772696842248) (lf 6375989319) (lf 6375989319)) (lf 140754200461544)) (node (node (lf 1433759) (lf 774702702281457688) (lf 1433759) (lf 1433759)) (node (lf 11745452199) (lf 136354743648356) (lf 11745452199) (lf 11745452199)) (node (lf 66526963769369) (lf 6494001592850987663380) (lf 66526963769369) (lf 66526963769369)) (lf 3211543)) (node (node (lf 1253401) (lf 1026930672914726952) (lf 1253401) (lf 1253401)) (node (lf 104466155454634) (lf 101166210785318) (lf 104466155454634) (lf 104466155454634)) (node (lf 12986944727638820388896) (lf 738678304516898848) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3260743)) (node (node (lf 12819112095) (lf 954875276826345524) (lf 12819112095) (lf 12819112095)) (node (lf 57729259987013) (lf 6124994647185017716744) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108608659657) (lf 7453277332776530870314) (lf 128108608659657) (lf 128108608659657)) (lf 3506557))) (node (node (node (lf 7379382255801213173892) (lf 13691347020) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58826892337187) (lf 9150539935839179931724) (lf 58826892337187) (lf 58826892337187)) (node (lf 123709085573321) (lf 666609715228344332) (lf 123709085573321) (lf 123709085573321)) (lf 140753864851676)) (node (node (lf 10805715085) (lf 8043645190834743672856) (lf 10805715085) (lf 10805715085)) (node (lf 106114751783085) (lf 134699301765128) (lf 106114751783085) (lf 106114751783085)) (node (lf 120410684874907) (lf 828750302432985110) (lf 120410684874907) (lf 120410684874907)) (lf 3195173)) (node (node (lf 88520954929289) (lf 15301640232) (lf 88520954929289) (lf 88520954929289)) (node (lf 12819325103) (lf 134701986119728) (lf 12819325103) (lf 12819325103)) (node (lf 15504023779) (lf 909815090625691680) (lf 15504023779) (lf 15504023779)) (lf 3178841)) (node (node (lf 15100813471) (lf 1035951066443415604) (lf 15100813471) (lf 15100813471)) (node (lf 57730333745161) (lf 720650711867850760) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315742765) (lf 8781695110963702595632) (lf 7315742765) (lf 7315742765)) (lf 83569997447179))))) (node (node (node (node (node (lf 548869) (lf 94567328481320) (lf 548869) (lf 548869)) (node (lf 15100813465) (lf 15301640244) (lf 15100813465) (lf 15100813465)) (node (lf 15570903176) (lf 6493992579054663139336) (lf 15570903176) (lf 15570903176)) (node (lf 15906676909) (lf 130854232637510) (lf 15906676909) (lf 15906676909))) (node (node (lf 106507) (lf 1026937269984591883) (lf 106507) (lf 106507)) (node (lf 102815948431523) (lf 123158993305676) (lf 102815948431523) (lf 102815948431523)) (node (lf 1008921229322191048) (lf 8191020978444014092300) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 17181819070)) (node (node (lf 14026940553) (lf 8412616101106624823320) (lf 14026940553) (lf 14026940553)) (node (lf 864788446912544912) (lf 1103463281961631756) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 999919527894007962) (lf 8560009908611962896406) (lf 999919527894007962) (lf 999919527894007962)) (lf 3227943)) (node (node (lf 101715094446217) (lf 918828887084269612) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564847) (lf 1103512762401538096) (lf 1564847) (lf 1564847)) (node (lf 1035953273856082082) (lf 6494001601647080685604) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3391835))) (node (node (node (lf 1204363) (lf 11543085067) (lf 1204363) (lf 1204363)) (node (lf 12013854883) (lf 123157785346106) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 747672310840082440) (lf 1679437) (lf 1679437)) (node (lf 1007699) (lf 1044946171204403274) (lf 1007699) (lf 1007699))) (node (node (lf 112711552868493) (lf 15033524320) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292621) (lf 1026937270387376212) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569875) (lf 8560081960708442816524) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 8412724187497681911832) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416606375) (lf 1103473178237517846) (lf 12416606375) (lf 12416606375)) (node (lf 1810645) (lf 8560145016600784257046) (lf 1810645) (lf 1810645)) (lf 3375413)) (node (node (lf 10805797013) (lf 8486457131592242069548) (lf 10805797013) (lf 10805797013)) (node (lf 1153027620231053472) (lf 134705744511046) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 61029942616135) (lf 936838887815807012) (lf 61029942616135) (lf 61029942616135)) (lf 3539301))) (node (node (node (lf 4630814725) (lf 981886979388424203) (lf 4630814725) (lf 4630814725)) (node (lf 125355869642914) (lf 9150593972437638709312) (lf 125355869642914) (lf 125355869642914)) (node (lf 8707854109071898132620) (lf 101164197134344) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 958517)) (node (node (lf 1187979) (lf 1138794) (lf 1187979) (lf 1187979)) (node (lf 7449485359) (lf 1117012562409242714) (lf 7449485359) (lf 7449485359)) (node (lf 1720470) (lf 6493947549655459119124) (lf 1720470) (lf 1720470)) (lf 3162383)) (node (node (lf 10256524826167014998022) (lf 1026915279751708712) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 136902151184537) (lf 1103473179177041956) (lf 136902151184537) (lf 136902151184537)) (node (lf 14967070879) (lf 765696603612069914) (lf 14967070879) (lf 14967070879)) (lf 3408193)) (node (node (lf 2214846487) (lf 1116987273641803820) (lf 2214846487) (lf 2214846487)) (node (lf 97926090784102505085681668) (lf 5534689829625983565832) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500755045) (lf 999900283486847014) (lf 66527500755045) (lf 66527500755045)) (lf 3449251))) (node (node (node (lf 1122313) (lf 13422878792) (lf 1122313) (lf 1122313)) (node (lf 57727112241189) (lf 9150593976835685220424) (lf 57727112241189) (lf 57727112241189)) (node (lf 16040730831) (lf 1044909887320686600) (lf 16040730831) (lf 16040730831)) (lf 1007707)) (node (node (lf 1140957193) (lf 94568200896536) (lf 1140957193) (lf 1140957193)) (node (lf 16040583343) (lf 1103458883646619656) (lf 16040583343) (lf 16040583343)) (node (lf 51133398212635) (lf 7010555462912068419604) (lf 51133398212635) (lf 51133398212635)) (lf 3490073)) (node (node (lf 48930482233367) (lf 1117004865827602472) (lf 48930482233367) (lf 48930482233367)) (node (lf 1564735) (lf 134701315047462) (lf 1564735) (lf 1564735)) (node (lf 141302345375905) (lf 747685504979615776) (lf 141302345375905) (lf 141302345375905)) (lf 3342667)) (node (node (lf 12819095703) (lf 981901273039798324) (lf 12819095703) (lf 12819095703)) (node (lf 57730333745223) (lf 675614716802023432) (lf 57730333745223) (lf 57730333745223)) (node (lf 136355080093896) (lf 101166881472560) (lf 136355080093896) (lf 136355080093896)) (lf 112159246352395)))) (node (node (node (node (lf 286739) (lf 116557292929064) (lf 286739) (lf 286739)) (node (lf 123705863905425) (lf 16643981364) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979623499) (lf 7453223270889304653832) (lf 58829979623499) (lf 58829979623499)) (node (lf 13503516619794991923246) (lf 114354578571332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1155211) (lf 14228217940) (lf 1155211) (lf 1155211)) (node (lf 837765199746654346) (lf 13691076684) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1008921229322158224) (lf 7453178237092054122508) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2105569)) (node (node (lf 7674638256168252833928) (lf 8412634115505134338072) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3959857203) (lf 134702523580428) (lf 3959857203) (lf 3959857203)) (node (lf 6241869901) (lf 6494001593950499291158) (lf 6241869901) (lf 6241869901)) (lf 3424553)) (node (node (lf 828746454143238280) (lf 11543150636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 175926223028272) (lf 16443179096) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 747687704002871332) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3162463))) (node (node (node (lf 1597603) (lf 116557292929076) (lf 1597603) (lf 1597603)) (node (lf 8338730055520019054755) (lf 126456320278586) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132727140421) (lf 828755799051681800) (lf 51132727140421) (lf 51132727140421)) (lf 679987)) (node (node (lf 7527046280383705464964) (lf 125353654567012) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 130304007577765) (lf 14227947604) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632852) (lf 76971720081420) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3178761)) (node (node (lf 46732801155093) (lf 9150593950447406153752) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416508055) (lf 134700241305622) (lf 12416508055) (lf 12416508055)) (node (lf 1576312652513787934) (lf 936831191234428950) (lf 1576312652513787934) (lf 1576312652513787934)) (lf 3522869)) (node (node (lf 14832328853) (lf 8265123224305089069100) (lf 14832328853) (lf 14832328853)) (node (lf 5033730115) (lf 1103509466014089296) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 828755801064947750) (lf 61029808136231) (lf 61029808136231)) (lf 3359083))) (node (node (node (lf 10000375941) (lf 102263910383674) (lf 10000375941) (lf 10000375941)) (node (lf 1368103) (lf 1116998268758081600) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 855758701897170952) (lf 5436465227) (lf 5436465227)) (lf 8121147495)) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 4228243495) (lf 9150612004428334268512) (lf 4228243495) (lf 4228243495)) (node (lf 66526963769429) (lf 720657308937617428) (lf 66526963769429) (lf 66526963769429)) (lf 3293455)) (node (node (lf 1252017190627065862) (lf 426024) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 32439015923739) (lf 134702523777060) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332690018385) (lf 792718201376342042) (lf 53332690018385) (lf 53332690018385)) (lf 3178821)) (node (node (lf 4228112411) (lf 1008908577555300404) (lf 4228112411) (lf 4228112411)) (node (lf 98531217785703672605851654) (lf 6493920521460625080328) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66527500754985) (lf 936839987327434790) (lf 66527500754985) (lf 66527500754985)) (lf 3187075))) (node (node (node (lf 79791760533807327459983364) (lf 981896874993221643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786647049) (lf 126457259802696) (lf 26940786647049) (lf 26940786647049)) (node (lf 1712209) (lf 5903624713299868942348) (lf 1712209) (lf 1712209)) (lf 1711434936395595868)) (node (node (lf 2214731785) (lf 1026904284635496472) (lf 2214731785) (lf 2214731785)) (node (lf 35737416605737) (lf 1103469878763061256) (lf 35737416605737) (lf 35737416605737)) (node (lf 104576584825608357357961242) (lf 936830091722784788) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3277083)) (node (node (lf 48929945329673) (lf 1117009263874179112) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575611) (lf 1103478677137915946) (lf 12953575611) (lf 12953575611)) (node (lf 9445746397716005126304) (lf 792721501253402656) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3260753)) (node (node (lf 53330676293657) (lf 116555346772020) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 6493947543058389352456) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288176133265261609034) (lf 96761721421872) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 918817895927611416)))) (node (node (node (node (lf 1106053) (lf 9329000488) (lf 1106053) (lf 1106053)) (node (lf 2885984291) (lf 918836585679126586) (lf 2885984291) (lf 2885984291)) (node (lf 99740291233317385788735498) (lf 8560027915313891016712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407076245678) (lf 111056580591684) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1155085) (lf 1035947770391609434) (lf 1155085) (lf 1155085)) (node (lf 26941055131685) (lf 8412697198885266473044) (lf 26941055131685) (lf 26941055131685)) (node (lf 1745107) (lf 8560027917512914272268) (lf 1745107) (lf 1745107)) (lf 17248821441)) (node (node (lf 10134659219) (lf 8412670144302153367576) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 1103473178103300116) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 6494019608349008805910) (lf 15101305051) (lf 15101305051)) (lf 3326251)) (node (node (lf 10404224882845061103626) (lf 105564659515436) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 106115691389089) (lf 134702925807678) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425509) (lf 8560054952304818077732) (lf 128108474425509) (lf 128108474425509)) (lf 3490145))) (node (node (node (lf 1409359877) (lf 125351036878859) (lf 1409359877) (lf 1409359877)) (node (lf 29140078370853) (lf 109964048269376) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306155323595) (lf 792708305771692040) (lf 130306155323595) (lf 130306155323595)) (lf 2007219)) (node (node (lf 647185) (lf 1117018060974129252) (lf 647185) (lf 647185)) (node (lf 1062946280693907620) (lf 1008926170412744794) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 134155184283858) (lf 5903633724897170210836) (lf 134155184283858) (lf 134155184283858)) (lf 3293449)) (node (node (lf 83418980840614172431630340) (lf 126454038577176) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104465954128038) (lf 1103472079396962336) (lf 104465954128038) (lf 104465954128038)) (node (lf 15101321423) (lf 1044917583902081046) (lf 15101321423) (lf 15101321423)) (lf 3506491)) (node (node (lf 14832377997) (lf 8412724198492798189612) (lf 14832377997) (lf 14832377997)) (node (lf 124258908455107) (lf 1103509466953613406) (lf 124258908455107) (lf 124258908455107)) (node (lf 131407277777063) (lf 792724799788285990) (lf 131407277777063) (lf 131407277777063)) (lf 3244399))) (node (node (node (lf 1105927) (lf 1116994971498381370) (lf 1105927) (lf 1105927)) (node (lf 10847144907794660253702) (lf 112163608428616) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 5302214727) (lf 74772696825864) (lf 5302214727) (lf 5302214727)) (lf 1693419988264583272)) (node (node (lf 1302663) (lf 1026904284635398168) (lf 1302663) (lf 1302663)) (node (lf 11879702695) (lf 136354475212896) (lf 11879702695) (lf 11879702695)) (node (lf 66526426865689) (lf 6125057704176870785044) (lf 66526426865689) (lf 66526426865689)) (lf 3227925)) (node (node (lf 1253527) (lf 12482723880) (lf 1253527) (lf 1253527)) (node (lf 105015911276699) (lf 134701180977188) (lf 105015911276699) (lf 105015911276699)) (node (lf 12986944728738600517664) (lf 936833390257684506) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3162439)) (node (node (lf 6375858207) (lf 12885426228) (lf 6375858207) (lf 6375858207)) (node (lf 1646665) (lf 666607517547266056) (lf 1646665) (lf 1646665)) (node (lf 66527500509225) (lf 936839987864404006) (lf 66527500509225) (lf 66527500509225)) (lf 3416479))) (node (node (node (lf 110511187370117) (lf 112159515033676) (lf 110511187370117) (lf 110511187370117)) (node (lf 10920940892388331929636) (lf 8265096220299510841420) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 12396644407632502259728) (lf 6493920523659648335884) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2007277)) (node (node (lf 5436088337) (lf 837753100688637976) (lf 5436088337) (lf 5436088337)) (node (lf 11215841098488869093392) (lf 1103478674856214536) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122610245066955) (lf 8781695095570539806740) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 88520954929301) (lf 15033172008) (lf 88520954929301) (lf 88520954929301)) (node (lf 1581247) (lf 101166881873968) (lf 1581247) (lf 1581247)) (node (lf 6913040483) (lf 87965628399648) (lf 6913040483) (lf 6913040483)) (lf 3473749)) (node (node (lf 87046201075363972919787536) (lf 119853881704500) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 57730333810761) (lf 6493974564656153624584) (lf 57730333810761) (lf 57730333810761)) (node (lf 1941613) (lf 96762929397808) (lf 1941613) (lf 1941613)) (lf 1008889888475185176)))) (node (node (node (node (lf 1597573) (lf 954857684640038923) (lf 1597573) (lf 1597573)) (node (lf 11476967587) (lf 116560715481146) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 828753600028393480) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 974947) (lf 114355115524166) (lf 974947) (lf 974947))) (node (node (lf 9887797121270329483274) (lf 14630871130) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 26941055082509) (lf 8412724220483030745172) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794259) (lf 765688908372852748) (lf 1794259) (lf 1794259)) (lf 3227907)) (node (node (lf 10403111059) (lf 9150539907251877609496) (lf 10403111059) (lf 10403111059)) (node (lf 1387172460461703188) (lf 134700107235348) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 15101305045) (lf 8560081966206000955414) (lf 15101305045) (lf 15101305045)) (lf 3178801)) (node (node (lf 12550627475) (lf 8265060173910305767468) (lf 12550627475) (lf 12550627475)) (node (lf 141300197630113) (lf 134705744511044) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867797004452) (lf 792723700276658212) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 1138740) (lf 2483134469) (lf 2483134469)) (node (lf 88255274378863047984037892) (lf 981890278997311552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323533) (lf 792708307113869320) (lf 130306155323533) (lf 130306155323533)) (lf 134155586912434)) (node (node (lf 385055) (lf 15435874315) (lf 385055) (lf 385055)) (node (lf 1433647) (lf 1026940568922259546) (lf 1433647) (lf 1433647)) (node (lf 134155184283796) (lf 828744804740546580) (lf 134155184283796) (lf 134155184283796)) (lf 3244301)) (node (node (lf 14295441557) (lf 837764092583575592) (lf 14295441557) (lf 14295441557)) (node (lf 104465551376534) (lf 134702523744288) (lf 104465551376534) (lf 104465551376534)) (node (lf 15101321375) (lf 828753601236353050) (lf 15101321375) (lf 15101321375)) (lf 3277119)) (node (node (lf 120956615032972) (lf 9150593961442522431532) (lf 120956615032972) (lf 120956615032972)) (node (lf 46734412161093) (lf 630578719186059272) (lf 46734412161093) (lf 46734412161093)) (node (lf 127558852821158) (lf 101166210400294) (lf 127558852821158) (lf 127558852821158)) (lf 3359091))) (node (node (node (lf 581639) (lf 1116998270033264704) (lf 581639) (lf 581639)) (node (lf 15503581351) (lf 9150539933640156676168) (lf 15503581351) (lf 15503581351)) (node (lf 7449731143) (lf 1044909887320539144) (lf 7449731143) (lf 7449731143)) (lf 140754200461496)) (node (node (lf 1695903) (lf 7084324427007554584600) (lf 1695903) (lf 1695903)) (node (lf 12819226795) (lf 15435907174) (lf 12819226795) (lf 12819226795)) (node (lf 66526426767385) (lf 828753600833699860) (lf 66526426767385) (lf 66526426767385)) (lf 3227927)) (node (node (lf 18143619768341) (lf 1035937872303685672) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466155454618) (lf 134702523793446) (lf 104466155454618) (lf 104466155454618)) (node (lf 123710025212113) (lf 738678305724858400) (lf 123710025212113) (lf 123710025212113)) (lf 3293511)) (node (node (lf 14966595743) (lf 1008918473160097844) (lf 14966595743) (lf 14966595743)) (node (lf 40136939708425) (lf 6493929528659879837704) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835915977) (lf 792726998811541546) (lf 136904835915977) (lf 136904835915977)) (lf 3539325))) (node (node (node (lf 900799099506311300) (lf 1117004866834595916) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 58827831877675) (lf 8265123241897275113548) (lf 58827831877675) (lf 58827831877675)) (node (lf 123709085556937) (lf 666609715362562060) (lf 123709085556937) (lf 123709085556937)) (lf 17248936159)) (node (node (lf 11879456909) (lf 105563317338136) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 134699301781512) (lf 106114751766673) (lf 106114751766673)) (node (lf 999920078253867210) (lf 720658408315027478) (lf 999920078253867210) (lf 999920078253867210)) (lf 3227941)) (node (node (lf 101715631349911) (lf 1117018059967332392) (lf 101715631349911) (lf 101715631349911)) (node (lf 12819325087) (lf 134701986136112) (lf 12819325087) (lf 12819325087)) (node (lf 15369789635) (lf 936836688792567840) (lf 15369789635) (lf 15369789635)) (lf 3227993)) (node (node (lf 106113677910169) (lf 123152416636980) (lf 106113677910169) (lf 106113677910169)) (node (lf 128107132035209) (lf 7674566185375712411656) (lf 128107132035209) (lf 128107132035209)) (node (lf 7315693645) (lf 12348604484) (lf 7315693645) (lf 7315693645)) (lf 10201653272))))))
set_option maxRecDepth 524288 in
private def p27600 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e0248e5a9ecb1b340624eed83023bb27b1c04d1cb53d860868f5f88ca038a381c703013901ee0bc807a9ebb0b6c1844eab80b2031402c8eaa8eb70e340f846cb818a1b2c3e0875b1e6d3d6e75986ae9eb3016404686a5089d3d5e213848a9eab0ec420b4e9785923a5a7a9c17103e53d460868f4c9e9f1d643b2c7d10ec93d3604982d501c5108604a84209e97038c04781bc8d8f031436386cb0f9e1f04357875b00de001c1e64425812a10923abc7570f9e1da423b4f4980ca0b5c0714f479dce07da774c1cf01123ba27a2c0cf1e8703841824ed5818a1b2c3e0875b1da93d0601a809c8d9f03143678f3f8f261eec3084f3b819e0c22798c0f108ae3cc2227c44f00b20ec479d4f3d80b23cee1f283ce9e6b3cd40624f398ed211d279bc05907ca0f4a79ac6cb0d6601c2368c6d10189052602c816502913cce06580dd0609105e2f684169c93154c7244f3184ea0fac350c0590d413cbe0ed81df09953aa60b28ea89e5b1b1c0624e999d32094a795c367067d3ca602c8265007201b275dc05900de3aec3574f2782ca03bc13482c30e153c9602c803b07ea01ba17dc38d05f53c8e2a984769d4f070c06580dd06d60e2c184470b80b23b4c3c9870b04a2003c0028ea69da7016435b86e31da53c8602c816502991cfe3dc873e9e3f032c06e83089e3b0a5418047158f261c5275ac0931d691d4e3e087529e37087c15c47618e861d8278cc39506111c0e38180c49e2f01441548f15843e0912364c6c90189392606284771c921b1a789c395067d3c4635986be9e1f04540a34281869a0a02388c08b050109de13b87110f913c3608c81c09d0b0bbc1c9470f9d0a1c3a785c10907363c0a399c7d70e653aa602c80ef038e3aa2784c179098d3c1e08483089e0b1c543c986c29e070b5c1844f018f8a1d2277fc051037d3bf632b8efb8cde1f0c3eb87d49d5307c475486f69df31cb4388c7bd0e211966320849509ae143432c46ab8d561de23c3c7d70f0d1f163e387c49def1b3c06247738fae1dca398c647061e0c7a356c6ad0e613bd610683a69de70c3c18e46d58daa1f443584ef1820605f403d4eef88ce038a776c0fb00f53bae10d85af04b11c1e3e087069dd304547654ee78dee1ace3e086b28f7f017413487be9dcb016c0a44ee382ca07c2765c05b1d953b863f087309c7f191c18e87290cad1efe01b806c8d7b1f4435e471f8e3e0bda318c6310cde38fc3df47138fa21c4a76bc20d07513b2602e8ed68e071b1c3e786ba8d4f012402581be8d4b1d8406286a70da11a6e381870b0d361a94357875f1d913b7e36580c48d43031436386cb0d361a84357875b1d933b240384edd818a0f3c3658edb8f821d6a76cc70b0f261d7a76bc21b04a53b562d783b107a93b4e0368003028d395e0268e568e43026417a86bd0fa21c82768c0951d9f118c0714ecd9d9a031236fc7c10dbd3b3636f87c10d953b2e06286cb0d421b7c0a742f985f21c9635287249d93001c1e746db8f9e1b6a763c23b131d3abe02d8eae9d8b057403d4ec380da3a560628e950d5d1bbe3dc86ee9d8306042634ea39d461c0a75fc1cd028d3af62ee82489d771a6c36d81489d731f3c3814eb780c201ea375c7d10dd53ad610f82929d671f3c3ab4eb1818a1b2c350875b07993abe08a8ead818a3aae3658ea98d421b7c0a446e18dc21ee43844ea7828e01b4752c6db1d471f3c3574ea18dea3a7e3e886d4849b024c1264e61812a398274ec6a50e151ec63eb87b09d3703fc1824e998e16031435286ce849b0b7c1474247848e007412641a58122069274bc21b04a1069608f81a48e3f031438f8e958f9e1b1a040c06101013a4e00f802f04891f4e3e9866e9d2302440d24e8f8682055c18a83389d1b193429284b69d073a0c3984229844e08a431f4e758a5239d22efc6490bbe197232cc4af0ef21964355c6ab0f953a2e0ab833a9d0f029422547298f861aa63eb8728871f1f143548749071d156633785591d0e1f5232fc6490d2a0d0c32f4745844200c2356c6ad0e893a260f783909d0f1f5c3ca44b98c9a125c293813f09713a1635487489d071f843934e63863e1cae3378e630e553a0632086588eeb1f1c3ba46e78d561b9a3c2c7e10f0939fe1af836106320a3273ec7c70e5539ee015802d0b0d39e629480a5041606f273bc22d05c20a3273ac209014a06f2248c2dd0519121e24380cf092139ce1af83630126087c16f828c9ce30184082807a9cdf39bc63183e318b939be1fb8c6507ce316a39dc7cf0e7539b6348867c87ef0fdc1f08c5e9cd71d74734c7b90dc1399e32185931ccb19bc3d08e638f8e1f62110c221044618fa730c4690849397e23680e29cbb18e426246638d2a198a72dc10300c2062403d478f8f9e1e3a72cc5210895395e03083ff00fd3956304867c9ca7192432f4e518ac611942474e4f80c2041403f4e4d8212392e1cd83089c931f3c3b445658ace159433e4e478ac2157c33e4e458cde0e3c3ea87d70e8d390e294867c9c83143c333840f0bf613b433787851c7f1f843e94e3d85c20a3a2f9c6670bf6103c2f94e3b8c82195c2c78e398f861e7e3eb879e9c6f0a84337871b0f7a1f6a71ac6090a4219f2719c6670a1e103c2794e318a1613ba717c47d090a038a716c6410bae136432d449b893612740184e2b8bfa260a32ac6410ca9) (q (ReplayFast.packedGroup 6 0x41063118e80a07f068c81ec49f0a0140a628690289e033c041c8420b841607f4071503b8f5e1f6281cc367072140de337861d1d0140d63e9830f1dc20d52819cefb0ca940c61878354a05f087c146502b811a022c815502d9df63a02815c5790be940a624a84f2a04f01743af8edb1d3a3b7c0058252a04b023422d8762a047023c07e80e29e97006c1224e758a5239d47a54e599cb21082810c0530491407e1e7901d9eb601c27afc1df02163d7a80dc64b0491406601d80f104ea0fd403850178a46070280ac03b07be0f3c809cf5b00dd40468078df707e637ba807c3df07d237ca806c2db08ce185a2a0c5412017127c27f45718c1211222b5c5710cea15aa7dec0991f7a07ca804c1d31dc9401e24f85170a6213fa802c0ed008210c404e500383b60e641085001821a0c127ffc5270cf93ff629c85689ff71d841e64ff985b20e547f64ff7836e3fdc1cf867c9fef1594184830b01c202b42464ff58286149c0de4ff3892e12da7c3c2b11f0d3fc602482ad015e14a40dd4fef8a9a123a7c7c2151f1e3ca27f6c10d06113fae22987629fd3018c0f380e29fcf0b6c3434fe58ac608427f1c68f0a721a227f0c03507de10c47efc06f1fbb3c4404d4f9780963e5a7edc1811ce13f6616d83009faf0b6c1824f6d80c63db27eac3991fa70b647834fd1859a3b7a7e7c6910d0d3f36292867c9f970d340e781969f930c4c1b14fc785b207ac7b04fc583d6397a7e1c4971d193f062aa84729f7f0eb41e64f7d83ce018c7be4fbd8d7a1bd27ddc25300260f3a7dcc3310c7d397e1738e5e9f6f1b5c35f4fb5861e0d427d9cef31d060d427d8c43101353ebe0b68cb29f5b3ae474b4fab8aaa07ca00acee51cd200527d4c2b30cf93e9e36f8ebe9f4b07b40c5414982921aba7d1c7630da21abc3b08071000e0f327d0c2531f3f1c343b083d09e731d8c79c4f9d8b1608fa7cdc4a902693e6674e82509f2f061c75b4f959dd61b4a7c9c02304890d3e1a786309f231acc0384f8f8d5e3ae41284f8d809a3ada7c5c3ad079d3e262548a3c9f0f10fc0574f858f0a13b27c1c6db1d7d3d6608e863e82931b6c0a44f558dbe3b927a0c06d1e7b3a9475f4f318d1a394a796c68f0a721a12793c06d1e471abc775c6db1dc93ba608181831d33012c75b472181d600fc14f87209cdf059475f4e319db20f3a390c0870e411c0e04387028fc3017474c47df811a3cc23eec4571eb11a6e02f869a8503022c14047d788a63c8a17dc2c505f5105e04684168fab02347aa47d1859e3ba23e7c05f1dd51f1e2e28e6e828f071c0a34149838e05223e0c1c71e4d1ef62288f3c8f77021c7a047b980a609121fbc3f907ed01c602c807080db0164036407380b201ca037c05900dd01d602c80748beb19942fa45f18cca17c22f7c6650bdd13d633384f489e3199c27844ed8cce13b22c8c6430b21065e044819684a30174128409d810e0272050c08701410a0e0458282833302240cc43d180be0f421e7c05f079d02660438098882b023420a43cd80be0f321eac05f07a90f4e02f83d284ab017412a425980ba0962129c05d04a5095e02e8256829f016c0a7414b80b6052a0a6c05b0299104e04684128137021c04d409f810e027a190c64706410c7e323831e8647191c19144b18c8a12c225ac645096912ce32284b2895f1914257431d8c8e0c7232bc6410cad0d46334835089e7199c27944ef8cce13ba3dac6671c610d56334835486a719a41a9465b8c82196a256c6450959164e32185928b1b190c2c6458f8c86163a03dc06300f51e863e387a08f331f5c3ea47198fae1c6234fc7c10d3d1dfe3e0877e8dff1f0437f46d78f821b5a3b1c7cf1e591a663e786988e9b1f3c3b1474b8e9a1d2a39cc74d0e711cbe3a6872e8e3b1d3438e47978f321e5a3c5c7990f151de63cc87788f5f1ef43da47a98f7a1ea23d1c7bd0f451eb63f087ae8e871d0c3d647838e861e0a3b8c7430ee11d563a187548f271e4c3dd47ab8f261eaa380c7930e011e463dc87908f031ee43c046f98f721be234ec7d10d391d463e887508dfb1f4437e466f8fbe19ba3edc7dd0cdd1f563ea866e8fb31f6c33746a38fb219ba00ac6a300291a7e34f80148d3b1a7400a46998d32005274bc05d1d2d3afe08a805b1d7d3e0607d80491d6d3bce3238ef29de301847784e77812639da248c0930921198e32486629ca3042c728441d812a1072057c08f015d1676325859c883f025420f4423812a108a130c06504c10a4e04982928517024c145428d81260a32147c093051d0a4604982908cbb192432e407d80c201f2041c0610105166e325859a8b47192c2d1459f8c96167a2d0c64b0b4112fe32684be8977193425d44b78c9a12da25ec64d097901fe030807e8cc319243304e4f809a393a72bc1071cad3dfe347867c9efb0b9c7774f7b80c601247784f798e5a1c6e3de871a8f7f03c43df4f77858a03d41c682f49ddb01240318eec9c6b1a5c71a4ec5809203ec0308ec49e1f073c02e8f0e9da73b4c3a0c7930e811d9e3a187669ce30134738407b809601ea374c7cf0dd13dd604380eb053e00fc04c41478222057c0a34f7385763dc607f83089edf02440f28f609edb076c0714f6b843a09227b4c151024d1b360ab84c6818b031436687b90f2214b271ec0931c7913ae030804d00fd139e27584e70c61) (ReplayFast.packedGroup 6 0x18c0308c271a2a05946b3515986a2050a67ec0db019233f2684c06500c601846848bdd02de32ea684c06500c205a40b18bcc90cb01940318061180605a4684435180c60d42430c86109aa134443248619106136c430480f902213444074cfd8bc2123a665c49f098d2f860af8be0997f332c0b2816b197d332e665816119f9455e40881ef101531061318c408497005c01186050c12092a8aac51d034606ea42cc8650fda07bc42c5153822242028a8c0d901920c2266ac51d0cf93326032806119aa33241368bc8a29f0194031838106260cfa8a6c26904ca36628a5c6070b4545260329112a28f036c064848ea28b3a940a6514385861f8234dc69b04a54506149913f86260d7a89ec51d038144ee1d683db079944e610a912f85a2094a885c1431f23149c25b4f01879e030c129471588e63e443b64711809203ec03e46f189f23a42377c5431d211b061a682990d82065c001800f0e211b0637886ef0e2a1b04140800501311c4616087109cb312841da863e945f0b2412c485183a6053a2a0c51b083215022b7c0fb00fd120e0f78f010cb508b632786410d1e3f8c796853905ce08b472c9133224e28bc42a8851143e184c1c480e3146221e450a84d322162864241820b0add442e310861d0a2a17ec885512787023f8a72cc5090a42145c1c0860d143228948978a3090f315a484c8e2e845b193c1168adf045a3f8c79682e70c26230c46385390d1e148c105856c845b148c79685390d1e08b42338568845b3f8c1c486230c8218741b39127045a44d479682e70c1a14e434786171cb221e40478829113e44bc2b8887c90f31a3c7f185391e5a0b9c89a8389224e44e42b48fe31e5a0b9c320860d10f2038c29c868f1137042c2b6487990f244bc44d51398ad2120c84c80e29cb302542128421004a160c25084cb01c60cc4241863f0ade19dc8118e58a26b3cb428b90c12269449e7968fe30a72193c2849133224e14d629a8f2d226b401c2359134a26f11ac1da841ea26b3f8c79682e70a721a3c8629099041544ce29c84970985449e173868f2266143c2868a7b111e222c55683890c26082c893848301c544ce173868f1586226c54d889f0712184c28a80e31506120c898c20b224d44be30e861f081e17ec3d7c7d90f5e17ba3c4c7af0f1144b603282610052038a830c4970c7d1dde34b867c8b23012c04044b187861ddc258862b0c5e1644396831e8eef1ddc3bd87a30e5e4182895c3c3225315e42c650eb8c42188c87551278a4615ba892c37721bd448e24f84caa2430774843511f8cf606f40dd804f015d44362be910ca23b182405682b8a237191c87c5119983e36f488bc3df1b7d445634a865ca22715f42df51118d4639f418e510f811e024410281b8a21b17742cd46318aee190c318510b877e4172884d0890aad441e23f8572a20b1de42565103811e009c00c8091028606fa223c529088d21de3018876a2031f0c3548730a1ff0c7c39787cd1d01208e2fd8822a1fb023c04982b9056a181c86a472d8f461cb287ac08f012243d287dc81d0ba622d287cc72b1de543de2bc858e8a6b025404885350a0543d6291820d037921de2fe887689db103c27650f389a243c624a84aea1cb0254048851921c943be28986a2a1db103c2fa50eb895e43a618f90e78e5e1dea7fac08f004e00640488ff50371439624c8504a1c70064870c0290489437e3488688a1bb0c2415a45b38b6618fa86dc7d90f46163286cc2b901a6031c18450d78afa18fa86ac01900520922869d03b0be1434604a80910a0f127c2a18506a19f19a43cc50cd918e17f441450cb8ba62072864c6690459431e45a85f9118d431629c856ca1870c3c73150c1812a024424f85049e2300d40378f110f7542fe10283a4a17b023c0488523040e06f2355c6ab095d42ee06980c70609411e82386a2a0bb41742564f2585ba08941304f239e463c9285cc2d7216d0d4624b84c6845b17f413f87d31dc20d42115c22b045a18fa77bc08b05823bda85bc21d04c142d6086848c8d33017410a8698a16704241cd8300a16316bc1e950af859e075c76f50ad82d20532855c54f0a5d42a607f82a7015d429e08490a583ba038a851c39b0605428608481df01c50a2e16a82a5043e0a2a84fc1031f1942762e88a6ea13717342e38a6aa133018c26450978af2164284ac42b085231f2809d0130799424e642816918d5424608580fd1905407680e83d2a11f13a4209471185321c42846c05302851c4604c8f050e21422e2f68414a1131e5c3ed4f9b808a3e6a843c09305be038a36ac3f309521b5403750858222045463646d58daa04d2841c1231d21420602d8eaca0ff160c31f507d8582085c14b8282a0f7117c2d383ce9d9b071c766814ca0f30ac4185c0ff015d0c0e18580cd060541de73e8748a0eb0dbc839c31306b941c629480ad038141be507906d929e174c503506b87523f1c2b950698aee163a833c6950cf9147e28f84b6a0cb178432e504fa09e12da831c10109191ece3d087b2a0c30c843168590a0bf0404057505d8ef21f6a82dc51920a941662fc902aa0af1dcc3cf858d0c5612b282ac4990979414e24b84baa0a31f643d785f4a09f18e42cd47358e6a39f4398504d82ae0ce2825c20d074941260ab84c4a08f1dd42575041a0820c7a822c1410979410e2c0857f0061))) (q (q (ReplayFast.packedGroup 6 0x132429585310ab6220e44184d91121384e01e81349c171b5c3764de3885a026a664c03d01d233226eac6390979374606d80c9087e122a6d9c0650b7d027614f809c9b531f2432d4d81a2a235ee1ce867c9af30e548a84d298e5e0c8a678c63d099531161f483db1889092e1258caf8a564262394c6570e520c7a62fc0f104d20b0c3b190810d5e000c0364c5987ce0fc46284c1b983638441fe8e1498370fcc1fa8e24980b0f7c1f583e91c391ee61f483e507d638a2125c0d919e2092c34787b907ca0f7c1f48c59180a306c7058e4d0ae5306e1eb83e507be0fa462c868f173a036c06c80c91836122a62cce1b0abe3862602ccf104961ee41ef83e9173a1a3c62983e907be0f5c06d80d9019201940318057004619f470d8d2b1ba2403c2b18d7901e20b0c6bd848b1c2e071c2138609087e115c1468caf180a378a629c3e907be302e1f28e188f73092c3dc8bd397a60fcc1fc8e0e97a7387c1f78e10977f0b2476447b98496018c6058d3119e22f4c5df85631b0205940778ba300ca37542af868f1b66008c6298f291b521ee43cd902098a7018c69885631b02071c0b280ef00ca375406c86b50df207dc1c58fed0f8237da610c2651f1d302e12583f319e22efc2b1855f0d1e0f5c06d80d90192122c6bb8b9b1816404460dce550609302e0318d2900ca1f046e64c05806a44fa5dfce2307e6384a125c06104962efc62e8c5b07da31425dfc061177e2fee63183d918ad2efe030880587c20f6c62a424b87ae036c064824b09151c0e62f83db18b1092e678909904960184581856195fe0f6c57e424b8496109c2b185610abe0f5c06c80c900c6018402b8023100a31745f38c011826315c0e380470cfa35e4304843f18c20c141468bc508ae30fc60d80e9180a1c0a402c24b0ac615842af8bbf1c8e018460680651846036406480230c1210fc182828d178230e4602826310092efe1eb80d901920194031806107b60f9c6108be317f6302c62c8215038e19f46bc86050c1210fc62985e5060a2efc04684570b4a30dc07482632285092e00b80230496406c7234c1b80ca018416182c11835301614c829f180944fe14c8702a20303640648304a1e3068c89f4e218a1a43c26bcc0db019210dc2454cf39aee0f946bc4cf19b66228a675c623063d2f565ea83f907f638925eace1f07fa38825e9c06117a62f5467983f319d52f4e5e983df07d233c25e9c06122020f6c5e9510180c22f5a80ac75d1db639a476f8fb780123b926d9c54d1b6536d62bc85f90b1d36ce6d983d701b603242478db4988318e42634c2b988230aa6dac8030ab601846da8c629d5f17a42f3857d0b4137fe167870a9b6736cc1f483df10060f5c06d80c9091e38626d9c55b1b6a200c1eb8db29b6b13642668351112136ce06d80c9091e387a6c2c525097d20d61eb9146900701846c288031069330e0b28cc29b1b018c6808161199d200e40183ef07f23614708487f859e3b32401cd8508e2156c0308d8d09b2133426d855510fe22444018bfd0a4a061425f4d8d9b0a018462e4d8b8c1202b422546a58d4a0f526c2c3e107b20f940308c5688270ec42094d6f839a3aba6b3c7c31a6b1aa418e4cfd84763bca67dd1010cb5164e11e86010b25332604d8fb7026920d641a8c4690b3004c002901e906b0f941f78dfe8fd71abc75983cc8f37181c33e455b8cbe20bc41a855b0f361fac42c8bff8d1a197242cc7ff01ae032410880d9002e008c68a826504d2458c12485e110b20c246b747eb81ae032410880630042005c3f491571a0a05843f548358ab620bc3cd80d901ae03240328061002e008c613868d0cba197c1088c0110b217841848c3f0492304c13191570fd1156e417879b0ab6197c06b80c9042220d43ff80d7019208440308c0100c62f9c010801702be45645eb48358ffe018c1f28d3102ca36023f5d15919a51e6e40c865f0ab611bc06b80c900ca018400b8023105e08443cd87eb0812332411d85e104922ffc6ac8d670aaa1fda417c3451e611fae3f5883509a20d444174cc988de018420485e111612ffe11d80c901b20c24031806117fe301c6858d9902d20d143ff4bff81ae0324031806104d230245ed834504222fcc0b387fe90c30eb480a48159b1609bc6d9455b9e620d142ad480f80c6131a405c06500c230946c6826f1b6920261318265187d1fb6396831c8f371e6c1a888608ab7156c3ff479b8fee1fb41a884cd0fe5156e06b865f0192084403180610042005c2ad879b101e2024405816702da45645e3480b9012018c0308021002e2ffc5ec8cfd02c64564664480980ca018c0b4817119f6340c1368cfd1a0d1e6e68a879b1012360c6c08cfd1b0a45242d5826d10292026031816522ae34d41368cfd1a6d1e6e68a80d9019201846318c0119fa455c633826b061230fa2adc65f01ae032410880d900c2005c01182491ace45748b1855b18c630048ab82631fda30fa2adc06500c60994408880b1012455c2ad8d050f2a1e6c0b086a90e960c7c1c8830d1e55458e03180611a1a304c0b28d5ea2bb035c06482111ace005c011824901b2018c0308021101e45741a881430612457c8b0cbcb02c62f6a8afc26902de336a407c351101d457606c80c900c60184010801704ca098c1a881430612456e5ef8163179d359e00b80211a2a45646844d1580ca) (ReplayFast.packedGroup 6 0x30ee3e98e150f0a30ea7dec293005e10927d8c4a300613e562e7896c9f27133c2698a649d0318e42614d9d9d021f0c35487731b393e3e31784ae9f0f042c2474d679ace196a7aac37121bd3d4e3e1865a99d71e6435187c31cfa33ac32b4dd388d6396421243479ba612ba0ffc1ff068e0e923dcc4a30c7d0fde3dc83f69df7056425181269d9b41dc1c94ec9804603641494ead8c92419a741d0311d063bca72fc21f0b41389612185a09c4739f418f4e1b8c8219144f94e1780b63b3270ac66520a1384e26684cf14d9381616a83089beb1f0c32a44b5896a374e87383229b1b190c6c64dd1844a0b741494dcd8bf22aa26c6c6650bf236326cec4af0c5e0c7a6cdc669206936362bc90509b173bec32d48c3918617e445849d18cd219944e84d7f940e17e4506471581e61c52360c2c50d81120e26e84829afb03a47de4d7981fe3fc241ac0f3106935de24f90489aeb01748574d7181de3d4a6b6c45321551f7607987dc9107023c4414c1b8212400a04ec03f013930166028c1a9ad714348794d658bf244aa6aec64d20c134ce22f90b09a63171c84e4d2f81da3ec2695c2d9214d344e34790c49a0300f404c4cf381da3f82140c2cb05011f5e07b87d685f703d417d441788b6105a3eac4570fa91f3e16687ce8a0714742814891807a2242657c5291b15324616d8e4c98cb17e484b4c618a3a40fa629c1011f0d051e02d81468f77039c3dd4bf18d222fc2378c1e50de1208e30188228adf01242b74c4f8d1a1a1a626c50b0a2621ba623d055084131162d7869a987718ac27945038346140a619c089011640c25fec8c517fa20f2618c46d05c2038a607cc31181e09a46ce4c3184c6099461d4bfd8c8e2ff433285f7104e1f64043808b0e360a8c11b881a97fb19942fb8607116640ec8154bfb86260cda5f8c3770d0d2f96015801b04911b1e3638001001a404a42cc00d0799095642c825497c718f419d4bd5875a0f425e9c46b178b0b8430b469b90b21a6a517c21b145d2f0624f854309852cbe2a1903c95171a3c3444a6994d22b6c2ff8a8e94d317ec2fc8a8a8f8f15f42dd47b98f721f1a455c10506110fde3dc8c6507ee319a3dcc7b917a9222e536909b14d11bc609286f09107018407d8e5e906b0fe42aa8476902b01241ff856e902308541678250901b16140184491844a1242401c12509fa3a423fbc81504d22ff23f9c01f22151fbe102869107491f9e16b82608fc70fb4218804101da11441d6913b0eb23b6c3a8876d078e134423947bf875a114480286bf0d333b6c1e6455f8bfe1632125c5af225d0526031824b0292157c1f483df1a55157e031806117ce0f6c5f1455d8a5207022adc50d092a12b2244d0890ab90ee612285a0856339ac1ea424b8562092c657853902920fa41ef8e1a85630f5c06d80c9091e092c62981488497052403083b907c20f6c62a824b077204a42af82b107ae036c064848900c613246c2852b0ab6220c26684d31155157e0b1812900c601840c58063099204a482987f3099a14e43fb43b9849604440a4812900c6018434c83b91802062c0e3855f08a2115c6318ee518c20d4436e87f30d7a315c1df80450fde224421c8bc48abf1a64030824b0252018c1dc818b1802157c0a487e3038e01840328c27022203640648057028e1b743df8ead01d203d45e28c3f18ae0eb40228bc118660a9c18247bf80ca018461382c3059e30fc6bc8c4e877301840a483b917f51a66030814904960f5c06b80c902ba057c6008c5707b2318c34c82b104211a6610691468abf01842af8149188a31222afc14907be0fa4702443d82223b921ddc1d51dc905260a4888b17a60ee641a82b18ac642620a4c88b049601940a48d711aca0eec6b683b922020ac421e82ad1aba09940648b4107ae036c6c0880d0a46122440884711afd10f688082b11682360421e855e8773018c680811100ca35940948d8d006e015c648808701ce1a6435f809901360a545f88d5d1e520854358869d077235da34cc0631a0204440948d8d0dbe40246ba8ff90abf35dc1f78d7e8777092c0a4888b00c6340408881291b1a01946b287bf0d5e1ac474f86bd01e200dc02b81350abe35fc6bb83bf0776026c5e08c911ad63c5c6ae8699011a1f9c21c8d7c8abf11bc1f78cf28293222c031855f165e05240e38d2f07f234c20a4c88b049605ac03280631006374c6978df502220522401c88b049605ac077806507de200c0f986f70d6637bc3df8dcc900715344014b2f8496222c5f283f9165e018c6984be58abe222c12580631a5e2cbe088915107163aa20a4c1490f7d157e5f281c700c6072c6998b2f049604a41eb88351c8e157c6e881c097cb0f5c06d80c917ca123a5fec2651b352f96445824b17ca1bdc359816b00ca018c5fe8d1302223d525fec16b02520f5c06d80c90f7e122c06c80c920e20c148084bf1802e3e4a5f2c54d1116092c0b580ef03e5222e030824b188e222c62e48038aa6200a5e0c08b04361a72448c0e90135222e445806109523142445c129112201840318be502c62fc45e081291116062c82987f2911706dc25f888a97e301840318be502222ff45f881cd1f2a384a5fec03d00c2018c5f2811101b2035c0108e91026a1b4c36b86db0d7e40247728c4d0166071c1ac809917fa30c414a8299216630e2448c06320b6)) (q (ReplayFast.packedGroup 6 0xd14330493b8c0a166a490c50b153522b63468313070246948be90a7189e39dc8e947a98f522a8a454c5130a2227721d4c67307511f261b88a428f531454543412b8256068c1899175093e4672376c49f0c7d1a7e234841e877b144c53d412b82560ef44fc45b18f921ea42d843bd877204ac8c78e1b1402463c53f89f0832f04bc6b5412b877224845648ac71522191c8c78a750fb61e2c4ce84950256065c1de84d122fe064c719813112250ef68c78a75158e191c54887db0f1646048ed419795aa134449d813182ae4692095c99d092a463c53a8647158e2a443ed877922ae12bc094812b026240dc53f84950c8e2a448c78a75158e1a8c73e87db0f160d2c54488ad115226fc8ed83bd1c82064c0e8898d032e0c3418e869f0dd940de4ce864714fe2b524ced18f156524861dc899d231e29d44908a95099e465c323918f14ea0e048be827b206e1cbc56286650fa61a8c81687ad0f8a187c311865b0be20c742e2860d04621a1c86bc6730b452a568c78a9a9243463c54a91a502ae24844cfc4d7227d26761dc899d133e191c53f4e738afa167a53fc667231e29d4325917f032627143ed878b23ba14ac8cf91a2933f2b4c4cf84950cce191c8c78a750fb61e2c54391811c6529e62958688933b29e48c7899d0cce29d48bf917d032609ec86b8aae94f3463c53d4a7594fe29d234fc2350d3d278626c8a5c933b267430185fb1351267653c85fd133926368e38e7322ea168400e867b23b1261e4c389e11319477624a87b4a3b72a244978abb1c662b528ecc1bb037e03f405751d782ae0cfa8eac4951c652ade3338665156d474e260863ea1af103c30c4a75a1ae144c2858a74a1af29dc2878a949cbf192c86b4a5394a6144c52c4a85a06e1cbc18e86290c4640b24cfca850bf617f44cf4a85950a180c4dd43b9877231862a18c60877318141dc8529015642240478e5f22f9299e533890aa3a3133c26984d71209473e55785fd13552a663338665153102ae2948605003e02ac84451cd8ab627e2533c4d109aa299a8e5c46d0b850c6618c835ca393143455c51c78c7616048ba51c58a22143455d492f95761254552490b925e242c266891ea31b03448c651c38a162a728e0c091005245d28d8c10b1d0d397e72f80d9051246c21dcc02f003e15fc1dc51bf8c821e628dec421237711a4235917a93ef199c33289f69d370d741d382d51d3546e64a785d713b546de2e78a0a9b1719046c549e18c0627828dac35f06c2024c18d51b38122024c1b051b1863600c40cf917486370c6418d8030a35f024404781bea35b080c0e080fb031539fe10881bc94870d840498e7e9473293c5218e411471398e3238e62a35706ec0df80fd04212b1e3338665158d28fe3338665147d40de3e69036a113422422451a985aa0a3273fc69106e239fc1b091a785c21a1a8d2c3130702124419f51a386263fc41c0835d1cee18fa09ac1351d4207ca8cfc63d1fe20e041ae82e1233d46863e987851c65467e31e868906ba19cc72f519d8c960c642c0863ea33704a471149c5938a17ec2fe89a0a3332b8c2fe89c895232a442fd85fd13452a464e386031521465e4e285fb1505465610483a6a32708dc18e51918bfa26f28c7c5271fe5463606e81eb1cfd462e17285bea313181488651878c9646163028e42a307088412244f3832613ca733c6471ccd46060c9917f86260e041af517d86260e041ae51578cce455a733c7990e8e0e4a547c23d1ccd27165478603138945ee346868495b72b6c30089c4a1ff19ec25b4e239c46187431490fe9a6b38ec3e1862d1a6945e631187eca0d317fc3ed472d8e5a41a2540c5130a162a024a2c23d047625128bbc23d0476252a248c49106b945d61b1835f05be0a32711c6411c4545ce320902ca0671904819509d86263572711d09d0d46188c7114975846e25d28b8c31306fa0d728b7c2ef1c8945b632483130c7d397e72f828c871f0e3c32b516b84762d3a875c2e921d5441688287a4a2d30ecc2614e878a523a1a8b3ce65225145963c9875ea2c704bc2574e5f8b02397a8a1c72f228537c66f88dcf04d231528aec50d0a222ada256c4cd078612b28acc5fd0fb5455e24a905ca28f0f1482b51438c460c724fac50d0a2227d253fc50d0a2a144453f513f825e3672823c4cf208d44be31985baa223191c88847ab8f561d7a895c37f210d40e60f6903893fb133c4fe448983de1222880c74b1d094176322905ca1e70c8c18f862f0c4612cc2c58656a1d707b41c94d658ba23592855c64f215531962548c649a5334a433750df847a0c8a4c3c5fd0bf6261a862c31306de0d7a861c4cf1b3942c623185689b3b43ac6ce50af88c6107a855c5c70cad429e1c08688a13b191c816509b8bf21e6284cc6650af217e484bce650b1d1ebe33285790bf21eba4bdc5d70b9a25ea844c42508c6112a83bd07714c6137c493507789b213744835067805a1092822c525208941863208643141141563468688a0a33abc2d1503f85aa0a4a7dec0dd01be3ef281dc7332063064c8185035805a007c0a150098902038a012c025201140ae32486930cf9404e25080308cb304bc32c501182ae1322807c1f901c5402606d8424a0070ed42124ff187021a2a7f0c6910d0930ee33486472185186e23582e11f79186661d86190c3617d470ac78909e5) (ReplayFast.packedGroup 6 0x377e018819f236936a61898e8a871f3cac1c74cbf8afe2a425fcc1391ed129de26e8a76854309fc1504be18a6240f25e8ccbf17f22f845e84d9b84f63ed26cac09101260d8a64fc0c701a239fa64acc951bbe329414d8d9e992b325414b829f193d325664a82991b2934be19b91d70691330e4dd86ec88f7068423d430181c2033c1804c65808234ba62fc21f05212f9e31d859a8323055c0c84bd783c63a42565c02b1e952b1e5638cd319862f5a479c4cf11e52b1e0b08be702d634120b0c15f02c2300255ec2df05250a0e2f6828295770ecc20e43b78c7a18ec1db4ab78c8e386a4ecc9d912b608dc4cc4a9785c60982533c69f0985297e1a688d494870f7462e4a3f833a140251dc9bb0c7d281601b806e934b2694604914d1b1127fe18790c893df08dc77949bb862a27ba48dc49f123526964dd89a493df0c5c01849d585ca0982482c9051206137452c490589ae133c48249c780ba317a497c92f2355242e533890b14be2a924ddc26f04c6307a4dacf5f099104862518120888f02b4223433d82ae0cf24d8c4c3135f18f419b49a98c8e366a4d2cdb1229a30d2363c05f0d8d262e291902a8237046c7ac4969819e037c10849318406403a497c1df037524ae29485709237147427f47a9842206e21dec7a90a220ef2281c3310995048631f8121098d0a36238828c88f7129c280435f82b6132a146c3bf099a3862144c91b051907f6189812b034607f473c836322ea0d7c23d8023225507f60d1836322ea07f41448502924f10dc33e41fd825646340fe856a8f43125428687a0923744cc09543b7876e0c6a2f7c5790bdd17262e48ae091c717442e9896091c32a6c2878a7a915b174c4ac488586e23f8a406c68f1ff91f6e4e4823d141d1f2634b820d0a4615ca3dad12702551eb629c90a68f43290c3e947898d26177a281d1c10256068c8ba8e790046038c20c85330a050e161c2819b06bd19661c191a706b913c62f7878909e117c6332850f234113be8bc858e892318fc244c5831019104626789f085e31f242c742eb8a2225a2095d18f0255065e1c0849082eb068c8624131894241fa095c197025605d44db87a1153e27ec56585fd0cca19046308ab50a1a12541c0917f22fa04c40c9827b124e13bc30f865882eb0a343d08197025605d428884cf05d6262c6ce812f02622392175c7a10256065c0ba84cf0a2231841758a051b3a04bc098893085d7478c26785110c8217f43cc87d30f861eb41c0917f234a45f42488193065e09ec816865b0c3e188432785c50be213bc30685c1157905d60ba8c6123cd05d64d28aa70bfa199451d8887110a19048ac86a30f321b9c3cb87c50e8e318454b917f234a45f40c9814504f6186420784110262245c73381ef09ba122474482f105d6155c0ba865b03ae0fec79c47a1832e04ac4568adc832f23843da8c61032e2adc32187a1137626244d785f90a1a1f6c3cc86a30ef21f0c73e90f3025e04c447147a18c02065c47087b518c22adc32187a113fe457411e8a8509ae04c449547a1a392180432186a31cfa1e8450086430c0208f486f8c65150923860cb8aa28f6b31840cb8ab7115a2a9455d892f238a0e044568ad5137e15e42fc864322fe45f40c9827b09df45643e9878b0f5a13bc8f985f0832f318409587b51352065c4d884cf0a22263c6ce812f11c22b6c47e48e18262238247ec4cf0a22190c542879922ae162c7a9477581f211d20cbc7b51352133c28886430c020e041468197136a31848bf917d032609ec48d8a0c832f1804267851118c2190c51f88fd13ae1a8c3ba8197026223fa47ec60113aa04c447e812f1c4526d611e8a8493531ed42888c610c8622b456389a91322271c4da85f90d461dd40cb813111d126a64568c61158e1ed428886430c0226a43518775141e065c098893c935322b46308ac892431d3435d491b8c02133c28886430cca45643e9878b0f5a459c306868b0a5644248ee81ef026224923e4c7a31b511ed663087b521ed0a367aa854906e21a4434387c90336067c0489075229e0c4c09891a5220239dc260828d01c618fc00e82090cf2050c74d81c08f6b0e044d58921153226a4321813122fe45f40c9827b0fa61eb43da860d22ce27bc48d823d09ba2a123dac6430fb61e2c345852b15361ed4310902d23eb137448e4e399c72196a8f9c52b0c1a1a2a87bc8ad156526a630085f9135138e671c90f68967439c25951f1a32a038a7c2c3c50786295a3cecf850f391246189849117f547be2e2865ca3db14444f84e6793d6245c0f78e669f1f134409786a31cc61dd47c751eb8a2204bc6944adb95b617f42fc89c0a2cf15e42f847a7868a394a38ec66522cd164e11e859305461c743d348ad8c9222b28f4c5111241479e288850b152d234e11c88d2a3cb13341e1855a9363199c33289b08fdb1fb487b51e38cce199455f51e1820607028efc6670cca2b128edc68d189e47662368688a38f00740158142a0131524264447988f240228d1c5c517fd42663219098a33f06ec0de919d809e050a8cbc5e117fd4566332915894bf136c52f51818c1a14ac8bd510185c23f3a874c10b0422037c24648678292219a81bc4a1076d39060f791010cdd35ae23484209523128431f4a8788c6108253fce9f0eb1290e3c284ee933b04bc8748d6a825704ac32588ac931b)))) (q (q (ReplayFast.packedGroup 6 0xbe41b086c30206020c7c08649041a48e41a48b91161e0ffc5c687e317151b0e325864d153e25ac11d89e886c3040c0418b090d850be645b8155025a135c26f84dd02de05b445c81290c9619243268af9160a0d2491b8a590806384c5f886150bc504b60b7816d02c604a432586490c9a45ac536890b12de27cc555823b025a2cac1b082f915fa1b0e84f8b5086c319e48f881c085f30e2c326864913e6192c555896f04762c2457c8af1072e0e6c57d82f903523c5c576836115e90be657b82c50c96193432489f3155625bc11d8af1048e0a5457380eb01320be43614b099f02427c5848b5907fe2d543f18b52965719241a48b2b167e47f457c516b8252192c324864d246e48e41a484a9167e2be44b789f31556427c8b552398c9248dc1a48b88a46f083452a91f19f022bba45bc8b70c9224f245bc64d116e2472807d07f23e122de267892d117222dc80750578c02415a807c6791fc63cb44068d1305ce28248075235841a15b24aec6790ce225740715233842a0b0c129518b8d7a22428b3c0f321bd3cbe29d856c8e3b17e438e4e13916e18d48ee4acf9556384c5674aa189a62a82531ca631c26296a550c4d9153d29b632484d1025e280a504c6351e5d257629b887892332a8426e89189253133c26b8928926b133c26b892c917304a433c91ae916f18d44074155a2ce22dc45c84d309ae236431a84c700c624d40948679235e1714325864902aa485249ac64b11c6257245cc8b70c9226120aac1290cf218cc31a84c7098616ec2df8155246522de8b3864b0c9222dc2e988b920de04bc49e48b98c6a1b3245bd1670c96192445b84d315b922de8b385c5025219e432586330c9218d48c58a09116e29b445c812f126a131c26181e9246e16ec2df923388da0b9491992351262070291ac10101f610228c5d167099e192c53586350986131c0f485c50c9618cc200923508ca48cc8c592378c96192490a5235890a2b32919c063025219e48d780e2a2cf192c32691671552192432685d31565459e326896c841f083c2b94e15808a459a2f9c4f1081e17cc3158e1489e317ec207850f09e13ffe3268ffea0af08f42774df5a0ae37d28c5d18b0b7548c611d84ee9f6b181c7494f4b9e9600c26dcc46d1f6936462a586889857127c55d4c179b2230ac60b4d919b2209a41328da09b2336441378db8a45f19ec0de522d843a408209ac111038e04d2915c67b05713ce60248f38a453014482f479d8a1a12542bc83c50abe103c3ce52278c0a168a912c09305c2403a911c2cf04ad311622f8c44a4430e6c7ae51d9a3b2185a90fc2e105250d8613d8193069a0d84510521da43a36946f582631b91487690e827104ce36c290ecd9904d6362244dc89b0ad133de2d585af19ed486e63e8c7318fe117c10a83ad07b643ca90cc3db075a086c22f90f2a42b2b6490a8984929725fc4a8823d1295485e11b823914112b6656c897d0b8e260256cc5cf0ba62b6290acadd0b962b82909c5d515b9482601c9208a42348440b881651a3948469098bde9a1b48440b88d0ca427059c61f52119826059c5ed520f84520982906c0350131482e11285b704c14826137806ca40f00d403752058196037c24552039e9a41d2900c08b01123232658c45508be32c2362c7550d8947fe0268249048a181c2cd51fd8206076c10843b7876e0d728b2c6930ae53eae07b8faaa273041478150b18096050a7e0c10304211d0e2d491390e1a1d0c2ec4d35a04e0f3c3f0c00d00261f82307c3e11f8114ce8b2860e8a0b14cc85884fe89df141430f84ee8a0b34d432b45018c72140428283b50d3d47ee234841c8947128c26343a1868208141d050638872418a8fcc6930cb947de2a1891aa3e7260c2fd8964a3bb3d7c26151c9850a04aa767c1d90122042c76751c1836e19f279ac0591e69201e049808f056a201a8dac1d5087946ae22e913aa34f114489d41378dba3a7c09b51a581260b7407151a188ae0ec41e6518d822607140cc4fdf87e610b47ef51798aa2072c6b846d5806e1b528bac1d5029d459e1d683db09520f1a686c1651a1929e61b38a78a2bf03c4038515d8a22430a1b4c2cf06d1399622f821521e51aae732855e8cab1aac32a4dd58c0e37542d05159867e18f426341ff8d2a07fa495c0ad125517be2fc85eea2af182471251298bf244a28a7c6050b41220e0f58882813b03ac04e4d0181d2340281ec68d20792f8628b8be088f7147423d4e798c0e39e2830c64720c1453634987a68fe70ecc3f94ea785a63a9a43fc05d10fd3fde0808ff6a02b016c80a444584ca457a221c4450cf6110a895c04307ce0eb42c584a9079543de76c8256a1e716bc718824aa1bf0fbc01d806ea19301b400282529d9b3b34398507f85fe0bf4071456b8a7215aa81ec68505ce1a22816c04b00f940ae30a8686a01f042c7774ffd883213fa7dac2db21410dee1bd837901c5063e0ab818e9ed32b8c2fd8a929eb30af415d82fd0525327e048808f193d319e04780950891290e6028c571486319a7a5c9bb0f711ea6048808f018e03443d4431b8c7a0ce209cc31b006204e40cf84a31ed13ce607d80ae8d8303ac3604f2b8a1a455a74dc63b06712956106901694a7294c288851514a939fe24c849d1d2139e62c082410b39399e0ec8e909c3707040de8119211938660d08139037d) (q (ReplayFast.packedGroup 6 0x7419789b513aa176464549b584be26d288acc79222a1d0c6ee8c89060e01847b18c7104e248dc63b8c8305ae26d288ad0fb0e853e86386876117a91d0e6398ddd1912040c88a8c8b1f4231dc8e88e71010631c41eb826715f61d0a88acc73222a31dc7d0cc7f23a23774644826b190a31f41d683e70b560b0c84f8c71042a3e8288ac2db020648e41844ddd98fe3774645911518f2324463b525b838e072471142f785820a5c17b4f21821a49646414ea59d4a3c8292cc45118fd39262298e48a4af4334639525598fa31fc51192538eba39a40a652518032025406383071902322403f83ff1906493e7098c7ea49b018408280e2a49707241628762a493022c1658ede9d473a8c12b4f5185860b2463b8f5118e9491e1328c79065e31ca922c03b18f9384e3db80f71c261db45558c84a4170afc16082c3058e31d4639920b19153e661318215058611ac64087b71f324682921cc7704de03e41638f2505ee0a5c63a5241844a08746418c8923e20aec33d81c0a47f0e5463c494798ea31c463b82b5052e09c44a35115a22a31cc1618103190a31f463c81891ec6020c63883ff042a098c64191a71f333e643af51159bba322c17285b704c2007488a4ddda47e31dc8e88ddca47f474463e845f190a44ec3af8e9d1ce231c491f82d7247548fe63982d10b5e085412c4ddd82063adc0818c7d08be007c0418c8507ae0ffc89d8c831db603e43b6847508ee109c604854f1bb948f61ff8082a4773c1c91cc39b18f1486e0308f491e9a31cc90d8cb118e948de13991f1177548c60798070a3e31714081846f0802020c8e8c18918f1445672d8c789def03e423b47b787c232123c9d02d18e603e43db8edb0f26117c02f90f90b4a3c9485b8c7505c63bdc63d81d3221f31ac87dc32f18f143e61f287ab88be0f4a2ecc5a718fa2bec1ee907b0f561762866c32b18f1432e045808d18ea32042319086a08f09ac1318269191231c45dd902d1cae320a816c5af08be03e479f8bbb18f23d8c6428c6f15560f847b5cd870ed93cfe07c82d104d23c461f28c449dc70cb463c4e3198d6424c3854e2583da1572711cc7b066a31aa6eec69f190d369616385a707c611441e98f3f0ebd361e76d83d299eb2eec677c3e9190932c66588c8904ce31c47ed8c789963315c1eb8c7d07fe31fc65885af075a38c43e74c57820a302e041818118f1288e2d783ad08be0f524dcc9b91816315a4dcc3d907be318a48ac6651445242e4858905920a474426f84d91229269e4dc84cf134d327e0b4816f02e232da625c0ef1dc528fe28e8a3e9447199c3348a22982f42546774c09981233d42168c82981310c42148c8098070eb483d4b0f80f6224e4498b8e9613192c7b54aab88a215541f08476933b071c0a648c181ce3c42453c64906922c3a449c12d1635223e11d897890ef04b457448739e4a42e415d486d86920ce242ad081202a20a600883cc900320046d28dc904ca312a400c80104da099c60448019b1209cc60f4201840215b2283c26704da3062257cc170a0e361c2578c170a0e361c603477b820e40b22f8c4a907b6240a283cc1704e209cc1338c1c895f09ac60143478bf617c2183cc9f21f6141c3338347193e190406980c7012a023c049877b10da4334257850f111e231c4148495081e20045558c9d107e215414f8ddd060e443c87a8129208e229a42ac86d068e12bc283880110aa143c8668667193e190487c4801a17a04aa257c87d095e4624400486d90da034c0638309161121b61a387ef86820ddc3f74801993e20742e788c08ef712e41a344af90d212bc64f4507812a0244283889e8ae34424289851110d914963348665109d0e7e047809103710d1e7fa839f16aa0d1a257c5d710390d1e868889f10020e7c41f8c9f012a023c45a8347105212bc44785250ae112be64f883f1002434444f850d09ae125409784af0ef61cbc39888729047148c7bf4347847a3f0c447850d09ae12540978346873f20fc1cf8523104604a48d7487395ea2152411d0d1113e21f4400839f0a46143c4638c9f0bf6388c26b8ff3111d0e7e1cf8e2511690e7e06880c70422208c41f90d110e6023c049860705720e7c7ff88551002227c4538877111d21ce06880c70422024486248238256208c8688871193e0344063821103da212443988a69093199c334884890e7200432084dd221214ac8924871912621cc28588709127143c289889290ef0c3c4ce482390ee208c4d04e25a196327e46791151c4a17148f8865d0cea327a8f8c65d0cc219d48d7808f012206140de516b85360a6466d51158b8a47e44674fc986ee3f8a3d7c6430f5d3b263048e429c4b171488a4d8784da09d41398d869c273b6c8d04b558a522cae3028c669613023c049860705712bee638858b18f92bd604980911f912bbe76d83ce955720a4463827f10a929b615d82bd1d923d3252cc66d13f7174c91849b78c0e38924c4c5430d0925d65828baf07ca2e9a096c12d02a9052e088814a825b055c096494d929a27ec11c8988928b25144ba89b6916f18b418e46c38c9619242f143618c9619242f442f99d661df20aac635098d04b60aa86790ce2192445b816302da05bc09684d709ba0be459f8b23168a2bbc1a4832d074e3f6c0828b3701061b0c1ff857285f322dc0aa812d09ae13740b7816d0252) (ReplayFast.packedGroup 6 0x31c416782151ade094a69ac70d0e831d843a088d583fe32240348c7307ae31fc63e85ab17a90d360ff8c8906ca2eec4da8c6f00d231cc0e1826b058603d446a83d718fe31f42d583ad1a6a3e7c1a64d6f8b5631fa46ac06918e607fc644826b0e830d945dd80cb09d607fc6448afb240a489c4be41ff86ca2eec4da8c6f00d231cc58386e318ee0b0c07a81fe8dc70ffc06f80cb01ba0c147f6848f1c6a48120ffc36517760ffc06581ff0dc3057404141ff8dc2321c93a87410112002463681e103c631ac0ff86e28dc31b840f48c6a8dc3079463681eb18f601a46398f0f03ff1b8463d806918e60d945dd8e5718e208541ff80cb01ba204412c82630b4a020c63b8fed03fe179a3a0c36517760ffc0348c7300ba070c7b28e6911aa1d0463548d58196302a43fc18101051d061b28bbb136a31bc0348c730dc642140f1887f18f51b8e0e18ee486cb31fc3718c7b03c631b404481dd18de03bc0f58c8703ce31ac842836500d231cc0e180dd08ba0eec4e38d6f1cd231dc16486b518ea3ca43678c708dc701a463981c301ba0b3c3718c6b03c207a40ed8c6d190e31bc04480ef24d6235463b8ea70e821bcc725474180d231cc02e81c30e813a9e1c58fec91ab49ac3718c6b03b631bc07781e9190e070c1c688d51c9707dc2a88c8491ab1b8c63581db18de03bc0f08c6d011207a4643806918e60b3c02e81c30de61d0693a87628dc749ac0e1814d00d231cc16781c301ba1b8c3a08e9d11aa09a463b8fed14bf0e2c1b548d580d231cc0e180dd1bfe204474b80f118e231d463b86cf854a40021b2c1dd03ce31bc0b28c6a845708ac149434d818601a463985ab04ad0ac607a80f1044f31bc4da8bba80d343ec0348c7f06ca0ac44da8c6f044e322c635834d07e231dc07a8f2324bd0d36065801d06990ac61138c8b18d6032c06e8c7f05621694130801d0d9e01fa034cc6b00d2070c5dd926b11aa03bc64290ad1cd21ad403a893f87d231fa113cc6b01ba089c7938365177605946378c7903b2077c0ee8c6d210a321c63d8ea722e90d9663589b524b231ba113c0cb003a089c1a6ce4b1d6d089e1138bbb18d607b40b2818b14bd089e10e822518ea089c03480cb18de07640ee8c6d06ca31ec63c834d244231d46388c77056a0a5c49f4ea78dba1b9438987611d4e084c10e822518e231d41408295052e42cc63b4ea784c216942db8c7f191211741f583d291ab31bc0ee8c7b03be321c0ec8c6d11aa3c9c6458ebf08c20b4c3718eab0e8203c475348d598de077463d81d918da01a406f80dd01ae0344113822518ea0d941a6893111a9392e4da818d02ba31ac637899d0dba1bac264832b01ba07948428e4b044a4502725c1e518da31ec7e58c7480d3443c7258bbb24d601a2725ce4b0b4a26d463792470b6e322c63f82b124b3059c64242b188be032c63e89b518de037492c8c8307fe020c1588c7b1e4603d463c8c7706823fb292cc45f075a03dc1ec8f23079e31ec3ae81e303d639a48429175190d491e12e814519120fc463b827118e239be02682490afa47fa725c0cb01ba42dc1308c71003a3adc03f815d0d9e32241388c7918ee0d0489c46cf936a31bc1ff8c8518fa31fc641899d1cd6469a034c1c301ba2eec03490b71e4a31c49398c7504de491c645808b059a31dc6358c791cde0cac7f69269190631bc92c80f303b2421484040699c9632245dd8059038616942db8c8b18fe117c0348c6b03ce07840ed8c7b18da31bc169808901de1b3a034ce4b191216dc6458c7f08be01a45dd4e6f977631e41378c7707360e549348c6e80d331fc64585a503860534372876107a60f54034800d00224204169925e9c972eec06580dd04ea31e463b832f065631ac7378e4b18dd3c9e63f80dd04c216dc6448c8507ce16947938c8703d2077c6358c6f133a1b943b0926797aa31f2793cc7f08ba49c40ad8c6a94bf2eec0e1821d18e200e49398a5f18f607740f381e318de31ac84280ef1e4d297e5dd821d24e6089463a822706ce499c63781d918da0d9452f5267844a31d4165836717760874939808b18e200e402c81c301de3b0c93a9267190e32240f48e6f18d549d622e8c7ea4e731c41399267191149c60e180dd04c216942db8c7f191205341f3926f8dca1d841e9526da35614bc3c8875ca4d73214849817103b631ba753cea718ed49a67378c89177603bc63d926719163c8c63f526781be0374932c5b70c2d3c8e0e182d308be405470b808b001a31d41ea85a51e4939be5dd80ef18f6070c737827318e231fc9328c8703ca42147918c7c9cdf2eec07781c31cde31c401c8ea500d939be5dd80ef18f631fc1f5926500ea321c35781e50db639bc6365209a41231c2769c0ef071a09d4769836aa4cb03bc0e180cb01ba0fac22e86c7058a0b2c63b8c7524c70a941824eab822a02240e18eaaa4c30c1c91b925fa19a31ea92ec22521f60fc291bc2c505a631dc645810d08ce3d2212ac3eb04da16ac12a4f378b4a3cda8f8c469190d0fc616b83f104c1474655587710dc90fc66358c7d0b4a26d46378c89190a0fc40b38c7f133a39ac5ea5115a172491c6384ddd88a21db476d913a8bb331f41d685d885630b8c08389b518de071c03f8c7d003a0eb413085a5056205324dad11518fe1d0c6ee8c89060e01848f88c8318fa0eb463c8f631cb6))) (q (q (ReplayFast.packedGroup 6 0x31bc15887e9190a05c403a86b70e4a31fc63e82fb18f61a0c64392750396154493647e9927e3212087c32f021e31aa02ec467191201a47d68c85191231e43a18c7711aa21fc5dd82c300ba32c463782b108ce01a40b8893f00ea1adc3928c7d00763b4c17d8c7b0fd2038c7618091038a31b23f4c06303161fa2761c46700d2038c8658f371d853b4e1738ed290ff0ffc041887f02ba0d361a684c891ab119c0348f6d18e609a446a8bba9963119c03489b502162eec65882691f5b31cc7b6c2e50b6e44b2658cc850562119c6588f6d18ea1abc7d68c7305ca49927b6c9b5177624fc7add24500e132c64da8bbb0216119c034809305c248947b6814918fe424c03a8f5b234232045e985a524cd1d0e6448467160e043416d900d0e86122c7db8c9198f204347f68d7b0c120c123a1c5b718e61d0c5dd83d7190a31f401d8c79192231bc0778cb110e53ede2458521091d297e52f8c7a87a7424c63580671a6631fc1f580b70166494c4a083d300ca16ac6394f65a47231ba699cbbb056231dc16d82d705aa322c6398c750b5209b45df870d0ec231fc1f58d32928301a407281e719060c1c1588c771282322c0718c7f08c63ca41d88c809ea33acc8d04f2987d641ea793c10d128136066378bbb02ca3ca47938c7718fe115c64080b7018601946398c7901b203242268b07184231c418282af1b02391c21a848c9e533cdc0348f2905b63d8279bc0951e6d3c9e0328f269e5331bc5dd8c771e52113403480e30f82043c6394f379902115c63f4f2985ca3c9e3e08c729e4716bc82387e1a04e1f841ea4f0f82b2128a785c44f19013bbe0b28c6e800b01c400282509db3060475b4ed385f631ea755cff918f13a9e034826b04da31dc9268bba9d4b053c73591a09c970b44645806908ce3d423dec1d503ae31ac7718c7a8e7b072c72443f18bc64854644436b85b6038c184846d2249043e63781c701ca031c63b82e500d2019c0b2810f18f20cac63d9237071a3b4c1b58c890e7a16dc35990b72411016e0e986b300b6079c9248c750d5e3acc0a2800900221d8c16782c518e631dc1f88bbb0f7a3c921f8c2251e4a16dc1f84e3583a605946b68ea503ce07fe0ff806e9adb074c003800300723b9463886e521721d843dec5a50f7a31fa69acc7b03ae07246438c6f021231ec0e98c6b039e31b408f81c918de01a40bf839b065208441ae8cf78a623a42658c6af1d660f5c63f8c7d190a0eb465882db1916117c2d783ce99633fe463d86b50df23fb4726838b18de05c40e481f08d9f0b543674c5784d2457a511cc7f07ae32146ee87d6933b31f463f83ad08a2017c04a83d703ce01a4234899d1916288c6378c5700c204149268f491e9a0b646398c7518f616bc0e48aef2491315e2378402944711bc4da8402933b11a4237806905b64934201495fa47631ba125cc73042a31fc125870d0ec2288c63e4743936a31bc1ff810d010601a403092511282322c4af8c73136a31bc0ae834d190e072c62b874292bf04341ff808322720d0463c494185b63bba46ac26304d631c472b8c888fa30eb422f83db0b4a0f3c3b086b9007621cc63788d518e61f448238c7691ab00ec1d6845f07b616941e787610d72235463b80f100de0cbc84948d587b600ec4398f0b18dd21ce077817100dd1f462d289b5177631cc16887d104ca31e463890a3054a31d410d8c7d04b23b6451147d198e631e472682d518ea486463e46cb8d96075c0e58c7b18de48fc7e946cb87ca079c22f805f059a022c7b287630da239a435787610fa21b2c2d78c73217231c401c8071222a31ac41491748d97022c166845f00be079c36547d180be079c36887611e6d0a0e16682828e8316943a08c7305ae0c2418288730c0e178c1a18c788e8316942d78c8b08da1b7e16d86168bb30b3c0318c6b03a631e4648915118de0e2c0b2836b0e7a1cfc36f8fb71ec90f9e7928c72869b3214083846518fe26d4637806100d21d04644830707ce038c3e88c7701ea176434182e505c231ec6398c7503920e341a685ab177e1c2437c8fef03ed176663b8c89020e31fc64584eb18e209c42ec47d180c21194083806919120c1c0718c7f1e920b6c6398cf70b820d344af4741820e119463f89b518de01840348e5718e21d0463b8f4d18ea494463e80e31e923f1c1d683db05b631cc63d8c8b039239946588743a4aa31aa3a0ce57020e119463f806100d231f41d683db0e86320404a80e318f2482c4da8c6f01ea0ba4638887f18d6071c3c8845f19160b941708c7318ea0ad413187408f2340541e6474398fe31f41ed920b136a31bc07a8107011a115c63c887f18d6071c42a4741852e25021b2c069057e0b1c9268c76869b099c1358c711c9e31da113ce9d145d07fe1fc8c8483cf03cc07b822680d301a463f41c387b23efa034c1ff190611441a68c6b03c231b404481c300d231cc02e81db18de03dc0f38c7b059e3d943c881e9190e35b4642434d990a07fc641845100d231cc1a68c6f0e8607640ee8bbb18da31ec07987d0869b07fc64180f723a226720ffc06918e6032c1b28bbb136a31bc0ff8c89069a31dc3a0826718f231c42758fdb190a2354635875d1cd226723a0c365177626d46378c850e821b9469a8c6b133b059c4ce4d35869a31dc1b28bbb18f234d40ff8c8900d231cc0f38fdb18f6) (ReplayFast.packedGroup 6 0x31cc18085a519121d04643834d06ca0fc21a6cc8308a20f5c0f3829503ea2eec2c4834d18e20a9463e8c75075a022c91f8c7b0d3235d21b5c24b0b4a32242f38c7f0e820d9691f9054869b099410a8039246208fc38086b68603017412bcc8b0b5e31fa12ac5a505ae42e4792825519063fb418282bb0c0e197c1f842558b4a092c6448f2518ea01a412a8c8b18fe07d45dd86cb0e82321a12ac2d7225a0354032836a849707d45dd83070496169412a825718e6235485c834d18e200e463f85a707d6322c038846b0d5e3d4464042579ade092e63c824b04ae036478c425783ea2eec0328c7304da018c1e98c7b059e1d0a125c30703ea2eec034824b04da31cc63c8f4905ae0cbc22683d318fa31fc430893f1c9a31ba125c24b0b8a095c2e0824b19160c1c0348f49089a31fc1808c8308c611949308c81190e07d45dd83b11e521d7439f808d07d60b5c65886a101de0f4c637833514be3c1a180c1f517760fac63e87b700761d8435c923084af0c1c0fa8bbb04ae31cc46a90b918e20d341808c7e869b07d45dd90fb07a50c060fa8bbb07d600e4226901c84af092c645830703ea2eec03482d104ae038c6998c7f08be099a12bc2d103ea2eec070844d04ae31fc133c3eb0d35095e0fa8bbb21ee2502125c30700d20b6c12580e284ab07d45dd826d04e631cc85c8c70849701a41838f27190607d45dd846b190231fc22787610d721d7c74e844d07f6079c16d824b18e6095487d806f18d631e47268eee84ab07d49228bba849707d412a8bba83ef0e6463741f583ee169418081f506ca31da0fac30103ee169463f8257191607d4644830700c201a41258c8308ce038c63e82e505c20f741d68c7318ea09ac7cf8bbe84970c040fb85a518fe095c64581f519120c1c030806908a20f8c13382e501c611ac1258c810eda0ec4577430183ee07d4644810518ee041c6418c7f07c611442d28e311ed63bda0fbcc7f03ea322418381f718e60c0406680cf020a041c7538c77190638c41a6430198fe07d464481f718e616ac12b8c8b060e26d4637806100d2099c1808c7684cf31cc12b8c8b03ea3224183806100d209ac13380e308ce0014641426783ea32241358c7f0b56095c64589b518de0b841738c7518f6099c5df436598fe095c64581f519120c1c4da8c6f00c201a4180cf2705b638d464180e31902079c22883e308da0ec464383cf0aa63b6c3b6909508e507de12b8c8b03ea322418389b518de018403482e51e4a275485b925b18ea0074638836501c63adc03f846702ba0f5c92089b518de095c6458467190611b4643855303ce11340458c7f00be11dc724876f05821be463b81f707160c021b2c08b18fe017c0fa8c8901ca04140838c7719060b0414b827108a21c7a17dc04d1e29099e383872305f5095e0fa8c8904ae169c63f425786ca320c63f845f03ea322463e83dd075a0f3c3af8e9d0b0631cc168810703ea322412b8a2f04d6099c63a8c7718e21b4616a92628b07160c45f8c7f08be07d46448365190631f41ee83ad079e1d84083805f136a31bc7928c75059a496c36882b118ee0b5c85c82610dc239e4182458383ea3224306830700c23c3c2e08757009a087401885830b751d5e30681f50b8231fc22f8c8918fa0f741d683cf1db6017c4da8c6f18e239cc370925d18ee0ac4138881b24b60b1c76f46e183ea32241b28c8315f631c463f845f18fa0f741d683cf0eb21c4c083830700d231d44a382171e920b5c2318c81060a0a541414365990a31fc0fa8c8907c6079c22f89b518de3dac5554357a3e232021a6c2c308a20f8c2d58ef70eda3b6c3838fba83eb31fc1ab8c7724160d3464181e7136a31bc0fa8c6b190a11440e3816707c20d94006885486cb059c1f08e2286af26d4637925106ca0d5c6454365869a320c4da8c6f00d238d4758435798fa04144da8c6f24a20d943708c7f069a320c64283ed08aa079c4da8c6f03ea31ac0e38e13075a1e441ab84c886cb31f41a68c83136a31bc63f8a231c26321c4ce8c8086af32042348364869b07d408383ff0dc20d320fac1f519060ffc0838c0a83eb26d46378f0f00d22c1c0fa81cb039207146438c7b18da31fc7098c8108d2389427d841d1d220d5c72c41f5936a31bc03481f518ee04149288ec31c6a1d5c6458c8708d232144ce921b1c9e31c2761c9b518de3ac69278c808eaf114c63e8e3103ce31fc1ec83ad0eae0f3271ac46b05b649320facc7f03ea31f2718c9b518de155464241f5875a0f644da8c6f08a2079c642855518f226d4637832d18f60f341c6875d0df207d2711c1c70f211ede22883d91f15092e4da8c6f08a211b464387b70aa63bda002cc7f18e600146388f990496322a002c2c300be079c226902d191611ac2368c81190e02341d887b71d62072c63789b5177646843af87611d3a1ae40024225991611ac640846d190e1edc1d8808d00be079c226822518ea0b047588cb183aa075c71148d580d223547a4493f82ca443a46ac10918de043443fcc830fd331e4197832b18d638d463d474398d6074c718410f88be321416382b107d2043c63a808b0e8631cc8238c448e8732141f4832b18f60cbc635909303a62152087c2c70562043c792904718e50f9e63a81c92491043e1f48c4507cd017602e810717761d0c63b8c8918f232c40878c7304d2)) (q (ReplayFast.packedGroup 6 0x1760fa8bbb2126004e00281f51776004c0848c6f00ba05c4642405da1f631cc10d805d000a004c0848c6f01ca07d45dd8059021e09946388c79065a31ec0e482cf0ec6022c63a828b03ee0e2c03a421b800a3c8400941f7a1f631cc0fa8bbb021e0994638801303cf0a94181410fa1f631cc02e873b000a004c0848c6f021e0d2c7718c7b03920b3c1b6410fa1f631cc02e8eb91d2e31d43c7800500260424637810d190603940fa8bbb051631c461088111e4202fc1688c7b19161a0c64380db8aa614ba03ad0fb18e6017439d800500260424637834b06de31ec0e4836880bb1abc0028013021231bc0868c8301ca07d45dd8c8502e2437c63e401398fe31dc87d8c73058607d45dd826900ea1abc7598eb903ce036c02e825300260f4206dc0750d5e3acc0f38c7721f631cc16181f5177609a475c8c8308a20f34009825080eb07d45dd8c7721f631cc134800501ca32141f48f5a800b001463f400780760fbc9184005800a03040034005821e31cc0028c8300ba036c16181f5177609a41588cef0d3501762d7805c800f01d403181f708ae001c64041f7800a320c06d810f18e60b0c0fa8bbb04d20ac43f08f2300bb16ac02e8c8a800f001464181f5177601a47688cef000a320c06d810f18e60b0c0fa8bbb04d20ac46228c8b00ba0b842d58c75177e1c3475c87610d5e0f440038c5680eb001464180db021e31cc16181f5177609a41588c6b00ea16940fb8c8b00ba171418383eb04ce1174643821b18f63f146208db2843709a491187091d7239a435788510006315a0fbc0db021e31cc16182b103ed01d606d810f18e60b0c1588075191607de22f8f2280eb001464180db021e31cc16181f5177609a4158805d0b560fac3ef8c8117a631d45df8eb90d5e424c03a400581b6043c63982c303ea2eec13482b100d23cfc00283e508a2322c0fb8c7501260b84071806318d608943f2821a844b074c63d81d50d06321a10dc0591f4507de0878c73043611440fa8bbb07ca036c0878c73058609a4128870d1d721abc62b80071ff5065601c826f00e21adc39282f6821f31fc0fa8bbb03ee06541728c8b01b6043c63c41f7832a0b94645845f01b60ac40fa8bbb0b4a31f401d83ad07be407c0fa8bbb18f231f43e88c84832b019406d82b103ea2eec02c806903ee320c7688c81011a31fc0ca8457076209d4137805d18e231e464590b706560cbc16385a518f631ac0e986a4832b07dc641806500d208946438465234a038c63a830700ba0652112c1f5177633bc22b808d03ee320c03280db056207d45dd822500ba322c1638cb10d423cd42d28039216e31c2112c0db03ea2eec034830701c6119c64585a7058e1ef43ef41f780ca036c0fa8bbb00d207dc644830704ea0fec0718c7f1b4a322c236846b190e3204658910f1d4a468400187610d72095a0fbc0db03ea2eec63f845103ee16942db8c8b058e0894125826f18e21e4c308424b83ea2eec9228256844b07d45dd86af1d6643e20fbcc7f01b60ba40fa8bbb00d242dc638803904de095c35b872524860984112912c81b7036c63b4195991617b440b40db84aa092c5838c7f01b6065402e8c8b03ee0abc2458fb7069a3244213845f03ea2eec16a8c75060210dc6408c7d0bda0f7c20a8f4f079d0d361d68c7c855f31f41d681f5177631f401d8c8507ae117c1e787610d720d320fbc3d318fe07d45dd8c7d07be31fc125819518fa0eb402e8c8b08be09540fa8bbb00b20f3c0fb8edb1d560abc1848c7b18de0b5407783e6855f31fc125819500ba322c22f825503ea2eec0348b0704ca3aac1818c7118f231ec1578565042205fc6428c7d18d60eb40e983d51cd642b20fbc45f21e6399410d8c710d9e31d20f3c1f519e9065606d8c7f04aa01a464181e71902065463a80931e9a3d24639836b00c631ac0fa8bbb03ee1f7416783f083ef071c0e981f6832b31fc12a81f51776320c0f38c81089e1d7c74e8195145e31ca0cac35704f631fc12a81f51776320c0f38c81089e1d643b280db049632240348f6d1e9241d46458091059a17b43ea8c6d0fba0654427435783ce320463f8c8306ae0f4e7818c7286af09ec12a81f51776113c3ac871304360b243ee8f5d18f2322c69a828305b23c720f3cc7f190611440fa8bbb07ca079c06d825500b20d5c1b58c75061231e416c8c7b1a6a361c924436b80d245447a6435781b601a404a8f4918e631fc22881e704aa07d45dd805906ae322c16d80e300460dac63a829306e2176463d436b88a207d45dd81e700b209ec63c839518f634d49248707145d0d5e22881f51776079c02c82d107c609946388c7907360e546378c7b03921b4463a92490e0e1f3a06dcc7f01c20c247a1844d04aa092c0fa8bbb06d631cc91c8c6f01de036c6418357191611b423583d3190e320476d808d1aea0fc691f8c7a86af07d45dd82d107c609946388c79054a0e5463a8d350d961f741ab40db83ea2eec91c8c6f01de113407080db01aa0164034805d1ec2118c7258c8b190e32040e5808d1da90f8e0fa8bbb03ce3c421e9c1f5177601742358f0b19050dae12a844d01c2257c0fa8bbb01de24fc4308c7c86cb1fa46374301960e35ec63c425787ca48c20fbc1f718f5095612a8c7306023d7412b430184aa31cc1808fd704ad0d364398f64860331fc1b5824b04aa) (ReplayFast.packedGroup 6 0x2f1a4bdc97b0b3526e62fd89e2936b28c42fd8a18933b178c257497ba086090c2d1495f9f4e1bda4a3cabb098d0c6e263831b05c62f8a062c08909d21164062494198020604682493f820e48f203ac689101a01d4689474987221d1c3a486a90f8a4102494c5312245246631d86a091fb135c53b47c19a8634e469e8cf90f822fb246acad709a22aca45bc38d1a45226e524888b8bf2293243fc9330bf224e243cc29305690b2e16782cb1b5d141629885050dc10c86873832090ab18dc31e822a8f7b07143de471f8bfe1c7a03ac10b00e90fae01d83ea895b144425642a18bfa0a82428c1df1fc9141628b85048d83073c360441388ae104a385c6970e15070e22881c285631534158481b821a3f6240bc0e7240d20460be91fc900b118c83147ed82c646d2283c68f0a0d1fa60439200834b07840d246198cce18623dfc3d90f7d1f962fc87ec8fbf191c54247dd8cce23f22c9c6010b251f561bc910082c3058c0b047d18a42441a3e7c2470492087c915474580a61d123dec0e903e51dee0c3877a8f430a64906479b89f639821fcc2e1205d0f761ee8c0283ff07fc4dc83e9100907fe0ff83f907e60fb462d43f99c1e0fe462841ff83fe3842220c5210c0a11fc22047938a260f142678df48f233b24095477f8b12178a226c69108991dd613090b90b0216723b7c21f243d1d5e3b087b68e873c941ae474184ba08ba112c6970a4641ac112473f8a423dfa39dc6091ffd1c8670d82bc8e3f14548a3470b8a4648d2384c64b0f3501d623380748e03064c5f046e7870e1a1a0ffc1ff1c3d1b8644d848b0ad1106e28d86050836112236ac467091d1b460c480828d9f08dc11c8a068d97190c3228a5a8d8b161414946a582120842350c33906760b8c907469b9ac634440b28c1e889b1134344422984522752308c6411df917661b8844d1ea917461b3868a8b9308ec2c745c18a8635da23ac45108e916d602083c70d8a026a2c7c6470fb219bc3d1872f116e163a2d7c64723d5160e28886471f1d14f67c28a5d078229ea297c1c703e514b60b68f9a8a0f14f422dc6130d09113e2e3864f1c7d113634883a5074636e4343401388b6004a17dc341217d0a9615282fa888f13843be877f1d661bdc1e680c1016e07ca17cc45d0aa20f3417c84e0886f1d6435883cd016e01ba1fdc46308390fc622c85510a590fae1f991791dce21ca1f3c16d1f563a847cd43e582261b521f1c459211d0f4e0de804f03750e4e0298efe86db1a8c312858c823b04748094005800a0db42e8897a86db172456e436b899e40ca1b4c36906d62fdc1328d6086d709bc1318bf486d3356c5f982691ab10d96026808086bf410c2cf43578c8e39121a6c34d1bb636b41328c68869b141c61682731b250d2e3128e3a860315f42ee859e85ef0c7c1c981291f4905ce32d81730dce1f2a164cfe3071214e4347852310f10ac61168ab8855f152c1af428b88c610e4210426792522462036c06d194e325c14b8ca084ab19cc1d14253950617fc560425183ca3a42125c3132105089634b904a84370b1c39041ff93720fbc62e41f79ef20c720fac6070b41079e304812a83ab47148e18aa4821f199c32287a08187182422340bf8c760cda03ac2e7214901b60368de105363682036c29f0532365a034c6750381017621c905f003e42ba02dc0f71fd5004e1d7908a800b222c6988a72800701740348c7324be00140868c8300d231cc087801318d607d45dd807518de059400180c3017e03941698d6d191601b4357805b1dd501a663c801318d607d45dd807518de059400280e503aa31c401c8003059e31ec1648c75021e3c3c0348f4118da0d6489e8e9083ab000c1678c7b058631dc1ca82c903ce31d2087c00303ea2eec0878c7305860b3c164826518ee31ec63a8c7118f20e540f3410f80ea31bc0018005018e07d45dd8069219a31ec162923710fe31da03ac0050212017663b8003058a31ec16192568007000c63f801318d600140fa845108be11746419091191636046434003800631cc866805c8007004c0fa8bbb212601d463b800300ba004c635800503ea2eec08781f703aa071c6438c6f212231fc79f8683191507de03a8c77002631ac0fa89c71775043e0098c6b000a03940fa8bbb01721c2a03ac003002631ac00280e503ea2eec0848c6f038e1c2a001c01318d6001407281f5177601641348c77021a04246418c6f02ca071c03a87630d5e043c001908080eb004c6358005021231bc0e381f51776059403a410f800a03940fa81ff1775017663d805d18e631f408780090002004c63581d3000a03940fa8bbb03ee31dc0868109190631bc1f781651d7507de087808918da0234640808b18ea00240098c6b000a07d45dd81f7212231bc1c68ea883ef07dc759821b1e4907de0fa8bbb07de00140678b070d5e1da480c8c891e4a31e42da83270c7e1dd427e84271575043e0098c6b03a6001407280cd03ea2eec02c87631dbe1abc3798edb03ee043c63b8c7d000e09bc63890b7043731fc2d287b683ef004c63581d3000a07d45dd8c83212204346378c77071a312a087c00503ea2eec084836480bb004c6358c7b03a6001407281f51776016402e8dff04d231dc0868c8300ea1d8c84086af000607fa03ac005021a320c0098c6b01ca07d45dd80091dca39a463e86b521bd))))) (q (q (q (ReplayFast.packedGroup 6 0x44142af42f789ae0bda190c50d092a04bc1909162840f081c8b242df8526487c16f868686a302b449581bf081a13ca1a3ca5d06a21a348f78351068e1744530850d14d6266c4ed8601047a05242c745d18d1a1924764438f8f4e24221a8ca5d14c2238c1a88a7286a7182405682ba86a329ac286814914e217e43088d8b045a3e4a1a3ca5714c229ac1a38a7114ba468c1e2840f0f3a46042f7434794ae0d1c52e434f8ba20d4a1a3ca690d96052450a8a6b14c229c45398579081e12541e2851520ba1c741a38d8d0ca60d3a191d0830c7d0bde38f8f5285e701d479642ed8c9e184214dc5ff14d5052614d8c6102910a6e3338a608503150c82a414f825e1344555831e829319a450a40d99cce070201fc03f0536085c04c8f050501035e0848e0481931874313865480cb1a5c76b406384c62bca030cc251822098c61e405799963a42012c377074d005e032806322b20ddc00b402199ba2f3c1328cda802f005c010881900c20094609832322a230fa012c025103209a48a88350804b00843ff881901b2019468a8d8f1e0e0c8c6db40218ffe206406c80d7002e3c1c010835104d209bc432402181b2035c40c80171e0e0194031806100422f7c011cbdd04c62f6a010c0d901ae206400b80231e0e06cc0d380210ffe216c032806100ae009460e8c2317d62ef443282f305da02240e68f750d761d8c228880f0ac6202a012c0d901ae206400b80231e0e069c03080c904c62fbc08a81cd00c230e440c8149029e3a9436e8c0f0dd6066427280248193036406b8819002e008c78381a70042216c0308c0d180e2fa417982ed0112073408a8ecb08ba114460a85631821008e3ff881901b2018c0308d0901923c1c011826322c103260b7816904ca32e2011c06300c2456a00bc02310ce005c12488c305ee03245f140d790ce230c3ff82f717c6018c03080231076035c511838e907745443ff881900ca018c0308369242205c40b38d0d04c62f7206bd021019317841a440218ffe206417b885b01ae03240328061114608440f7883b071e00848a883689077216c3ff88a303de035c17b80c904222064031806118022b1c68a802104ca357a1a8c7ff103201941a881691b3e09946db435180ca018c68582651a1d008617b802106a242323ffc2f70ffd209622883cc901f01940308c2908ba308a1c8c6071ffd0e3e0318061193e2f640b18bc885ef0bdc40c432380ca01841378263184d0bde011801717c60bdc12488b1068a0364064806500c20c244ce42f797c60d1446588b1117a216c40c806500c6018453c87c30f9a1aa43a5883b05ee08c418e8323061a04a419f83671f4a0e4217bc81910b60bdc1778825101e07d217bc85b118620ec40c8a790f9a1d2c3e186a90b8a018c030838f05ed230e6388866901f18e440748b190ce22c42ee914891632f8c1a288191076230c45889fb11950e3e0328063061a188c1c74c7180c2101a637c0ad0c120af2636c607131502ce059806e98d73cf440b47938bfe1e4a355c5ff0aee1aaa5f1c06500c62f8c26345b18aee16c262ec26f184d17661b891b30bb12fee7928bfa98b7178432e86730cea413a25ac66d096931162f090d720c925362c0821d0b3917be89487b30bdd01fe025807e928b25144a64c3191c62e42616c6970ad9238e61688e314d6175c4be4c2d94e6484c4c24abb95ae3e4c5514a4b8cf20702093c21d009a049c03f80c71612018445b812702ae0d924c6c087011a323a27bc4f708d22aea4bdc35d1d2125069378ee4824f049c10e804d1612311413080d3028a018445bc4c7188218f42dc47c785de27223cdc3ad18b916e65488f4a824f08742dc87c7024e39bc10e804d00c209840a8824901a6410c8ff41278f8e16e410e8c45152e049c0c38c6a824f1f1c2dc8c45131a087454b87e718d63d8c1a091ff0c7212ec525879b024e32f4660838d196d1e6e6838d27071a347a093c0670f8e311410e87e70b7226340268249152e31ac1a091ff0c7212ec4ea8f6314960c9c13080d300c20914303897b024e15fc792879b1862250425488b719fd2506616894098632ab47ca8ab28f37347468c84a9098a1e6c62d8aae9497292c6968c6d1989292e5258c3114a131b6525895914a2173c7c48d3698d73a6c8ff4c458f8e311262ec05f08be3b723e3cc5d043a1f1c13080d3009a2c2403082490b2e0c6c19384c715223ec262ec1570b710f2e254804507951f1e02687c698b7345c69085ed1a35129e347902a894b18fc25384a498a3131c2508fb0894b12940184c4b899e25b2622c21d1cdd1f1e10e8ebc8b73013475b80cd216e08743e385b70b7247fa3e3c04d1d6e033485b821d0f8e0922618c5cf12b130b61c68d24915b29244568a5088ef115423b448f9fda038424740758d1e01d2610c051049126a62ff89a882cb05940b58cb48f8f17743e34c0b88d6107a601c09318612fde3268fcc97eb08f488d4bf3a2d6000a5e3c6871b721a225ddc08b05823b7a247c10d091d2c1e77c82788e5b02b430490888b9708ec67e85cb0e592bee1c3902a95df3a3431c914e95571aa43ca49cd8cce19a44e64aa58c8233aa542c10309d529ee34389d523ad29e632785cf0cad297e55785fb14f51e563ca874703de297c7444a778afa07d252fca790aad296e29b856c9447327c0b689c782ce) (q (ReplayFast.packedGroup 6 0x27b4804840902fa15aa614c8c520b222ca185c2ad0615303e568879897d3373455749fd8cea2cba4f6c4851fc614e47968f7d099110462088a0092ab19a4332895489db125427649df93fa27b2454c8a913d214544ef44d989be13644964be38c96181439f4ad18cd219945184961846e258255dc20d0255264e334866513252a3673086848497092c19f4a7b9e4a303a4f0cbe9222524de4dc8a0c8bef00c44518a90841f083c2fb91b7129d097e597825f0d0d17de54691b9041f463c107425f85ca0cfa107c25f060e083c7f183870591083e1078abb17c62b4449b896d227e2362107cabb02ae402410785cf9fc63cb41c38616841f083c1188abb17c62b4461485cf0fbd083e55d8157041e17142cf8e5d0a722f8c56885f68b9f27842e791f28bef055c804820f060e17142cf85a30c76160472e85f70ce619ec2a58a7b070e038c8cd8157235930a62e081572012083c2e2893b200624ac49d8581244e2b7e05582449577097c546c20f0b8a15f4889825d1ce647fc20349e195be17ec54645ef827605041af45cd92c644dc4c4425f8b9a083c325857d024217bc24b857d0b8a39cc2cd8fb504bd17be183820f0b8a15f42cd867b0bde194414d8abb1f2627824b1c543201517be10785c50afa166c49d867b0bde083c2e2857d1ce608c44b147778a461dda49cc9390bfa239a49ac93523ea2a8a613c515150530960ab8c40983b167c2d1863921fd2b465688c15989625da568c5cf155b2b442678aac982318ec7454c0f84c20b5c15b4c07803a00ac1af4be394de173c556851115a124de2e7893714162ab45f18ad094df25dc288896c94a738ac4a445d7819a038424645cd8b9a25842e78a6e8b9b175c2e6898084bf192c18385c50b3619ec12f49638b8a166c49d85f70fbe294c2eb896312d9300e26c8aba9803056419f4bf58ffe35725f7cc4919d205ac6b94beb9cf6046a538c38914e12fa60938406916f22dc878474386261d0c8eb4a819e4a42dc15b4a2b8cd228aa4cec1fb0749258e288851512c50dfe1c380e286fb0df41bf80e28e8b0cdc19d837d1fd1174e31e83330995141e15b8c210571097e3a284bc841f194490a85c504be194410785d311c625dc8c7896d20de144426783070b8a2f8c6ce88d90252055c8088c410b7e26742dd42018a0e129c10048b7a072455229dd12508da2fc2107c651242a19444718a81226a2b0410785230a763fcc554453b926614344cf8a068a6f056445b425f9fc614e474084c9066a16fa107c157060e17142638639202216fc29d853704be038c24d80790811080634782010936083a56cc34104492a065668651140e238c56c918f1552133c5404bdf88da22f2540cbdf12662f8c55485271f8629a45e084bf1502466a5efc3070b8a12e40ab90111552131c62085111b3a18d42df85bb0252097c12e846d17be22da5f1c511227d184e30a861301c52ef61bb8bbc933b097c12e846d133a2f7e4068077031528ae3328a2a97bb128424845358a5214d209ac15f026912ce286849509661cc25edc0ad0a5206f25e3c74b14ad14fe34b8ef4844b083487a82250e150d462948350840314fc1004bbd86821132597d1d90d0d083e10780e295571524071449d8a4e416c25e849d01b110ae5558b2f085610a46544b2f9c0210c46554aab995a38242168e0294e314fc344445b8a92116a06cc0d9037d29ae5eb8d911d2129860948a56894f0e1c253407580ea45ea0a4c149092e3e440a44a57a0e243ac6374a3b9c722832511cf73056d24c6498820b01c6040480b49bb91c62eca00bc017180522de00b88b6894b005c25245d9802e176203ac01700e916e600b85b8933b005c6284745802e1d124aec017178d089600b8224889b005c226435f802e0d7a08ec017023924c600b91308913005c2444491802e1242480c0171da1232e00b8f269187005c4ae48bd802e403a458c0171475228e00b904290cf005c9014865802e48921dbc017076d216e00b907e86f7005c1bd483b802e477240cc0171b71203e00b8dde8273005c09c480d802e24c2405c01719851ffe00b89ba88f3005c23c47dd802e44823d7c0171e991eb600b90a08f3b005c8434793802e34aa38fc0172045082e00b820a8e3b005c73a46e1802e3d7a365c0171f89194e00b8fc68c43005c7b74521802e3d82071c01701c5126e00b8e2e8063005c018434f802e126a0a4c14914b90bce290829b802e14e417941498c421a34324829b0292194c3c88a5314d60d3c4ed865d0b8a17244b046538536194c3104655878a2402329c68d0f5918865398a6b0ca60a6c6308a6514c2276c31087dc8ca7449c14d45ef9e5a14e4347880d08ce1b821a7c5ff14ad0d1e72a87b4853729742f7829b142a0d3c34686491d9229ac532899b0c0214440a48bf513b50a6e1a7868d068e052452e8a57053644d453287a71212160c4ed434f869e29ca29ec6091cd914d600b80ad20e232bc4958ecf037d0d3e1a38543142a29741a3853d0a3629ac36581490a6a299428886530c46127c59784ff14e2064c20685f90f5e1f4c3068ee1069d194e4718a5d068e29ac29e853514ca14447c98149206618862fc8a708a6b146c29a453d94ba29ac0a485ef14a6295c539853d1f260a6c82e862122e517be89a83468abf150c89244f38a2a0f143c9861f0c42) (ReplayFast.packedGroup 6 0x179c5e08a75122a1a8c3088e7d0c46193c4ef89a7232626022f3c5cf041e196c3e2812b0fce27144d083bd1b161f7c2e6c23712a9156e3a0855b0ca2179c60e455b8b9e04ac4e2865120a2156c339867b0b9a309448545cd8b9a3122350c1590d411f9e454898713a2362a2e7c5230b9d04f6054813d1569096e12d8a7a8e83181c32890508ae30c4c1c08687165e0b841ae44bb87022fec8be43a98cd2199450e437387021d0a0c8c7f711e63032032c0650602463c1bb819106e60bf43488b2e874347041d343738322181c15b90fd057a02a4792824d03ea18ec6008cc2849b0a1c407857f03e906461bb824d0321092e0d2824a832314fc0c8820f0647157c49a89c5025630f20c8c1910c0e0d043258157096e16820c8c06506460dcc10283410c96055c0c884b700f2168418283a886470c8c1d044b78c722462191c341067a3a3c3f340658ca201941bb87ef0646463c48543238a7e1f245ee870a851315f425b40658ca212ec032419b8a7643140cd886680cb01945f882db05121944325912506ee1a448ec83050afa082407f855f064648bc82844bb8c0e4142126c69106ee2fc416d91d880cb12ec2be81f500c908be6e8921f0b85019625d820f0ae20194095869106ee14ec1bc83a7232a07ec07189c50e810196293857d0c96019410690f50a7e0c941b78375065609341178e5f1cfe0f4a2b8c4bb138a1904348837717e2449429d83790a7e0e9c8ca852b025607b40fd80170e3e038c64a85250ae220823a0d0e50a4a309a2f7c3150e8112ee32889430d220ddc59780d30bce156c31c85ef0975250e32889430bce452a4a1c6511286179c1078e0c92873374095820f0ca20d0424385e71c52179c6fd8dab20a219ec8818c070522379414b855b1c3a18e42bf8c4114ce0cbc7138dd90852098c4a14cdd86ee14fa0c8c2050321063e1a0818e83230d040c84a4394863a4266dd1d3067111361bb844c99b31a447ff4cc592ee144c4b249bd8972242209dc52703ea04ec6ea49a18256264c4e28641137a43bc4d04cc38c0e160445180a91eb133068e689f09973041415e4cb78c0e0af2476c9f11c4227e212dcf2504b6288a26fc8ed09be135c52e4cb594ea099a2adc5e70b3d152e269855a8887152c4ca43f787ee110a27ecfed09fa030a46dc9bd0a2226aa3e3c7c71309201e4bc88db09a225ba133c2671b1503460688093018e034c06a912d1d6e201a26cc47908950a360a488e309b20a32403c307011e201a221c40b02910bb67c0893f0885099e1768266947f26bc51f833e845f08bc31f4cb18126023c06380d321b9201e03684af100d32b606e8389165d08be117834e98473e0473882b89433175c7f648f38fee308c1318c388f8f1f1c528430b80a20c2a378c4dd11e5152e3018a188647152c37883228bff17fc4be43798d220de481548f589ae23d263bc395165d244e5448a7d09a2244a4c0c98112ee31dc4b646ab878a1aaa2ffc5ff12c932a623f83fa8e5b14a4396461995c617e456e44499cb21122146c149090e0a32207c40f0c3128ce33486651465329e71e824d0d0d28fe260832d0d11151e2a38a3e9827304c48442578072095a650cbf319b1325e30f8c5c89b313646c54c91944e144450f4c59a3d22ae42868aa2959f37b42548ce6954331644e446559206195448344a5803e00bc04a84a50841298e5318aa1159d244648885ff12653176321909691ab235449e4c099812239a62cc60115b9305e2468400981318044994c058912170a5eec10d08ca122a521c1e509911c0e5218c0518b21c0a3dcc7b917ba00c209bc111026e10f25e6cc09182e33b25e5cbcb04c62f3254fc3ef153d12de25b867b0b41304e4968471122120266e281691a2116a640485a90b56381a404cdbf0b4e372a146ca9315660a3456b47238e46202460982691b3d1c8e6db8c5d1b1d1c1e07882c305ea1c8c359870721911c0e6028702991f042c2464c8b952e0cea54fc3df1aad1e8e32287d90f460f0c2c6862b20b923867c988e09253055c49448e1953e29722b5c56b11c12fd64518bf486db195c3e187c50f3e0db2644c093190f023c86c4c858a3a068c28043519c4204a41a84c838126023c15d4a5f94be1e6255ac07700a927b64f691e70a1a2ad2438d0e510e1273e2fe898e9397272c28889ce99031814757922691db137c48448eb91d6133c47642f18af217e411d82f098ff15f46ae40d798de035c1a94c7d857640fc15e4c7b81061c442c891e08277050409d88a298f319946c54c778c9e0daa4cbc5fd132d2aae291829a8b9f0a6c06a85ce8dfb152c555423f8dfa08fa09ac0f7026920ee070883a98e3039c63844f3899e13ca1a3c529068d11de07c84768f43039c3d0434b8c3a0d2a06dc45301b5183e07b860e98eb177488942078a46081a428c10b10a129c63478a70931b02244c64c738cca434a1b6c64306d91fce01687f286d714441b542c981aa0b221dbd1b3076d20ee06a883a98e301047ef477585ae1dd21a5c66b06950fc60e583f087cb05bc1f24c5181ea492a02dc1cb00b5036e0e580da8be7143c2f9460f88a2183a625c669223503261078d8b01922a62624c20f187b245453a8d8a921b0f0c1e0890c984f21c46c54c03841e184254fc6511805137e26984df123927b68f38a9e8ad7143461344098b9e))) (q (q (ReplayFast.packedGroup 6 0x7c8388bdb0232024406b80ab114607d206bcc6f05aa007c5ed89d10c96068c27e822a818714a4061862109fd007e657801f16aa27440bb80d7015a14a44ce8e190e5905de00f820303f202b4294841b125624040bb828522f905de1d9802d01b205dc263401f803e181c3258565195d007e4e889691256007c2128caf13a214a4595885108f6276a00fc9d11256181c016801f076646c410880dd221614d24edc99d01ad2746294864b0a79271e118874b14c1270e23c8cae937b191c3328c730c5a398a25ac647219d12c609784b509611b4608186d093374154798897f865a13224b3c1ff029125866eb8df904d2318a4a5c5b705ca42da49dc96713ca08dc4d149218092314c723490989f647ea1f1c3af085a0f8c490809a8b63193c2d890aa8e7b1cf4650486981163f423cac8a3127517de1238b59029f252c0a7921722ee26420a7c97f242e270a09dc64b0d224612032c14f14e6083c0a78a7313b617dc50a830f00ca08c47798d670e5e1f3432b822d14ca238426e89bc80cb17dc50a814f00ca28dc4ed814914e621a409e89090f2a04ec5f18a5d14ca23848ae865b02522f1c3e64909827a0c3c7798d670e5e1f345778657045a23823cac99b12c2276a2fbc149029e29cc43485f7027a45fc630819f0f2917de0a4864b22fa0c4c2fb88230d1e181c32c902e8bef45f410f917f033e0c4c0a4886909be090c09544df8c9617da032c149029e29cc3258691230a019411889db10d21fbc48489c7142a3bcc39787cd0cb6137426f913314c9271e348917d062619642c2902e936f453c09e47958156181445185a08bb319bc8a186108723148c8038531086a15a20a7c14f13b50e3e4aa86de829f053c50a8391146e449c1c74391868617621c7c68d071e2994346814f142a0e0434381490c5e29748be83911cee4272317c511025e13443ca831f8d521dcc18f414f8d1a21a44ed830f0c5e29944178909134e463c51b8a5d0a22053a4d3c343089918be4348aaa863f0c7c317916293430bbc11b82a11ef227ba487c90f14912676121824100610f261ec83c88eff165c5f243c98d7e1d4c76d83ad0f6e0f242d2877e932f07040de8119216125c62778a3a924f191c69448ff926a14c428b8c2c8443130411042b3a4520acc723411b8236423223ac3d908e920a636d8eb308ba20a41dd4435886a249a46fc8ff12e2237a4c0c1dd03be4152222c16f088a05a465d4161958e327c4c0816102da2f624c0cc9f138e2f224b8c2ef11cd25ae4d582ef147923fe17788fe92ab038479d41d9838207640df46a58d4a037478349439cb21072498cf811972020a48cc2d9189d231e42088c91056191c4ff487d90fa17ec463490f92fa0bbc4e042fb850e0bea02ac0550b41243632586390afe1a863ff86a10061241e3038581048216821a7c639136e0d3a0ecc1d90d4923de18b8efa8673051419c48f58af631ca479c33d1d1e41344ea85b717cd23ae4cb8a4c80ab015445148dd94260a8452748d3a42a178c6d048d18606238c2f48da091532b5c410c51115650bae175896b0a1a25c2175c50b05d51f9e11d90988f4b47b45004779948a144451e474185de263a11cc2391d8e252211cc239047a253a39ec00317e60a7c67046558caa234411d88dc8e533964211437586ea2672378cad70a262a4a355c6690cca23da340c6430a2a1aaa2c6ca030a2227ca256c58d0c4e12b43d24655847a234a2f7c601151d173e049808f057112b63bc84ac86330a1c18c448189023a1a2a2c5451ff917368338e908b0b1a441b883850cb23d545ef86868ad723ac26b84dd13d1156e4fa89f08a9717a45d945258de223d450d4503848e0342253c3c30a950db6320836d0c3e187486d43a3921e245c1df890686f3243432a4323954a1874314872885f716142f741d18bba2782062c1d101890b2607b873c83370384164419581e20652068d18f01a204f419182ff17e20b6c0cd91250d220ddc17d86fd0052023c881867b18f90c8e5f882db060a043408283f70ca20a3620185e881a31a441bb813d05f614ec8928bf10ca214fc1d383a3232a12340fd801722fa03441bc871f01c629a415a80190a4a182c72d8cd922061424201828c81a304f410783770d2246548928bf1074e07ec00b917d0a7614fc17d86510bc6034407182e5064629a415b82b50cf606cc7c084af12aa157c25f8cb486470ddc348853f05f6083c3058cd90645034600c80d08697070408c8bd68513415c4a4420b8696325c308419785ce0e9a09ec13d0afa07d409e8197092e0a220cbc13d0602156c26f80650ca2156c1a4813d0afa16840cb867b0ce62714107864b0242082c2538bc11891129e09e857d0c9614e47f1856b0dda127c281420b88b619441a481970b9a129c5388539220624c41059035233e107c4b18a6a8ab704f4180855b0b9d17364e287e71b161f7c2e689928b9f2714126812b0b8231222adc8e1049b14e4808415181520aea09ec5cf0c0e156c0328651049a07d412d863b0b0204f41a487f7066d04f60fa863b0c7232c409e874111461c240a8833f0d0241223fbc387157a288a3a0c1f50b0218ec31c8607027a228c0a88bf9067e06c455e82ba849b173c2ad80650ca22bd41c0917d049a04f4311c3490975173e8c785ce8bcf08dc6cc45cf8b9e083c320812b138a) (ReplayFast.packedGroup 6 0x57469f8be1018a37043f98ca88387016c6e1810d1ac6070c10dc00702ba04346b1805b1b86036c64c8115183e20240ed8dc502de337c01f8db1022e08440d3838b1a7e095c6dd89af0d8220ec6d78c8f10ca3f0c6e5908d1b12269410d4257821a358c08a8c1f000e057440481db06ee084201fc10d1ac600fc7ea805b1b8604346b181c38ac626c201fc10d1ac6045460f88091b8a05bc66f811703b6036c64c80e700b6370c0ae80071836069c6dd89af1a7e20ec3d78c8f1b5e3f0c01f908d1b11045602d8dc3021a358c0e185631b8e37140ae8dbd022a0ffc6e48dbf23561d643a88ee9213e337c8958d8883ef3ba46b141c3821a358c0e18ee919bd070e6e2805b1b8636f40868d63000e04a40b18d1103b6414c0e186750a5207dc6e085d7120107de6e280db1932057421688fd1ca6244a0e1c129021a358c6e281631a2220448d7844c81b704346b18ec501b5016e02d815d1f02016c0868d6301b7036c0d98cde81b7036c60f405b80b636f20afc93511a9029e76d80a680b7016c64c411582ba045202dc05b1b8904360ae8007021a307c0e18d1102be3a6466f41d5886216d20e1c10d183e001c6e2816d00f6337a08ac0070105036e0b78dc48133045468840078132370c6de800701b6307c8b386af1d66029e0e18dbe813f069c6b1400781b636f400380991b8636fc22880a71b8a0cc43f18dbb013e3262053cdbd0132370c6df80cf0196033434d871f193210c405340fd90e61ad437c8d70813f0a8404c8dc301ca03ec07f80fd183e36c46b1838d039237140ea8001013d07562aa81711e8e21ca003c0071b79027e02c8c5103a9001e6e280db183e001c64c80fd1ac605c404f40079b8a02646e18dbd000e016e3f18dbe800f016c06380cf000e03340fb8d630f5a36c406d8c1f0542230414a829f053236248178dae83ef36f406d8c1f1b8a00d415088730d621af404c8c651b85036e6df8dc51b7a040c6b180fb193202646e184311bba183a053c0991b86039423a876d1db6070a04fc0fb183e36fc15080e5007601bc35780991b863acc0e140078132370c6e380070a9e3712003cdc71b7e001c64c809f1ac6040c60f8035021236c405380991b86114c15080e500b611cc38a876b134a1af43dd8295053207da02dc09900b6370a04fc08700be02646e182a1059202646e1845301b6307c0828db1058236bc175876b0d7a02646e180e5019a016c04e8d89205e0a5404f40db8132370c22982a101ca036c3b6805b08e5036e01a82a10d660bf2053cdcb014e36c40848d63054202646e187d70ed21e3c06d40a7810e017c04c8dc305420394163847705921dac6b186bd0206307c01a809b00b710c46de40079b7e371c0038dc71b820ec407e8d63039603fc6d8805f0132370c22982a101ca016c6d786991775016e6e080ff01f602646e180cd00b6029c154902e814f307c4d282571b11016e1d880991b86114c15087ea800f03fc6d880991b86114c15080e5000e1abc35c8eb30ee2016c23984770756109c6058dca800f03fc6d880991b86114c15080071ded016e15080991b86114c1e6400781fa358c02f80991b86114c150876d0ed23b6c003885900b5001e07f8db1019e2d7c1638dcb000e107c89b84a4800f03fc6d882c11b5e0b1c6e580fb183e02646e180a707f236f44d2800685fb21cc6e242eb8542026477b8dc28543026412acdc31b8a08f61f08dbe83ef0fe46d7410d82e2371204ccdc501ca043408381011932042c6b18dbd183e00d41f9887303ee1ac435e8db1019a1e8404c8daf052a40ba0fcc3591b5d07de35886bd1b623dd46c441d58ed220d20cecb210cf905de324868d0f21030e3d280c3052a04ac0ce80c30ef232440bb89a114dd06761de8a6f027606740fc8a590f4906763d2819d1152192c34a9185077906760fc8509033a3ab4454419d9152030c11e829502563244187817704fe06741b38fb2833b0674174834304a9067618780c3047a07dc1504177955e144456940c3871e030c0ea83b3077a236c4e882eb13d9030e46d83bd076614240ba853d0fde2fc423d863502ee02b430482ff05fa0e6c5ed8e1b033a030c20c8a6c88f71fbc881844c87670ecc1de41bf837e09ec81843b3871e11ec41083b288f70ecc23d88da85d719b4175447b89fe144433689f113f629ba1d9c38f11b613fc27e847b15aa075463083b30b1a0c3c44787e488f70e3c46d854108f61de22a0c4ff09fa2bd42a2823118de31640d190f117b615043c942eb8ab627ec17545458cda13bc630855a88f7236c27f866d08f6272c4fd895288f70e3c46d84ff015a13f4284866d0a8a156c277823108f515161c788db09fe13f4284866d093e15942a2823112e217042b545458a8a151c304835318de0b543d78fed1d0d159629a84ef04620d4c637841b05aa04b41154535861e196c67d8d67138e1f3227fc01f03f113f610788a888f70d4c20d827b0252295c0df903b0e8d106e39887271dc20c3c1a98c6f04f60ba41aa8ecd032607b45ed43b394421444514438f91b617441de4203930208420fccaa90a222b320bbcc6f0ede447206bc34d071e12ba00fc01f20e22f6c08c809113a202b406b8353223a26746578f1f08363fb48b88e9081af007c8388bdb02320244056864b01ae267420d892b1cb20d6c7de908281af)) (q (ReplayFast.packedGroup 6 0x139469f8d1106fa0692009c04119be37146de84a91b8e00546e08035000e004c6e588830d963264048842d1992044c69f40138082371c0f58007014e11943ce81ed00260e7c3294013802a37046d785ed1b7a001c6d880af07fe395c6c4907d0e2e1d9c7ab8012815f36bc16680151b8217b46de8dc91b7e0f742d38532814f37146e180151b82010466f8dbf1b7a10a406284291c29025e1ec845100fb0eec37287611f7d005600a8dc71b8a36fc0208cdf012e34fc089803500b636f200ac041002a36f466f80971a7e044c21380351b8a3e6c36c87551c2a36fa00acdbd09ee11a40208cdf012e34fc08980151932371401a8b5f1f361b4c374807d1ac606dc210850109ca06640e681cf1a223ee46dd407d8082337c6e280971a7e044c01a8f9b0dae07141f38dc3014e07a403e4097812e370c6e28015193236f40208cdf095201140578d110352358c2aa8134815f02bc6e384fb08d2025400381a506261d12062c7530eda183a057c0971b86005464c8dc5006a153c0d48d63039603dc0f986fb0ee208f43eb4097802a326404b8dc70872118c6e281a91ac6107c2a8804119be00d41d58dbd1b7e12a41ed8446812f13ec14540158082001c04b80151ac603140088dc7015e34fc0f289010aba405c2eb40af802a358c0628dc70022371403e81e9014e1b5c05740a78dee029a04cc0991a7d005600a8c1f006a37146df83e9102e1ad43c086b10ea21abc759804119be36f425483ad22762f5427183cb08be171c2d840159b7a36fc6e2801501da34440208cdf01b600447288dc681db37140208cdf006a05f46de90530be100566df8dc50082337c01a83d7002211bc1ff8dbd1b9212a400a8d1101da371c8d5875d0f02083c27140ed82fa214433190530183083c48f40159b7e0eb40208cdf0952017c0f6803d010e00d40038b5d16c2044406d8dc703be03b489d8bd5018216a421e8137002a005c36e86e5062236bc3a88783042e0f2c22784e281db12a401e87590eba1d443c083c709c2144c219855881b71fb473591aa818b371401a80e9039615440f986f71b7a3b6c8d58dbe8023370c6de801107da3712008cdc31b7a00d40208cdf1b8a319435f86d701da12a47cd801103a902de0208cdf028e1b7435e8891085a36f2057c04119be044c01a8dc51f3636f2053c1c5000e24040538dcb1b8a36f40208cdf022600d47cd86d31d66086c6df40a7806a0b6c1738db100f636ea04cc3e51b7901f60208d1119be044c01a8dbd1f363e0c369407b81ea1d6a02dd1ab14fe3e6a027c03b10e5010602d8041193200d46de804f1b8606cc6b181ad1a7e07142a680f703e6029c37b404f9b7a010464c81b31ac606b469f81c500b6153401a804f183e00ec07781f30dee1acc88b806e809f010464c804f00b6001c5af8dbf00f611fc21f807d1c8e05e4264407b9b7a0eb46e2805f008232640d98d63035a34fc0e28089009e016c0038b5f015e02dc62982ad2152391c6c48daf1b8e011c10b91ab0eb21a7403d8098816f0a542a68035000e2d7c6d880f503e61bdc76d86ff2356371c15984651c8e362424582ab008e0ffc6d78dc9243a085c7ce409f87d23712020c0411b7901fe0e3852f022a1bca020c04101ce03a40fb8c1e80833714003807f1a2202dc04f8d3f0082016c2a6803507e6095c6798c71102e109c6e18dc10d6a118c37c87bd1ac6158c61584c2816f01fc6888007034e358c6df83db016e109c218842d1b86370403d8c1f07d6371c27d8a86816f010401a800704ae027e03d8c1e80ff016c112809f0eba01fc6df409f80b6153401a8e690df23afc297809f1a7d01fe1d683db0082153401a91a723560f441e691a11b86371c2d280c108be37042b18dcb1ac635f414a881b1b620a645e98dae80b700d40038b5f00fe0f5c06d8dbd0386031421384391932010412b8c1f07fe01ec6e48dbf1a220eb402d809b0d7e1aec76d882920f6371c6e5867f0869016e03f80db006a0f5c0628427038610e464c8dbd0082095c60f8dbf1b8a001c03d8d11016e03a489d8d630eba069c734805a84af205c0738fdc818b036c06281c28437117c89d41c39b8a001c10d807b183e370403f83d7006a36fc0e18dc100fe036c6df84571b7a001c10d807b183e00ec02c808d07ae023c0d981ad1ac634fc077887307d607143578dc70ec611940f482bf01c5086e6888dc11b7a01fc1eb80351b7e46843ac875d0d7a39a475f8d3f034e06b46b18c99008203a46f141c3807e326206dc0db1b79045675986db079a004477240db822a358c774800700fe04546b181c31a22370c01a8c1f22ce1abc36d80da822b01fc00381151a22070e03d8402822b071c6e18dc5006a3eac37a86bd18ca32640d6895f1a7d01fe03f8dbd1b8a307c086c3f300c901fe003807e81b73afc0d38d3e818b001c231848c80b73afc69f403f8762115c3f58816806b001c0ae810d1ac6016c6e18115183e371440481db007e00d4108865f1216125c41d8f86806b04346b1805b1b86045460f8dc502de337c0ae8b5f2266069c5f085631b8e159c69f80db193200d407390351b7a0f8c6e0843507f500fe0868d63022a307c6e2816f19be069c01f8db1021a358c08a8c1f1012076c02d8dc3043611f400381c30f3a36bc16085631b8e15346e2816f19be036c64c80e700b2) (ReplayFast.packedGroup 6 0xbc4a68049019e037c236819b17ea19cc33d90a7202229ac108919e8097452c1818f450dbe2fc2022c045009631a41378dac809709d41388c1880931a44172837723b101166fe8c4304e6368a021cbf10605010618187751f9e0e54400401590020d3406b82db073a31da009c00f0026489c09e8015006b024c04780350c0e0aea01ac307011e024c85d806d1055005600a800f008200d41a44041802a0d0400985a30cf63fcc913914b1e72167c2c0863b002a010475b8f97003607041cb804306ba157c06c404395760a42020c1031e72265a01fcbcd0e7a268a00ac015006b01dc009835f02a6128a00ac013002a167c2d183010b0219cc4ea8a970d0d00567c08013244e04f4007859f0b46452c33d8ff3132e005490e8984802b0c0c1cc80be8027005403c8013024e31d4026803f0f2a00d42048c1708ce100201fc04d024e00a404990e10c0e321c8ff8341182100d600a80790026049c63a804d11461e542cd8673006900f64e2864f180500d620486850a92305a00ac013009a3adc06388a30b3619ec7f9909f1f02265a009c04d0c960046013802b0a6d003e787865d0ce6003c620859a801f47e43308c5b0cba101c0078695030220447c08068801f012c0c38142800f003c6b1804119be00d46df80070022004c0be8dbd1b8a03b482984a907fe372433080c0802736fc60f809f0082337c01b8011002a37046df83b100be003c6b1808d006a2d7c01f91a1086e32643b08e9f03521ae469f8073140a044c078869d026636c41198ff71b120144629401184aa003c6b180111932370c003803d01e6004a01ec0151b8236fc8d087610d72003c6b180111932001c0208cdf006a2814009cf7b183d001e009804119be344408880151b8236fc1d8845700be003c6b1808d00b21b743b286bd082610540038dc709d234fc0d48c99007a026c07580a10d3a36c414a821304fa46a46d740079a22004c02c86dd0d7a1bac0218045000e34fa022c00f1ac6010466f80910352206464c8db1007a03ac04d4007801e358c0ef8007002e36bc0208cdf02223f2c3418dba808736fc00a8dc10762115c688801300920f5402c86dd0eca10542bd841323420f5c022804119be044402f808d000e2d745b08dcb0b5a17ac2758d8900861a7410c805b09ce34fa02dc05f002a3704046804119be04441d880430d3a010466f80431d3e1af40078d63006a06a40998c99046a028202ccd110082337c01a814a8093010466f80350eba39a40a540459a2236fc00a8dc10082337c01a8c1f006e446402291a08027344400a8dc11b7e36f42168013193101163ae87611cd21ae4059843c8027010466f8111002a370422b800f1ac600d40d48d3f1b8a07341ed8f9b022a1b4a007c035001e072c0098dc301ee154c0f986f70026370c6df804507c23712022c0151b820ec476d8013104a370a009c045002a37046de800f08b2072c046804119be371425480a7183e016469f805b09ca01ec02481a520a6004c01a8da9120501ee00a8dc11b7a003c0208cdf09520ebc01a83d705f236fa02dcdc500b61df40208cdf001e36f42548551006a004c270405b802a3704007878f07e1016608984e90a5a382c8c64045808a3444007852b002a010466f805b022634fc0f080591236069202dcdbd001e010466f80351b7e016c6e24045802a37046de804119be003c0a38045183e02dc64c856f0082337c08880151b82116401a83d700fa36fa022ce690d6a02d40208cdf1b7a011401a8067223201ba02cc091000e0afc07184671b960b4c16681f91b75003e00a8dc1001e115c6df40498082337c6e284a903da00546e080351a2206340888711018a3262007cdbd1b8a003c009c3db1b7d003e0078dcb002636ec0e48dc51b8e00546e0808d0082337c0038049183e00dc07780590596005c0f280988093003c6e580131b7637146e380151b82010466f800716be012406d807b058a0b2c6d88017054a07946c48d3f022601fc3718dc91b7a162c1d7852d07961d5436c407f9b8e003c6e58007002636ec02480db00f60b2c00b81e91a22371401a8dc30aaa01fc6df40499b8e11b46e281ed0082337c01a8b5f01ee03a407a8dc3193236c404780491196205462981e503d237246bc818d124236242d18dbd216a162c6c284a9122d01ee0078dcb002636ec6e281c9002a370404686c90d7a1d8c379813519323b7c3a9803500f63eac6d88dc3102a37240578dbc826b07240208cdf006a0044680807b03e20a546d8838b1035003e0078dbc80b3016474a8872801f003c06dc05f1b7d03162168cc8801f00546e0808d1b8a004c6dd81c905a6029c60f804119be003c0628c9901d210b48c586c8818b0f5c2b7400f802a37040468dc5002636ec0e482d3014e307c00780f701d203d46e18c991b6220546e480af0e9e3acc1ee8dbe815f00546e083af0082337c254804507960f1c2c5842706163622007c0151b8202340e482d3014e307c1d7804119be12a402280351dbe1b2481286d70ea61c4c37983c7084e10b464c80491e720a5403d8f9b1b62003c85482831b5d029e02c83f301de3a5402740139b8a371c00a8dc10082337c00381eb014e11943ce8daf1b7a011425483af0026307c02c83f301de013c35786b10d661d343a883c7085a326404786cb1b9621a420b81c5038e)))) (q (q (ReplayFast.packedGroup 6 0x27140e48d8a83c300744ea81e6839f0c0c029804d00a200743e381e10b82073c8eb90b71e4a275406e897b03cf1a1c33a8392839f055c0ae863d062641241288ab3039e30fc6528d1d18d6354a0e7c1e7159e12a40e741e7800632f46638c6b179d073e6a78c37194634640e79145102d07861a48de91bce339461a84a902de247a0eac65b0f861aa418681e6839b192c8cb81cd15223a4c30381d5221a42dc1998327063507568cb81cd206e1284157802f18ea07540f084c280db0c7403641e7863a017a0f0cc750c96048481b8e9309420abc54883130a86094436687f303c219d449741e18c0e1a1c3848bd31846100c40288cb245507565f88bd3048a074629d86910c96216c30383a10571073632581210ffe00c431f821d1a5e0cfc260912483970c6409541c58f8e07120e4c0c113bd07163ec8e450e3623744cc409b8c323da400f9198807f081432f812b1f02427c77482ed093a034401f809b02be32520e1cb1b0cf906fe10e8c20836f3e04774899683374234565801f17c905b61f4806480431c8c0b68020809731ec33d804a83330af402687ce831b2f9484641798f262572011c021088a05e40b18022804300845e5826f04d2335a0bcc44522b505d616d891882e726047e041539de6289a035c2ef00d607bc13c870f1d09052e8dd841e828f007c09e413f826a23c209bc64706ae312c33782e904621ce46cd82b6826b08ec02d413389b6135455141158a461c22089c0451895016e099811512ae035c0898cc500b604a44a7838122fa313c8f9827b0c1a26f44c1413381ae044c662805b0252253c4c2820f23e60c8a08ac0d70226331402d8129129e19a418791f31cc5044e0898115130a1a340898115130a19244a7805b0252255c187866901ae3f0c0618ec914a6398a08ac95700b604a44a780d712ee4574107896d19f604fc26e88d88227016c094894f01ae25dc0f381130f222fdc324896d0186430c4c2411381ae1a4408981771309044e4a7895900b604a406b89770ca245744b6813f11b20d2426e81ef0e920d9c189820f067205ca02dc05b0a4e12fc02dc0d70186253c089898512da04544ac8c150c8e083c32d87c30f9a1f143b987870e9604cc45b89730cce1a8c8f9805b025504ce4c2820f0cb61f0c354894f12ae12d47798231026604f42ff4133929e2614107895712b214d45294115929e044c4c280d712da3054061820f0cb61f0c35487330ee61e1c08a8957133e12d477988d90462081406880590a5225240dd829d2061045606b8175218a04ac4b981931306016c8ea8964822720bc46c896d129e035c4bb868d0c5e256440e89a681eb143c276401180360042027c3f3009d03ce02f8a0e81df21c406140ed98ce1362075c63d147d03a631984b681b709a438340d983a20c0206bc81d1555033e1df8064818b127c32486930a2e0e4428240c18c82176205bc7730f0e016a05ac5fb21d902ce3468570815f237c46c40a7960e3bca050c237160e464a04fc3491915026e4748991025e26b204cc68d22da0e041898a3e80ff225c41c8875109a143c625407d829e2d3a022c655008901ee388899680ef364445e4069841e195a02fca0d231e01a4208820f13e201b44fc850d0cce190432d87c30f32017c4dc406980d201dc30380690c96208a03bc20f231e27c403689f90a1a199c4e7807680db01ec506866500da24dc107918f13e2278c28a84111b1501ee506866500da24dc107918f13e2278c28a8077845a1842036d18f13e201b420884d7125223c2036c06900da007c0fe406d841e196c3e187b10e66274c50686650a3601a48c789f1003e017c4c7827f12c610342fa861f0c5a0dac1aa8701140101a6503906d00da01a4032406da31e27c4269865b0f861e7c6b28a0c80d341b40348a01140e463c4f8865100da010c03b88f109ae0bdc32d89e30f861dcc3c39135198223b44fc84ab00b501de034824d140101b656c8697231e27c447882f713c608343e84069a31e27c428884cf041e28346bf8c7880bf28346bf801f139d00567a2801480b712541a840598a5202b40df835280970d9449840498486137a022c8e511de08dc46b40438086091c1818049121e27044be8a07046e01141a48d9f116a12e455484cf15562b32024c04b008608e4024898f15b613ba024c0430096016411c82470606180402d89d7107e1d041058d9911a6234428480490691016e021804b20ad0166144894e8097083c02140458606243c2f3897c8087272418187c7048e053c46988d11b320d24021830720de2d345509061115a0114284804984020122022c9851c6e45bc625827b06ce41cc51a40438606091c3e3814f169a23444698aa1008a2b7402185090f8e0c0c6cc8349119e0802022c303048e1f1c0a78d99069201240228adc809312e406140458606091c3e3814f169a2a84021c58f141d01068c88ad2806b25e45238ad5137e28a44d08a02802b1a44182837b1fcd004e0098406801f489c09e800f130a0c048a58013006a192c020849f0a86010c181801500923f82021c4af04520112020c60d1312150c339868b0b3a01042c08a97095d00d68a580350c1a010c0079227027a00d4306914b002612bc86b868706560ddc3e38c351bd609cc6cc4035801e489c09e80350026012c257804505ca275430b801d0056) (q (ReplayFast.packedGroup 6 0x35c3f4402d9d2200b408c8f0720e21072077c0dd0b9903ae06f80cd01d2186c8bd40df81d2032407580df03ca077c0f4898d17b6251a075c0e9019a03242e88d6b011a021c0458c9d131a3a44015868d05bd03360bb80c9011a021c06680eb068a32aa066c0e9019a032404380ef000603a4046808b193a26341ac898d0c920224046808701161a3482a8c4f231e14ac30680c317fa19f40d58c9301fa1fd43f885f30ff903f604680871f5d03be0648649011a021c04580eb193a26341ad8359050a03bc3468131165d03be07580c9131a06bc0468087011632741ac82870c920214407814101862ff4346867c81d703a4066c42108d20332074c649231e030c3468bfd19a903263248089011a022c05680c50d1a03a4075851d19aa0aac5fe883d1a96030c40291bb1a9a311c6a38129085e032442140eb81d21a3406280ad0112023404580eb01de3ffc15591bd1a9503be0618089011603f4077886f108e26a441940ef8112023433380ef205103f6044808b10d621144d4883081df190c3c580ef20d220b2077c78d0e721e2c3218c3320d2210a075c0e90d1a02b4044808d01d6212c4508895106e31346198bfd0e6e3ffc3c59029110d03ae07480c5015a241c3468089011a022c8de82df1a9503a68bf80c58d1a031206bc1a50c9233c4265894301be200a066d169084503160d681b10c9219f425f80c317f901d603a8693231e033203ac5230d26035c4c58bfd00ea45941038569018a069c0d9898d09ee1a7c28f9034818b148c349856920a621ec28a850f0a62220203ac98b018a035c0748523010a158c03a40e9890a148c349854d0ada447c07481ad01d60ffc32e40eb87ae03ac27d8909076a13dc08c916d04a103ae00080b9011a021c6598c9301fa2f0a074d0172452311430540d781ae20f2062c83d0d26262c5fe80e9230e03148c7887b0a2a143c44040e9a3f217144c58bfd010e022c0748515231e221c40f88630782164a074c87b01af1a4c3248347104e214c044808b1d0608dc06b40cd8c92262c7648bfd111a145443d40c98e6a30ca05fc65f119902ae328820f20ae03ca04fcf1b057901fe6b5842108d60c5c2e98c0480db19ec1248c8280ab1c0c032403f8472270201ec159062e00ac04f886c806b362c314806c806309946d34023a3ee2f5a007d197001e2bd4868803106ce0ddc4248b5501de21f4011885f1082215c4638607026d00c600780d3006246244fe8b2a8063465c00790d115ea233c011c87d01b203bc4248307027a08c4308864f00fd003e009830100621a441bb8bf1165e0b9400783410679003e018855f00260ddc1808691165e1f5465681d1001e2fc429d86df0c96008c33d85a1074e400c0da813b0356470447b85d7007e0152011c03106ee1a445f8801306022cbc17280eb089a157c3ea9075122a32b40e8800f0a761b7c892852b232e192c7f98ab702760e9c33e813d138a108456b81ed0b2a40dc090863f01e61ffc128830d06521a9c0618e63221204a449e8023100d00c60098301232e00c41a48035007a04ac00983010062465c1a48035007a192c05581210b4219cc3028cad0d122cbc2a18251019a084488f40ab80260c040189197069200d432586390b0215fc07480bf0d4205640ad920f13aa0334343868b042219d42a1825107a500f60fa860704b602fa01ac03100260c048cb8367070200d430389070fed00d600785c5069200d47e180c3007a02ac5688266815724e4020848311d500d6181813d006a1f1c01e8d990a2624ea01eca3306061f1c5bb803c8063004c18081570062310426385a10c7a19cc12f403182ae40241c3838901c601e40188402807b46643e381c51c8a2762018c01302ae40241c4838701c617041c0891506ce465c23c8a190202131c26484b9027a32dc249852b01862adc8cc87c71c8a28e2009c01301560e04018802b0c960074111802f10162f5c1bb8907231e0e241c3803d02ae423406484031f023bc40dc40c988f243a482f81b8807b16642e28031043a31d4055838106ee241c325801d044600bc4058315232e463c55b80c307120e1c1b3823106760d2480480e300f22034240818b0252271448a81c501920c8c01e89de823b196c3e187cb0d521e5c2ab811b82a62802018c11b232e463c55b80c301560ddc1c4838707020d9c118811d031e073448a81d50062090c00989c50b8a177413381c48063192c09084df039200c20eac9c315bd0736325849f0a863ee426241c98c7a0cc481b8d6b099504760558389070e055c80480e300f220340c5411b80a60474366918f01560ddc8cb864b031e046a055c0ab0b2e004a0c7c231031e03cc09580c3039207340e7d1cf133e24e20e6c0c3189614943ef41c9818628cc55991991896289c2d788fa831f15f42c0824306922432055c1cd003a0134029905301561a445f891250abe063c29591970462192c06c89d501d618fc18681c901e6057c49e8ab306422b220e4c30d0186083c49a865b0f861f2c3548797063a23c4500855703da2fbc19481608157014c8298243003a192c0908231232e0f5c06c81cf041e02ac1a481c9126a07520e4cd2f19b6275434540ab87ae465c32581210486014c82980d9039e083c02685c102ae062c0e481e1067e0c4c05541c98e86399a055c0c3048608c448a80ab007a) (ReplayFast.packedGroup 6 0x1a344b9805d136608dc4178925002601fc55c91ef00d501fe29c899a80bb27e4417892500ba2b04346918f153618bc08a8ab880bb463c44f805d0a120a6c061405d93f2004c8c78a9b0786017455c914d124a135409a84b080bb004c02e85d500b501764fc918f1536004c26683c30b1201742f787a313661744129405d8786189433584ac8027004c564806500ba27e43c48ac3232e2b044b9889f224e28942e582f304a5017632f8ab9231e2a6c520868d13f2394c31783451249004e02e8065002627e444f820f224e2ef455c8ac512e6249400784dd05e22b02009c01313f21a4409d87ef158224944b980ab14b2267c4d9873b1535004e512807f01a22a0c55c8513113e27e41188c4b0026094a03fc89f1555017603f808713f22894032805d05621a3c04680b11582022c4fc40b1827a08c4058408d9506094c30181151365017651289f9011a094c09e823100ba02c6779872f0f9a01a2046ca831572144c6258231027a2b04045c9fb00b5021e03f808713f22894520889f011a083c8c78a9b0a6a133c5558ab8810f01fc4fc8a2500ca4624561820f0c9e195c3e186a91de608c4043800e80ff02c4045801f0162022c0a4889f062645f4142807e816302c4046c20f011902c61dc808a811b27e44d990571581022e032808b224e083c5608ab9150613cc54a408ba24e003a044c33f02f605fc0e040878d1e192c4db813d0c7615fc2208dd315190216189858480b301643568a5680ff0e144e1405d8562003a016c12f063d004659e8e40801b0f84032400b87b60192004c12900b10006462800101be463c046808b01863632000c8b3001222fc00087c30f621c64046808b118a20f4074857b104e17d42fd801f10f5002600087c3001222cc399800d002245fc1898e5f09261e1c044808d001614ac27c84f51139002e1898e5f010a1e1c3998a8b0256072c1a7800a802300b405f838b0ca2033402e8e5f069226bc6e8801080bb15f418a822f005a02fc1c586510692004604480870116351464d81a9035a35a46718f8102d630ba006c57d0c961ccc044808701160e041c380cd001a397c1158fb9064a326c6a281a9035a3e045e8400d870e0e241c0857d001a127c06b400d805a02fc1c586510112022c4db8e7f1d6a0d246a2400b81120234446883d205230cc44e90f110a5002600087c302ae12e466587870112023402e889c800300b410780690cb6193c45f80df1782000418980090016003463f88e0801b00b403288a11c5a204a005c02d001e12e445084cf110d00260168009001e0362004c90518fe41da000c02d017e0e2c034864f0ca202c400680bd017202ec044808b000200240058d451a920cbc1a483d519f2057480a4009805a01a43278009001703ac33880108013002c05d8089011a021c0458c8d1a9634f414582591a8e35246a687570e1900066e88001001203741c3824a801306946e8829310aa00ac5eb833e80033744004802d00d2193c45f807f051e1b14000861b0b85000614a800b000202ec044808d131a34ec6a082a704b235443828263047d01fe01680690c9e22fc05880bd017202ec044808d01c20b5430a80ef1a7635446a082630fc23552004c02d00d2193c45f807f0012087c6e88c5f1d6a487c55e82a901ba0384125898d01df400c2e1400981be00b4034864f041e196c0778671001200460d280111485002601680bf0716194400480bd017202240468087011635146468d4b100a0d246a38d4d1a9205740ab83ed128233e2077c02d00d2193c45f8089011a021c045845b01d62cd46468d4b1f523a4c212407f805a01a432788bf0cea2bec75a807f01d706942518a6a80ff19e401680690c9e22fc0428089011a021c0458c8d1a96014421d807f0e51037e0428aaa81b31fe426e88a0817f0364459883d026a00b406c88b3041e02fc46240d981b2037c01680e3845a01a206cc05b01be00b44528e2d14f2019406c88be81bf21743e187b101c630a206bc7870e66022404680d701d630cc06f40eb8f0e1ccc4228c3301ad038e07187c30e32192c042831320ea0dbc41e88c501d2209c14380eb048632fc40740eb828e00b2074c087011617f403a82a281c7214c3e187331866017c01640dfa052211a06bc089011a20c48148832819b23c461988f8817f36d43d9905880eb08dc02d405da0522232016c8cd017e01d4016812b00b903260998064818b04bc551405d805a1a3406491bb018a017482a903d194e0e2404280e30112022c3f48d450e3e03ec07f832d06561f0202ec0d7018a00b406480cd0fd21a3432480890116463c0618bfd238234e404580890fd20a046a38c4f0d1a19243d38f8117da022c0448d450fd202c405e80b90176374c02e8e610652352454f903502ca1b1a06bc0c5005a032406687e9237602140f58543237a02941bf40cd8d1a329a062c68d005a329c06491bb018a033427d81e50b9903368dd868d0c9241540f18cd50b99031606480c50cf62ff406180cd09f6094408c84be819b46ec3248085010e022c82a917b207a078c40185cd0342326c1928e59029641142488616819300b43468089011a022c0648ca71a95032601680c50d1a0234043808b194e3272016c0e9019a0324016898d034a037c264402da376037c06680e9019203ac3f480ef01ae447478f802c81af))) (q (q (ReplayFast.packedGroup 6 0xb5c324864d0cee0c1464188c302be2e3a02fc0890b8a0b5c127806d05d2192c324815502ae056c49e88f100b6017c11d8231008a1fec06889c30bd1017e49e805b04ee017a044c089065e0552044c02700da19e432586330ce2192432686770c6a2e44183820f20de238c55985bb0d9a24f409781c306ea232c0db840480fb192c324824700f9021631a84c703022c3a036c6370c9201b416c82d71a5d01b6325864900863fb47b882950c9218d43668349114e2e345c587bf171101ae31988cb0b85009e32586490bc6009a02cc6790ce2282479740278c96192490a805917220e543388d9100b200540358b91072a009c338806d10b501ae32586490bed0166013864b0ce2192490a89551e3e2e441a4815d02ae2ccc0bc8b45038e053473486b500d60b6c46588ab1ee201645828b1107ae205a035c67117721a1c34286e70656148437e8b6d175e0394168845500d500563268014804f19e432586370c921934049809501a6035418390c11b2a2b945ba8bab0c2e431c5dc85ed117623244448a0d109e2264457864f061e009a03bc14f162901664ba8064808304a402c403d88921cb201ad18f0029009e24a8026805b0e04697401580be1f0c04880c3002a1904020808d003e00b401e83a914bd00b60468041003e04f4118805f0f861aa41078091018600b4630811b00ee133c01a402d811a010400f813d0462017c3e186a9041e0244061808507020234020801f027a0904016809122fa0c4c05c84bb23920aa42b882610cea0222046c041012200540468c61014a29a404880c300be1f0c32091df0f31029600a8091008202348be91c918c20c4c1c28af500be1f0c3b980c30c82270c0a480a523be02ac058909b155d02c63b9879f23ca359456240ab9546129c55c40a5802a0244020808d15ea45f48e48313070a270c630805f0f86030c328864123c6298c05287991b9a02dc56040a5954e02dc55f408d8ca2023405280f3041e2aa45248a2d01562b32052c08d041e194456880a501e6222c2fc8aaf15a628c4055c4cf0a69029602f87c3018646fa046c05f0f86083c061864114d202343cc836d0cd219941d483c5142d023651587988083190404880c300be1f0c0958041011a2b6c3cc408d932602ac5154041812204ac56880910c82030c02f87c30f32024409586510186017c3e180f3011a1aa40208ef30462003c640406993de016a020c069132900b6048802d0256017c3e180c30ca20104079805f0f861dcc10781cf1b16189c1d491630d550106061856b008212d4292402d812224d400a8651005a029405c8622814b0244061805f0f861dcc0168c610162083c0528d8a8163199c3138665153227dc8b18922814b1944079887f133e2fa2016c091002a030c05280b10cd600b2058c05f0f86190460740a5814a024402f87c30d52083c061801f027a08c403b8034814b024402f87c30d52083c06180a5003e04f4118808580ee0212052c91501220054061802d80be1f0c10786510c821e640798a69113621fc0168535143d0246291829b0a4642f4881408d80be1f0c354820f027a08c4058808c810b19043cc808d139901de49b8ef31369009e2868630804b22141b891b3010a04aa00acfc900ee00543488377004a0c4c32c80b9165d0096348801500ee029409e824105be44942958377231e36440e887ef0122009c43e8024814b04ec00a4077802a157c03b87b5122a0ddc5f88fc9001e18147e180a5068223ca052c0c3041e19444828d8b039e03ca020c041099e473a03bcfc90abe005409e87b521c63a4c56591250fde14ac12889c5004a149c1c98bf4804b005409e8231211a01dc0f68025061606e203bc20f01860474061856b18961492036c68908da1a1a00bc34b037900562af86910a760ddc8928bf1002e43d4106853f224e29c4059885b002a140a00bc7ef231e029400b8029003201b48814017814a449403b81fb17e2082400b87ef0a76194440c8613223a178c068848d016a3e342054077814a1fbc5f883770a761a447fa80b300ed02968c7805f0f961e5c3e186a9224a14ac3f78bf106ee14ec2af86910a0604ac29480bb220602f41d380b3002b14a479980150e3a02947868250817b030c0f689350aad02ee4a2811a816b2a141fb40b385b6065a012c691004902c64c38ef3088500f6189864b007a3214376403d8c0e00f41218151007a090c09e80b10f0e02d4315917f0166064c53e8ab11c662a7205ac27b007a090c09e8a990f6202d201ec03d15ea02f4451857506262a643d8819f06c609ec05ac0bb18da030c05a864714bd02d64ee8a0d016a279a01ecaf5017a228c2bf85810162194409c803c817b0c4c57a864b120e16e2058c0b1048629da058c313016215f457a864b0f7102ee53e8ab1016a2a7205cc0b10afa0c4c57a864b017216e2058c24105f501a62fe8a3080bf463c0718069041e196c02f80b111c1017e107865b01c6030c02f80bb099e2b34107865b099e016c3f38ad28177017c0618aa9041e016c3f38aae80d301a411680690c9e083c556865a8173090c8ab813c816302c4303910c816301a411680b1041e196c32888e1001e010a058c7ef1f92083c49a865a811b030430e86291c7d00060009152811700043cd408780023cd2035c0011c2d01760f181e520a9004e32f8a4113f2) (ReplayFast.packedGroup 6 0x2c141e48afe8073006402d8037806e00e45788269168d00e61378062806f005c57b8b4b04ca2d6a013c019002e192c32485e3242a2c145c28b6d04d2016a00cc0170c96192433b80190bc648547928b05170a009c01b8b59056e09bc4a44037802e192c33b821d006d009e3258295048e005c5c28b59052e2dd200cc019000e009c2db8975080a0192013c0070c9618cc324828d0b75006600380170cf2192c33b8027170200e40df8b7d089600645864039802e009c57b8b4b04e6016a013c0a5000e2c0433c864b0cee016c1388af1037e112c5738afd003310c41078026800f0064055800680330224003c635012202d4003864b0c9200645d98b570172178a00cc08d016a0f5c01c8007002e024c023801900e201bc02786af00e62d2c62b8b4680e70f5c00b80b116b60994039404f802e3acc75c809d009e02da04ec01716962d1c5a48269177d01c61eb80710d5e3acc75c809d07ae005c05980b796fe2d6c5be83ad04ca02da059c3d7009f09bc919804f17aa2d9200cc007016a00e40468093008e0f5c00c832b00de01c43578eb317162f545c44071802e21cc59d80b1166d01be08587dc80330b8c1eb80170cee0adc03886af00de0f5c43980170cf2192c324867701622cec0ee871f029e006402140b184de457a038c0170cee0adc1eb8eb3013a01c45b88bd516e502761eb8b5317aa2d42038ceb307ae005c0388b7f17aa2df2038c3d70c96192413780f105820a5c03886b70e4a0bd41c58042812702d420385a50d85024623284c2811b00e431a84c7065a2be2027c01716fe48cc5b34039809e169400380b507ae00e45788b5316ae011c5a880b300df005c5a580f118ae01bc5a38169169e0cbc5924039809e005c338803915ee2c140488263011a2bca048c039016a2c1457e804f15fe005c57b83d70b4a02445798fa124650246338808d8b6e1a1a01cc0b507ae013c2d280170c9619c4324803901222dfc5d38b9504de03c416280710d5e1adc75c872524662d9c2db8ba9032a02745b98ba501260b7437083a7011a2d02048c039009e02d405c83d70b4a005c203809116fa09bc07880710d5e3acc75c923316ca16dc3d58ba0812300e41eb85a5002e0eb405d8b7b012209945bc8b5b0b6e2e1c22f83cf0ec21ae44398b3b01620b4c00b808b03a60cbc594409180720f5c2d2801700e61abc7598eb9079e02dc22f8b5b0b6e2e1a039c3d7002e01c4439807301222cec0b781b3163102ee1d6803907ae169413780f100e21abc75983d081730f5c2d2801717662c0c5c18ba3007209bc0788b9d00e20eb43578eb31d720f3c22f8bb50b6e2dac05bc2151e0102d632586490a9601942b0806507e60fa45cd4087825a0672027c04f000e1b0c5db8b9903ae2c145ac8039002e2e1413782c501e22ecc5d383e908ba021a058c091036604b458c409d83ae11840434091802e03c40738b0c809f11940038017008e1b0c5cf8b05170a2d64078826f009e042c7288563091a0f5c21380710d621af43a8809d162220145d583af078e19e43388677176612a40d9819c809f005c3618b85160a001c5ac826f01e22e645cf80470c9619c43248b45074e013c35b8725011b3ddc14a8042809f01c40278090808f023457e804715e1025600b826d04d62bda003c007012a02ae2e28406807716ac5704007812a02ac0038406806f141c12340078c6a001c0a284c6800f192432580070bc61694123829521aa005c33c86330ce2193433b8037031a48b481080b502ba06142e18b27013e087c88e8b291646119c06d8101091a15b41c686cb165900de324864b000e178c2d2809507ae00dc58e8b130076005c58c832f01622c5a01bc6490c96001c2f190d5002e18cc338803706920554196832f074e170c08581db0c2500de324864b000e178c2d2809507ae18d42638037002e0cbc05b8b6501622df205bc037002e0cbc05b8b6b01622e0a05bc32f02fe00dc3258247052a005c25480b716762d6c02786af0d623ae435e8a2f1a022dbc78b8b0c816f05fc3268341065e0cb40588a3d16c60e3459c40ab812a0f5c003864b0c922bfc57e8b05075a178c58185a501562bac43b80b58c9619340bd818c8157192c12380170c9a19dc09683d115d21d740c690211cd2057404f8ebf035a2bb204ac36100ca0224582809501210226325864911c5001e5c480170c9619245bc8af9007602ac5c885e90bc60f5c2d28b8b171e02240038c5701671abc7598bd48113005c5bc80f10cf219c433b894b01122e4c0e1845f02de2182058c26905863a8c62b40ab802e2de4052c27500b502561fe83f3173d02465ce83f51765023601d803916a102260298b0880032cc45a18bad16d62e5c5d18b1f01ee0b3c228800080db2e5c1958b8e80d7060c449405f8b7e4852013c6491525006607680d0802f017c01386330b7e18dc02f8017066e02240ad80270c9618cc32486350b86130c16d91cb0bd201ac0828ed900324932035c05f004e02240ad81570cf21934881806b0805005e044806d072a005c57c8105161d005e036836f07320e54044815902ae2cfc33c86490c9a2e3c4498171233a24f447f80168113017c03686371e260cea02fc635098e017c0ae864d065e05640448b4f211a224a044c0890c96192411885e9066a01b4338832f074a04240ad805f02ba)) (q (ReplayFast.packedGroup 6 0x3cc01e809700f219a418791110112463c03d802d001e04d401a400f804a15340074025812202140208025053501067e48084807b005403e402789be0922012c025004e17ec0384025816e199c2848527156e1f4c3c28025004e01ec07a8070804f14a404440258a52022429480790a56009401e8527004e02da016c0cf0091009e013802d00f500f62918084804b148c012800f0069009628480b70cce19d434483670cf600942c4808d008603cc09b807c805b033c7954015802a1ed2013c0bf00f5009600a804d02550056012803500e245fc8be8193017209ec00a80270cea149c853852b0079009e012803500e245fc0c980b922fa09ec00a8027003200b43068ff10a56463c01e4027802a45fc05c81930702009401a80710af219cc01390a6807b17e401e40158c1214a40208014809302fc795403d821e0294045402d8d1e009401a80710bf215e432180b9010e31ca013c6870a56183406040258c0e00b401380b7004a3d52016c607009a03cc00f8073017a0094016917d1fe209ec01e8a77012900f630680870c8e23d4038402d8c0e013401691c922e100b61218241017a0094024802d0afa0c4c01e402d84820984189802c8093181c06380d30b9e3d541844025804a007c05a86070092023c05480a3009a1bf48e48383076d0126068801f016a181c02680490199034600f80888093241c3038c8901a20c4c8bf8a77033e0122068c37306910336303842b090e443425d40bd817245fa055c0ab0745011e3858129008d02d623480bc808f083434b80b5008e0e9a060c4f10111011e52a87c9041a148c0dd81e50d2e296c0238c53003604044338cf6816b29543e481010d2e148c1068a5b21ea0dea036c06d016a12f2043c50b0a1e021a032c3df00c902fe2668064817b139421040bb89ca3a42009c531002502e60d18012816f147400940b58a32004a059c49f002502c603f8172815b01fc10140ab8b120de2052c50f081d027e2a1801280831824020409d88e2019201ac03515b9026e01a893c812f00d43784095806a2b82049c0350fb5024601a88ce811b00d4528408b806a29f2044c0351525021e01a8a88810b00d456b407d806a28d203dc035156501e601a8f6880ef04bc61d4073806a026a038c03515c501be01a89c880db1264009406b80a642c2003cc4b0462001a031c1870b21017e0ff840300c9002677987310462002202cd13500250006000918280a700045f5404f80020882026c0011045011e00087768083000439f403d800216e201dc0010b6500e600088b0806f000476440338002390a013c0011cd90066000867c802f000431f401580020c4c09580ad18c200f2009c013006a2b22003c041083500161e180648003055400280070cf219c400a83ff000206040be8573006d000600386330002001400a86490c96005c33b83ff0bc6170c09386791f02112c15e80430a060cbc03e4015802a000400386790c9619c4324864d0cee00640db912f242a021a00cc001000e192c319864903022e442dd9214800b192c324836111c6006400380050ef6005433c86710cee021a002c00100ca0054325864906c244bc0028ba707c22eba00ac015004e000432586330c92178c2e1832f171d009e3258649004e26ec1b0802787ae00045da801717060b1c59880070c9618cc324801507fe2e8c5ce8bad01f2178c2d285c30116074c03640158c922ecc32592150002005c5c18bb3000e18cc2de812716ae09c402d4001800e19dc01380010c96091c026901b0c6a005c04f8eed098a001c01386770002192c123804d2036005c04f8eed01f6435409386370d960cfa000c047025a00e400a8047117204a40198027000e005c32586490cee2d5c5d983ff175a2e8c5ce814f057a0adc07d8f671f023bb41708b4302ba2cc40e38111012e2ec436580010b6e2a0201cc047002a009c00380170c9219342e2804f17062d5c01d827112de2544097893d065606241a0803912b5013e096804680772dac5d986330c922e8c2df803a808f001c33c864d008e06dc33b8017009e0af400a864b0c9201da027c0471f02001a023c027000e18d47604033800e15bc00380270066061c0238a4a806700cc023c0270da2001a01cc017172e2e0c1c68b428067001c33c864d00f5009e01380330072001c03c808480732e3c324864d02bd00de003864d0c6a00dc2638893022e42c201bc00717122e3c1ff8b8d0cf219c432686770c6a01ac59f8555154612a478481c28067009c003803317162e3403283d9171100ce08386d4804f009c33c86710ae6001c0818635161e131a013c0070c9618cc324801907fe2e4402f800700320ffc5c8830705ca016424d40198c9619242f486490c9630c2003c05b004e0064003864b0c9200dc019803915e602541468b048073192c326826916d200e40ae818d162e05bc5b540398b4a2d948b386af1d661edc5b340338066005c00c8027000e2e045b78b5b16fa169400b8b7f0f6e089c3af4033800e005c3258039048e087c78b82952036014c0198b8115ee2c345be8b1908620fbc460816f170500ce02d8039043e406c019864b048e0a5478b8019000e1924023827504d22da45858b6516da401421883c916cd011e00380391e2e016c10f901b0066192c1238295003219245808af315ce2bf404a90050862) (ReplayFast.packedGroup 6 0xa804d009201a4003800100820254001800500120584046810b12cd002600a800100d20cb4194805900da130401d4005802a000402480950046001c0268f81012e020c01780cb003606e401c8056800700540008049012a2bec011804d000600147c0806301060d940048878800b0054024800115f6002c038807b009a0014045800300b6025403480410046001c03f9053010e01cc00c80ab182602dc0188be50175002e00a8003009a016c0248001012a01a4020800700fe001482980870156121c6098df080070054011804d11f2016c478804900020254034804100fe171401e807d048e01140538d9f00ce05b40c84001802a008c03485c5009a0004478805b11f20c3c005800300ce025c010807d0142239a005c015000a008c026800700d2012401e808b00f602640448073001e006405b80bb0056005c3bf8c7c80070054000802300d2171402680030462002c12380350151002e00a804d000223c401188f9000608c47798005231e016c03f8069010e002c01a84871826258400e80051259002e00a8005231e030c026800111e2191c0144003802a00148c780c3009a0004478802311f2191c0018087001600b40148ef3027e24ca005c003010e01fc02d8005090e0032001c015009a000402d806900fa000c01a800a80070054002918f0186008c026800111f223c4604811280030054000804d012e027c0464001802a001c0348005009a00043238013231e030c00f80271f0224fc0318021037200e4012805b00062a8c02189ab010a0042001c12f006e000a00fc01f004f00fc02d401f802a001c0268f81004215744e24013802a0004003804d003e3e042ae8013138a008600a8007009a414c03280631f021c84025802d0331004e0039053004600140098a2703de00ca009c0c3187601dc02a8012803f00540038005009a01d403f8161007201cc0dc801f0042016a00fc015065a01b419480268003007c000402780a205640278026803f001450081ef003d000600a80051402008c00380690b8a013402d89d3141619a4000803f1f02414c0dc855d13e200e44f18025013a1a040168a06807f017c000c015000e01fc034804d127e01840b08369065a00e4037806d037213040004039802a0174011832d023e1bbc036403799a633343f18cce80530054011804d11f219a4488872a804701fc03483130702023c03780590c7200ec5e2917c800f00548c7804d005200b40c68049012a40d48e3807f0b0e014c047919d05be001c04382b501260aec04c808100462cba003c015009a01fc014802d009202548c791c7206a161c0478005018604a456d80370d56001a01bc015005200b48c7804d00920254035803d00fe063402d872315b6471c81a8587011e0014061812900d21714568803f0072249c0234029802a01348c7800500fe0124014805f00f2121c005803703360244064809a81030054002804d01160224917407f802a0cac034805905ca16dc0248b2e80e70054002804d0116026404481b880cb00540268f810cf6265a031c09900e5018604c8070800300140808051091a021c000400f8cf6003a01fc6cf007d01560f78042808f280426889ea807331742e485771415005e0928123002d007605f891c8013002400e8015005f0134040402980c60052004d18f0011002e051800b00ca30fa004c055014a179402a80a500c200ac014801d1146017c08080090b4201fc2439017049a471a004c02f00aa017c01c8599001100e64838047025500be02a805f019600ac017801d005202942f288a3007202cc05d918f002a01340a18061020206e2054c03d11e2016c47c80910146029c005806580ca37da052c02900560074244825d014a00542e1868312fd029612e801d005e00a43ff802b09120cfc00b84c100d9002e005810d1871028e61b8def02da37ca04fc10b00bd0186085810300bd0036030800d0e45026e391805a80c325840c8816d00c101fe30285e4806331540188dce800b01fc002409982ea001202ec05d0009003e00781d8812f003c0588004812b177c002409382960012048c00f015d023e04c8004811b001400780ac8117003c3524089801e3dc2043c5d100090216007896a80fb003c46f407b801e3c7a03cc00f091d01d600787a880e7003c4554071801e3fb2037d1db000901b682a800480d32ffc0024059989e0012026c345000901263468004808f1a4c0024043801e28f2020c5db000900f60078302806b17840024033801e284200cc037038200640549078805b465c00240259a06360c0b1816719a1007e00789d6802b3cc4002400d801a0642009c0c51401003e32f8004801300144c58033090d001e4788045124d00168c7801500fa19a400280c3001e01ec32280730cde1cbc39c8007001203ca003c005000e00d403e80c300e603cc0498c4a800f01cc03d8645001e01f400280c3003e19a401280f2800b003c0038697230e003c01a80f3000e1a5c023807b002a01f4385820d002612cc3e88004800f01cc03d808d001e00b4079801500fa001c079807b005a01cc62580f300ea01ba016c0c30a1a0162012c6a31cfa01a4037400f804a00f4334807901e6003c016807b0b06026c04f80b3209100b600780250a9a03cc01e809700f219a41878e63025201b2007c0250a9a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27600 : (runProg 6 (evenMask 217) (s27600,get4 s27600 0) p27600).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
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
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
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
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h28 h30 h56 h64 h78 h84 h90 h91 h94 h98 h99 h107 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u27 := (R u91 Z1341 91)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s27600 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4040 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z791,(R (R (R Z5400 u56 56) u90 90) u120 120),Z791,Z791⟩,⟨(R (R (R Z1865 u98 98) u99 99) u108 108),(R Z6789 u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108),(R (R (R Z1865 u98 98) u99 99) u108 108)⟩,⟨(R u62 Z2790 62),(R (R Z7742 u28 28) u98 98),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R Z191 u84 84),Z4559,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1044,Z5726,Z1044,Z1044⟩,⟨Z2069,Z6895,Z2069,Z2069⟩,(R u127 Z3247 127)⟩,⟨⟨(R u71 Z364 71),Z4838,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z6010,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2344 u125 125),(R Z7195 u99 99),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3495⟩,⟨⟨Z580,(R (R (R Z5184 u56 56) u84 84) u120 120),Z580,Z580⟩,⟨(R u127 (R u91 Z1592 91) 127),Z6514,(R u127 (R u91 Z1592 91) 127),(R u127 (R u91 Z1592 91) 127)⟩,⟨(R u121 Z2542 121),(R (R Z7470 u99 99) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4228,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z845 65),Z5549,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z6810 u98 98),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2940 57),(R Z7825 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z272 u14 14),Z4651,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨(R Z1098 u30 30),Z5769,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6980,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3322⟩,⟨⟨(R u65 Z427 65),Z4876,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1312 u28 28),Z6162,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2388 126),Z7247,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3546⟩,⟨⟨(R u78 Z632 78),(R (R Z5265 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1653 u94 94),(R Z6626 u98 98),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2611 u98 98),Z7520,(R Z2611 u98 98),(R Z2611 u98 98)⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4308 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z897,(R (R Z5629 u56 56) u120 120),Z897,Z897⟩,⟨(R Z1971 u98 98),Z6837,(R Z1971 u98 98),(R Z1971 u98 98)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u7 Z315 7),(R (R Z4700 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1132 7),(R (R Z5825 u56 56) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2228 107),Z7044,(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3376⟩,⟨⟨(R u78 Z484 78),(R Z5061 u84 84),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u91 Z1426 91),(R Z6322 u99 99),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u107 Z2438 107),Z7326,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3611⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R (R Z5300 u56 56) u120 120),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1724,(R Z6724 u99 99),Z1724,Z1724⟩,⟨(R (R Z2664 u99 99) u123 123),(R Z7591 u28 28),(R (R Z2664 u99 99) u123 123),(R (R Z2664 u99 99) u123 123)⟩,Z3854⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4474,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z966 u84 84),(R (R Z5684 u56 56) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),(R Z6870 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R Z3121 u108 108) u123 123)⟩,⟨⟨(R u71 Z332 71),Z4776,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R (R Z5866 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2264 u43 43),Z7107,(R Z2264 u43 43),(R Z2264 u43 43)⟩,Z3427⟩,⟨⟨Z548,(R (R (R Z5135 u56 56) u84 84) u120 120),Z548,Z548⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z6411 u28 28),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2488,Z7412,Z2488,Z2488⟩,Z3651⟩,⟨⟨(R u71 Z742 71),(R (R Z5369 u90 90) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1823,(R Z6754 u28 28),Z1823,Z1823⟩,⟨Z2706,Z7641,Z2706,Z2706⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4126 u84 84) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u78 Z798 78),(R Z5406 u90 90),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R (R Z1869 u99 99) u108 108),(R Z6796 u28 28),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u126 Z2818 126),(R Z7754 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4576 u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1060,Z5736,Z1060,Z1060⟩,⟨Z2078,Z6899,Z2078,Z2078⟩,(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z368 71),(R (R Z4846 u56 56) u120 120),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6046,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2348,Z7202,Z2348,Z2348⟩,Z3503⟩,⟨⟨Z589,(R Z5201 u90 90),Z589,Z589⟩,⟨(R u127 (R u91 Z1598 91) 127),(R (R Z6538 u28 28) u98 98),(R u127 (R u91 Z1598 91) 127),(R u127 (R u91 Z1598 91) 127)⟩,⟨Z2560,(R Z7491 u28 28),Z2560,Z2560⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4244 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z853 65),Z5570,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,Z6815,Z1925,Z1925⟩,⟨(R u57 Z2944 57),(R Z7844 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u78 Z290 78),Z4665,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1108,(R (R Z5776 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2151,(R (R Z6993 u28 28) u98 98),Z2151,Z2151⟩,Z3333⟩,⟨⟨Z440,Z4884,Z440,Z440⟩,⟨(R u91 Z1370 91),Z6190,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u126 (R u78 Z2394 78) 126),(R (R Z7265 u98 98) u99 99),(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,Z3564⟩,⟨⟨(R u78 Z680 78),(R Z5273 u117 117),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1658 u94 94),(R Z6650 u99 99),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2620,(R (R Z7548 u99 99) u108 108),Z2620,Z2620⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4392,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5640 u56 56) u120 120),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1975 u98 98),(R (R Z6844 u28 28) u108 108),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u71 Z319 71),(R Z4716 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1141 7),(R (R Z5835 u56 56) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),Z7069,(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2240 u99 99) 107) u108 108) u123 123)⟩,Z3384⟩,⟨⟨(R Z515 u43 43),(R (R (R Z5070 u56 56) u84 84) u120 120),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),Z6354,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u127 (R u107 Z2444 107) 127),(R Z7336 u99 99),(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,Z3616⟩,⟨⟨(R u7 Z713 7),(R (R Z5310 u56 56) u120 120),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,Z6733,Z1735,Z1735⟩,⟨Z2669,(R Z7595 u28 28),Z2669,Z2669⟩,Z3862⟩⟩,⟨⟨⟨Z160,(R (R Z4504 u56 56) u120 120),Z160,Z160⟩,⟨Z976,Z5693,Z976,Z976⟩,⟨(R u71 Z2018 71),Z6883,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u7 Z336 7),Z4782,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,Z5958,Z1182,Z1182⟩,⟨Z2310,(R (R Z7133 u28 28) u108 108),Z2310,Z2310⟩,Z3441⟩,⟨⟨Z555,(R Z5149 u84 84),Z555,Z555⟩,⟨(R Z1574 u27 27),Z6430,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2501 u108 108),(R Z7424 u28 28),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3689⟩,⟨⟨(R u71 Z749 71),(R Z5375 u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1827,Z6765,Z1827,Z1827⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z7693 u28 28) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,(R Z3978 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4162 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z809,(R (R Z5518 u56 56) u120 120),Z809,Z809⟩,⟨Z1885,Z6801,Z1885,Z1885⟩,⟨(R (R Z2850 u56 56) u63 63),(R (R (R Z7799 u98 98) u99 99) u108 108),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4582,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1074 u117 117),(R Z5748 u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2082 u120 120),(R Z6939 u99 99),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u1 Z389 1),(R (R Z4856 u56 56) u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1244 57),Z6094,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2360 62),(R Z7217 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3512⟩,⟨⟨(R Z597 u108 108),(R Z5206 u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6562 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z7499,Z2585,Z2585⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4275 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z864,(R (R (R Z5581 u56 56) u117 117) u120 120),Z864,Z864⟩,⟨Z1937,(R Z6822 u99 99),Z1937,Z1937⟩,(R u57 Z2948 57)⟩,⟨⟨(R u7 Z302 7),(R (R Z4682 u56 56) u120 120),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1118,(R Z5784 u117 117),Z1118,Z1118⟩,⟨Z2160,(R Z7017 u99 99),Z2160,Z2160⟩,Z3352⟩,⟨⟨Z460,(R Z4890 u117 117),Z460,Z460⟩,⟨(R u91 Z1379 91),(R Z6218 u108 108),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u107 Z2428 107),(R (R Z7274 u99 99) u108 108),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3589⟩,⟨⟨(R u78 Z687 78),(R Z5288 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u1 Z1672 1),(R Z6690 u108 108),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2635,(R Z7578 u28 28),Z2635,Z2635⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4410 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z938 u27 27),(R (R Z5650 u56 56) u120 120),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u7 Z1984 7),(R (R Z6856 u98 98) u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3071⟩,⟨⟨(R u71 Z324 71),(R Z4751 u84 84),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),(R (R Z5844 u56 56) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2255,Z7077,Z2255,Z2255⟩,Z3390⟩,⟨⟨(R u91 Z522 91),(R (R Z5086 u84 84) u90 90),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R Z1469 u30 30),(R Z6370 u98 98),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2461,Z7347,Z2461,Z2461⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R (R Z5336 u90 90) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1789 u43 43),(R Z6738 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2680,(R (R Z7608 u98 98) u108 108),Z2680,Z2680⟩,Z3868⟩⟩,⟨⟨⟨Z164,Z4524,Z164,Z164⟩,⟨Z983,(R (R (R Z5702 u56 56) u117 117) u120 120),Z983,Z983⟩,⟨Z2041,Z6887,Z2041,Z2041⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z340 7),(R (R (R Z4796 u56 56) u90 90) u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1196,Z5974,Z1196,Z1196⟩,⟨Z2319,(R (R Z7148 u98 98) u108 108),Z2319,Z2319⟩,Z3447⟩,⟨⟨Z564,(R Z5165 u84 84),Z564,Z564⟩,⟨(R u127 Z1583 127),(R Z6462 u98 98),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2505 u108 108),(R (R Z7446 u28 28) u99 99),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3696⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5379 u56 56) u90 90) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1832,(R Z6772 u99 99),Z1832,Z1832⟩,⟨Z2741,(R Z7707 u98 98),Z2741,Z2741⟩,Z4007⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4178 u56 56) u84 84) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z819 1),(R (R Z5539 u56 56) u120 120),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1899,Z6805,Z1899,Z1899⟩,⟨(R u57 Z2935 57),(R (R Z7808 u98 98) u108 108),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4636 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1079,(R Z5764 u117 117),Z1079,Z1079⟩,⟨(R u121 Z2115 121),(R Z6961 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3317⟩,⟨⟨(R u65 Z418 65),Z4863,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z6126,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2380 126),(R Z7240 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3528⟩,⟨⟨(R Z621 u14 14),Z5245,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1640,Z6594,Z1640,Z1640⟩,⟨Z2599,(R Z7512 u28 28),Z2599,Z2599⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4296 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z877,Z5606,Z877,Z877⟩,⟨Z1954,(R Z6832 u99 99),Z1954,Z1954⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z308 7),Z4688,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1126 u94 94),(R (R Z5820 u56 56) u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2185 u108 108),Z7039,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3359⟩,⟨⟨(R u78 Z467 78),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R u91 Z1390 91) u123 123),Z6298,(R (R u91 Z1390 91) u123 123),(R (R u91 Z1390 91) u123 123)⟩,⟨(R u127 (R u107 Z2433 107) 127),Z7295,(R u127 (R u107 Z2433 107) 127),(R u127 (R u107 Z2433 107) 127)⟩,Z3596⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5293,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1713,Z6710,Z1713,Z1713⟩,⟨Z2652,Z7586,Z2652,Z2652⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4422,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z943 u27 27),Z5665,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u7 Z1992 7),(R Z6861 u98 98),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4765 u56 56) u84 84) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1163 71),(R (R Z5854 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2259,Z7083,Z2259,Z2259⟩,Z3420⟩,⟨⟨(R u107 (R u91 Z535 91) 107),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨Z1487,Z6394,Z1487,Z1487⟩,⟨(R Z2478 u64 64),Z7398,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3644⟩,⟨⟨(R u71 Z733 71),(R Z5350 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,Z6749,Z1819,Z1819⟩,⟨(R Z2689 u56 56),(R Z7628 u108 108),(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3876⟩⟩,⟨⟨⟨Z185,(R (R Z4542 u56 56) u120 120),Z185,Z185⟩,⟨(R Z996 u28 28),(R Z5713 u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2057,(R Z6891 u28 28),Z2057,Z2057⟩,(R u126 Z3205 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z4823 u56 56) u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1206 u56 56),(R Z5990 u28 28),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2334,Z7176,Z2334,Z2334⟩,Z3472⟩,⟨⟨Z574,(R Z5176 u84 84),Z574,Z574⟩,⟨(R u127 Z1588 127),(R Z6494 u28 28),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u57 Z2512 57),(R Z7463 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3713⟩,⟨⟨(R u78 Z785 78),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1836,(R Z6783 u28 28),Z1836,Z1836⟩,⟨(R u62 Z2777 62),(R Z7723 u108 108),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z4027⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4042,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u78 Z795 78),(R Z5401 u90 90),(R u78 Z795 78),(R u78 Z795 78)⟩,⟨(R (R (R Z1866 u98 98) u99 99) u108 108),Z6793,(R (R (R Z1866 u98 98) u99 99) u108 108),(R (R (R Z1866 u98 98) u99 99) u108 108)⟩,⟨(R u62 Z2792 62),(R (R Z7743 u28 28) u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R Z192 u84 84),Z4562,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1046,(R (R Z5729 u56 56) u120 120),Z1046,Z1046⟩,⟨Z2071,Z6896,Z2071,Z2071⟩,(R u127 Z3257 127)⟩,⟨⟨(R u71 Z365 71),Z4839,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z6014 u108 108),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2345 u125 125),Z7197,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3498⟩,⟨⟨Z583,(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),Z583,Z583⟩,⟨(R u127 Z1594 127),(R Z6518 u108 108),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u121 Z2547 121),(R Z7479 u108 108),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4240 u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z847 65),(R Z5562 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),(R Z6811 u99 99),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2941 57),(R (R Z7827 u99 99) u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z287 78),(R (R Z4662 u56 56) u120 120),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1101 u30 30),(R (R Z5771 u56 56) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6984 u98 98),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3323⟩,⟨⟨(R u65 Z430 65),(R Z4879 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6174,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2390 78) 126),(R Z7257 u98 98),(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,Z3547⟩,⟨⟨(R u78 Z635 78),Z5266,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1654 u94 94),(R (R Z6638 u99 99) u108 108),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R Z2612 u98 98),Z7521,(R Z2612 u98 98),(R Z2612 u98 98)⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4379,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z909,Z5630,Z909,Z909⟩,⟨(R Z1972 u98 98),Z6838,(R Z1972 u98 98),(R Z1972 u98 98)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1135 7),(R (R Z5829 u56 56) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R Z7049 u108 108),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2236 u99 99) 107) u108 108) u123 123)⟩,Z3378⟩,⟨⟨(R Z490 u90 90),(R Z5062 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u91 Z1427 91),(R Z6334 u108 108),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u127 (R u107 Z2439 107) 127),Z7332,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,Z3613⟩,⟨⟨Z705,Z5301,Z705,Z705⟩,⟨Z1726,Z6725,Z1726,Z1726⟩,⟨(R (R Z2665 u99 99) u123 123),(R Z7592 u28 28),(R (R Z2665 u99 99) u123 123),(R (R Z2665 u99 99) u123 123)⟩,Z3859⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4475,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z971,Z5687,Z971,Z971⟩,⟨(R u71 Z2007 71),(R Z6874 u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z3123 u108 108)⟩,⟨⟨(R u71 Z333 71),Z4777,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1172 71),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2266 u43 43),(R Z7108 u28 28),(R Z2266 u43 43),(R Z2266 u43 43)⟩,Z3428⟩,⟨⟨Z550,(R Z5141 u84 84),Z550,Z550⟩,⟨(R (R Z1498 u94 94) u125 125),Z6414,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2489,(R Z7413 u28 28),Z2489,Z2489⟩,Z3661⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1824,(R Z6756 u98 98),Z1824,Z1824⟩,⟨(R (R Z2714 u84 84) u120 120),(R (R Z7663 u98 98) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3895⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4138 u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u78 Z799 78),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R (R Z1870 u98 98) u108 108),(R Z6798 u98 98),(R (R Z1870 u98 98) u108 108),(R (R Z1870 u98 98) u108 108)⟩,⟨(R (R Z2821 u117 117) u120 120),(R (R Z7759 u28 28) u108 108),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4578 u56 56) u120 120),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1070,(R (R Z5740 u56 56) u120 120),Z1070,Z1070⟩,⟨(R Z2079 u120 120),Z6900,(R Z2079 u120 120),(R Z2079 u120 120)⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z369 71),Z4847,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6050,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u62 Z2351 62),Z7204,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3505⟩,⟨⟨(R Z594 u108 108),(R Z5202 u90 90),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1606,(R (R Z6542 u28 28) u99 99),Z1606,Z1606⟩,⟨Z2576,(R Z7494 u99 99),Z2576,Z2576⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z854 65),(R Z5573 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1928,Z6816,Z1928,Z1928⟩,(R u57 Z2945 57)⟩,⟨⟨(R u78 Z291 78),Z4666,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1112,Z5777,Z1112,Z1112⟩,⟨Z2154,(R Z6995 u28 28),Z2154,Z2154⟩,Z3337⟩,⟨⟨Z450,(R Z4885 u117 117),Z450,Z450⟩,⟨(R u91 Z1372 91),(R Z6194 u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2401,(R (R Z7268 u98 98) u108 108),Z2401,Z2401⟩,Z3566⟩,⟨⟨(R u78 Z682 78),(R (R Z5274 u56 56) u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1659,Z6666,Z1659,Z1659⟩,⟨Z2623,(R Z7562 u108 108),Z2623,Z2623⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4399,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z915 u90 90),(R (R Z5644 u56 56) u120 120),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1976 u98 98),(R Z6846 u28 28),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u71 Z320 71),(R (R Z4722 u56 56) u120 120),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1143 7),(R Z5839 u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R u107 (R Z2241 u99 99) 107) u123 123),(R Z7072 u28 28),(R (R u107 (R Z2241 u99 99) 107) u123 123),(R (R u107 (R Z2241 u99 99) 107) u123 123)⟩,Z3385⟩,⟨⟨(R (R Z517 u27 27) u43 43),(R Z5071 u84 84),(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1447,Z6358,Z1447,Z1447⟩,⟨(R u127 (R u107 Z2446 107) 127),Z7337,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,Z3619⟩,⟨⟨(R u7 Z714 7),(R Z5330 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,Z6734,Z1736,Z1736⟩,⟨Z2670,(R Z7596 u28 28),Z2670,Z2670⟩,Z3863⟩⟩,⟨⟨⟨Z161,Z4515,Z161,Z161⟩,⟨Z977,(R (R Z5695 u56 56) u120 120),Z977,Z977⟩,⟨(R u71 Z2019 71),Z6884,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u7 Z337 7),(R Z4789 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5962,Z1184,Z1184⟩,⟨Z2313,(R (R Z7145 u98 98) u99 99),Z2313,Z2313⟩,Z3443⟩,⟨⟨Z557,(R Z5150 u84 84),Z557,Z557⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z6434 u108 108),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,⟨(R Z2502 u108 108),(R Z7427 u99 99),(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3690⟩,⟨⟨(R u71 Z751 71),(R Z5376 u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1828,Z6766,Z1828,Z1828⟩,⟨Z2722,(R Z7695 u28 28),Z2722,Z2722⟩,(R Z3986 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4167 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z811,Z5519,Z811,Z811⟩,⟨Z1893,(R Z6802 u108 108),Z1893,Z1893⟩,⟨(R u127 Z2868 127),(R (R Z7800 u98 98) u99 99),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4624,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5750 u56 56) u120 120),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2083,Z6940,Z2083,Z2083⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z392 1),Z4857,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z6102,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u62 Z2362 62),(R Z7220 u99 99),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3519⟩,⟨⟨Z599,(R Z5231 u117 117),Z599,Z599⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z6566 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2586,Z7500,Z2586,Z2586⟩,Z3756⟩⟩,⟨⟨⟨Z35,(R Z4283 u90 90),Z35,Z35⟩,⟨Z866,(R Z5582 u117 117),Z866,Z866⟩,⟨Z1943,(R Z6825 u108 108),Z1943,Z1943⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z4683 u56 56) u120 120),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1121,(R (R Z5786 u56 56) u120 120),Z1121,Z1121⟩,⟨Z2161,(R Z7023 u108 108),Z2161,Z2161⟩,Z3353⟩,⟨⟨(R Z461 u14 14),(R (R Z4891 u56 56) u120 120),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u91 Z1381 91),Z6226,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2429,(R Z7275 u99 99),Z2429,Z2429⟩,Z3591⟩,⟨⟨(R u78 Z689 78),(R (R Z5289 u56 56) u120 120),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u65 Z1703 65),(R Z6694 u108 108),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2640,(R Z7581 u99 99),Z2640,Z2640⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4411 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z940,Z5653,Z940,Z940⟩,⟨(R u7 Z1986 7),(R Z6857 u98 98),(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3079⟩,⟨⟨(R u71 Z325 71),(R (R Z4752 u84 84) u90 90),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2256,(R Z7078 u108 108),Z2256,Z2256⟩,Z3412⟩,⟨⟨(R u107 Z523 107),(R Z5108 u84 84),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1470 u30 30),(R Z6374 u99 99),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2463,(R Z7349 u108 108),Z2463,Z2463⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5337 u56 56) u90 90) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1790 u43 43),(R Z6740 u98 98),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2681,(R Z7613 u99 99),Z2681,Z2681⟩,Z3873⟩⟩,⟨⟨⟨Z165,Z4528,Z165,Z165⟩,⟨Z986,(R (R Z5705 u56 56) u120 120),Z986,Z986⟩,⟨Z2052,Z6888,Z2052,Z2052⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z341 7),Z4816,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1199,Z5978,Z1199,Z1199⟩,⟨Z2320,(R (R Z7154 u99 99) u108 108),Z2320,Z2320⟩,Z3469⟩,⟨⟨(R Z569 u28 28),(R (R (R Z5169 u56 56) u84 84) u120 120),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u91 Z1584 91),(R Z6466 u99 99),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R Z2506 u108 108),(R (R Z7449 u28 28) u108 108),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3708⟩,⟨⟨(R Z780 u14 14),(R Z5380 u90 90),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1833,Z6779,Z1833,Z1833⟩,⟨Z2743,(R (R Z7708 u98 98) u108 108),Z2743,Z2743⟩,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z5544,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1902,Z6806,Z1902,Z1902⟩,⟨(R u57 Z2936 57),(R (R Z7812 u98 98) u108 108),(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z269 u14 14),(R (R Z4638 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1082,(R (R Z5765 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u121 Z2117 121),(R Z6972 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3318⟩,⟨⟨(R u65 Z421 65),(R Z4864 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R Z6130 u28 28),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2382 126),Z7242,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3531⟩,⟨⟨(R u78 Z628 78),(R (R Z5255 u56 56) u120 120),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1649,(R (R Z6602 u98 98) u99 99),Z1649,Z1649⟩,⟨(R Z2607 u98 98),(R Z7515 u99 99),(R Z2607 u98 98),(R Z2607 u98 98)⟩,Z3764⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4302 u56 56) u90 90) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z879,Z5611,Z879,Z879⟩,⟨Z1959,Z6833,Z1959,Z1959⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z309 7),(R Z4696 u117 117),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1127 u94 94),Z5821,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R Z2186 u98 98) u108 108),Z7040,(R (R Z2186 u98 98) u108 108),(R (R Z2186 u98 98) u108 108)⟩,Z3372⟩,⟨⟨(R u78 Z473 78),(R Z4899 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R u91 Z1391 91) u123 123),Z6306,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,⟨(R u107 Z2434 107),Z7314,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3606⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R Z5294 u117 117),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1714,Z6713,Z1714,Z1714⟩,⟨(R (R Z2660 u99 99) u123 123),(R Z7588 u28 28),(R (R Z2660 u99 99) u123 123),(R (R Z2660 u99 99) u123 123)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4458 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u91 Z954 91),Z5666,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u7 Z1993 7),(R Z6864 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u71 Z329 71),(R Z4766 u84 84),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5857 u56 56) u117 117) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2260,Z7084,Z2260,Z2260⟩,Z3422⟩,⟨⟨(R u107 (R u91 Z538 91) 107),(R Z5125 u84 84),(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,⟨Z1490,Z6406,Z1490,Z1490⟩,⟨(R Z2479 u64 64),Z7400,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3645⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1820,Z6750,Z1820,Z1820⟩,⟨Z2694,Z7632,Z2694,Z2694⟩,Z3877⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4543 u56 56) u120 120),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1023,(R (R Z5714 u56 56) u120 120),Z1023,Z1023⟩,⟨Z2058,Z6892,Z2058,Z2058⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z361 71),Z4824,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1207 u56 56),Z5994,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2336,Z7189,Z2336,Z2336⟩,Z3475⟩,⟨⟨Z575,(R Z5178 u84 84),Z575,Z575⟩,⟨(R u127 Z1589 127),Z6498,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u57 Z2518 57),(R (R Z7464 u98 98) u108 108),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3715⟩,⟨⟨(R u78 Z787 78),(R Z5397 u90 90),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨Z1837,(R Z6785 u98 98),Z1837,Z1837⟩,⟨(R u62 Z2780 62),(R Z7728 u108 108),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z4028⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u78 Z796 78),(R (R Z5404 u90 90) u117 117),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨(R (R Z1867 u98 98) u99 99),Z6794,(R (R Z1867 u98 98) u99 99),(R (R Z1867 u98 98) u99 99)⟩,⟨(R u126 Z2815 126),(R (R (R Z7744 u28 28) u98 98) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z194,Z4565,Z194,Z194⟩,⟨Z1051,(R Z5734 u117 117),Z1051,Z1051⟩,⟨Z2074,(R Z6897 u108 108),Z2074,Z2074⟩,(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z366 71),Z4842,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6022,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2346 u125 125),(R Z7198 u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3500⟩,⟨⟨Z584,(R (R (R Z5190 u56 56) u84 84) u120 120),Z584,Z584⟩,⟨(R u127 Z1595 127),Z6526,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u121 Z2548 121),(R Z7484 u108 108),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4242 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z849 65),(R (R Z5563 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),Z6813,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2942 57),(R (R Z7828 u99 99) u108 108),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u78 Z288 78),(R (R Z4663 u56 56) u120 120),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1103,Z5772,Z1103,Z1103⟩,⟨(R u121 Z2126 121),(R Z6988 u108 108),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨(R u65 Z431 65),(R (R Z4880 u56 56) u120 120),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),Z6178,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u126 Z2391 126),(R Z7261 u108 108),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3550⟩,⟨⟨Z651,Z5271,Z651,Z651⟩,⟨(R Z1655 u94 94),(R Z6642 u99 99),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2613,(R Z7529 u28 28),Z2613,Z2613⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4383,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5635 u56 56) u120 120),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1973 u98 98),(R (R Z6840 u28 28) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5832 u56 56) u117 117) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u123 123),Z7051,(R (R (R u107 Z2238 107) u108 108) u123 123),(R (R (R u107 Z2238 107) u108 108) u123 123)⟩,Z3380⟩,⟨⟨Z493,(R Z5066 u84 84),Z493,Z493⟩,⟨(R u91 Z1430 91),Z6342,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u127 Z2441 127),(R Z7333 u28 28),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3614⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1729,(R Z6727 u108 108),Z1729,Z1729⟩,⟨Z2666,(R (R Z7593 u28 28) u108 108),Z2666,Z2666⟩,Z3860⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4486,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z973,(R (R Z5690 u56 56) u120 120),Z973,Z973⟩,⟨(R u71 Z2012 71),Z6876,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨Z334,Z4778,Z334,Z334⟩,⟨(R u71 Z1174 71),Z5947,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2295,(R Z7118 u28 28),Z2295,Z2295⟩,Z3430⟩,⟨⟨Z551,(R (R (R Z5145 u56 56) u84 84) u120 120),Z551,Z551⟩,⟨(R Z1499 u125 125),(R Z6418 u98 98),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2495,(R Z7416 u99 99),Z2495,Z2495⟩,Z3663⟩,⟨⟨(R u71 Z746 71),(R Z5371 u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1825,(R Z6757 u99 99),Z1825,Z1825⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7683 u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4146 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u78 Z800 78),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1871,(R Z6799 u99 99),Z1871,Z1871⟩,⟨Z2825,(R (R Z7764 u28 28) u108 108),Z2825,Z2825⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4579 u56 56) u120 120),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5744 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2080 u120 120),Z6920,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R u71 Z370 71),Z4849,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1235,Z6058,Z1235,Z1235⟩,⟨(R u62 Z2354 62),(R Z7211 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3506⟩,⟨⟨(R Z595 u108 108),(R (R Z5204 u90 90) u117 117),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1614,(R Z6550 u28 28),Z1614,Z1614⟩,⟨Z2581,Z7496,Z2581,Z2581⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4271 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z856 65),(R (R Z5574 u56 56) u120 120),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1931,Z6817,Z1931,Z1931⟩,(R u57 Z2946 57)⟩,⟨⟨(R u78 Z293 78),Z4667,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1114,(R (R Z5780 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2157,(R Z6996 u28 28),Z2157,Z2157⟩,Z3341⟩,⟨⟨Z454,(R (R Z4886 u56 56) u120 120),Z454,Z454⟩,⟨(R u91 Z1373 91),Z6198,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2423 u43 43),(R Z7270 u98 98),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3568⟩,⟨⟨(R u78 Z683 78),Z5275,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u1 Z1663 1),(R Z6674 u108 108),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2630,Z7566,Z2630,Z2630⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4404,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,(R Z6849 u99 99),Z1977,Z1977⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4723 u56 56) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1145 7),(R (R Z5840 u56 56) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2253,(R Z7074 u98 98),Z2253,Z2253⟩,Z3386⟩,⟨⟨(R (R Z518 u27 27) u43 43),(R (R Z5081 u84 84) u90 90),(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1461,Z6359,Z1461,Z1461⟩,⟨Z2454,Z7338,Z2454,Z2454⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z5332 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1787 u43 43),Z6735,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2674,(R (R Z7605 u98 98) u99 99),Z2674,Z2674⟩,Z3864⟩⟩,⟨⟨⟨Z162,Z4516,Z162,Z162⟩,⟨Z980,Z5696,Z980,Z980⟩,⟨(R u71 Z2023 71),Z6885,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u7 Z338 7),(R Z4792 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1187,Z5966,Z1187,Z1187⟩,⟨Z2316,(R Z7146 u98 98),Z2316,Z2316⟩,Z3445⟩,⟨⟨Z559,(R (R (R Z5154 u56 56) u84 84) u120 120),Z559,Z559⟩,⟨(R (R Z1579 u27 27) u63 63),Z6442,(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,⟨(R Z2503 u108 108),(R Z7437 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3691⟩,⟨⟨Z758,(R Z5377 u90 90),Z758,Z758⟩,⟨Z1829,Z6767,Z1829,Z1829⟩,⟨Z2735,(R Z7697 u98 98),Z2735,Z2735⟩,Z4002⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4170 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u1 Z814 1),(R (R Z5529 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1894,Z6803,Z1894,Z1894⟩,⟨(R u127 Z2869 127),(R (R Z7801 u98 98) u99 99),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4627,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1076,Z5761,Z1076,Z1076⟩,⟨(R u57 Z2089 57),(R Z6955 u108 108),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u1 Z398 1),Z4861,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z6114,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u62 Z2365 62),(R Z7223 u108 108),(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3524⟩,⟨⟨Z615,(R (R Z5232 u56 56) u120 120),Z615,Z615⟩,⟨Z1637,(R Z6574 u99 99),Z1637,Z1637⟩,⟨Z2587,(R Z7508 u108 108),Z2587,Z2587⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4286 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z869,(R (R Z5584 u56 56) u120 120),Z869,Z869⟩,⟨Z1952,(R Z6829 u28 28),Z1952,Z1952⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z305 7),(R (R Z4684 u56 56) u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z1123 u94 94),Z5817,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2162,Z7037,Z2162,Z2162⟩,Z3355⟩,⟨⟨(R Z462 u14 14),Z4892,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u91 Z1384 91),Z6246,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u127 Z2430 127),(R Z7283 u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3593⟩,⟨⟨(R u78 Z691 78),Z5290,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u65 Z1704 65),(R Z6698 u108 108),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2643,Z7583,Z2643,Z2643⟩,Z3806⟩⟩,⟨⟨⟨(R Z87 u98 98),(R (R Z4412 u56 56) u120 120),(R Z87 u98 98),(R Z87 u98 98)⟩,⟨(R Z941 u27 27),Z5656,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u7 Z1987 7),(R Z6858 u98 98),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u71 Z326 71),(R Z4754 u84 84),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1158 71),(R Z5848 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2257,Z7080,Z2257,Z2257⟩,Z3413⟩,⟨⟨(R u107 Z526 107),(R (R Z5111 u84 84) u117 117),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1472 u30 30),Z6382,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2472,(R Z7377 u99 99),Z2472,Z2472⟩,Z3641⟩,⟨⟨(R u7 Z723 7),(R Z5344 u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1791 u43 43),(R Z6741 u99 99),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2682,(R (R Z7614 u99 99) u108 108),Z2682,Z2682⟩,Z3874⟩⟩,⟨⟨⟨Z166,Z4536,Z166,Z166⟩,⟨Z989,Z5709,Z989,Z989⟩,⟨(R Z2053 u56 56),Z6889,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u7 Z342 7),Z4819,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1203,Z5982,Z1203,Z1203⟩,⟨Z2321,Z7158,Z2321,Z2321⟩,Z3470⟩,⟨⟨(R Z571 u28 28),(R Z5172 u84 84),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨(R u91 Z1585 91),Z6486,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2507,(R Z7454 u99 99),Z2507,Z2507⟩,Z3710⟩,⟨⟨(R Z782 u14 14),(R Z5390 u90 90),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1834,Z6780,Z1834,Z1834⟩,⟨Z2744,(R Z7713 u99 99),Z2744,Z2744⟩,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4180 u56 56) u84 84) u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),(R Z5547 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,Z6807,Z1919,Z1919⟩,⟨(R u57 Z2938 57),(R (R Z7813 u98 98) u108 108),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R (R Z4639 u56 56) u120 120),Z270,Z270⟩,⟨Z1083,Z5766,Z1083,Z1083⟩,⟨(R u121 Z2119 121),Z6976,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3319⟩,⟨⟨(R u65 Z422 65),(R (R Z4865 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6138 u98 98),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 (R u78 Z2384 78) 126),(R Z7244 u108 108),(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,Z3534⟩,⟨⟨(R u78 Z629 78),Z5258,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1650,(R (R Z6614 u98 98) u108 108),Z1650,Z1650⟩,⟨Z2608,Z7516,Z2608,Z2608⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z882,(R (R Z5614 u56 56) u120 120),Z882,Z882⟩,⟨Z1965,Z6834,Z1965,Z1965⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 Z310 7),(R (R Z4698 u56 56) u120 120),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1128 u94 94),Z5823,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2187 u98 98),Z7042,(R Z2187 u98 98),(R Z2187 u98 98)⟩,Z3373⟩,⟨⟨(R u78 Z477 78),(R (R Z4901 u56 56) u120 120),(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R u91 Z1392 91) u123 123),Z6307,(R (R u91 Z1392 91) u123 123),(R (R u91 Z1392 91) u123 123)⟩,⟨(R u127 Z2435 127),Z7320,(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3609⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R (R Z5295 u56 56) u120 120),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1717,Z6718,Z1717,Z1717⟩,⟨(R Z2661 u123 123),(R (R Z7589 u28 28) u98 98),(R Z2661 u123 123),(R Z2661 u123 123)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4459 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u91 Z958 91),(R (R Z5669 u56 56) u120 120),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u7 Z1995 7),(R (R Z6865 u99 99) u108 108),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3118 u108 108) u123 123)⟩,⟨⟨(R u71 Z330 71),(R Z4768 u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1167 71),(R (R Z5860 u56 56) u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2261,Z7096,Z2261,Z2261⟩,Z3424⟩,⟨⟨Z546,(R Z5132 u84 84),Z546,Z546⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z6409 u28 28),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2480 u64 64),(R Z7404 u99 99),(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3647⟩,⟨⟨(R u71 Z739 71),(R Z5363 u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1821,Z6751,Z1821,Z1821⟩,⟨Z2695,Z7637,Z2695,Z2695⟩,Z3878⟩⟩,⟨⟨⟨Z189,(R (R Z4544 u56 56) u120 120),Z189,Z189⟩,⟨Z1030,Z5715,Z1030,Z1030⟩,⟨Z2061,(R Z6893 u98 98),Z2061,Z2061⟩,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u71 Z362 71),Z4830,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1210,(R Z5998 u98 98),Z1210,Z1210⟩,⟨Z2339,(R Z7192 u28 28),Z2339,Z2339⟩,Z3489⟩,⟨⟨Z577,(R (R (R Z5180 u56 56) u84 84) u120 120),Z577,Z577⟩,⟨(R u91 Z1590 91),(R Z6502 u98 98),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 Z2535 121),(R Z7468 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3725⟩,⟨⟨(R u78 Z788 78),(R Z5398 u90 90),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨Z1838,(R Z6786 u99 99),Z1838,Z1838⟩,⟨(R u62 Z2781 62),Z7732,(R u62 Z2781 62),(R u62 Z2781 62)⟩,(R Z4035 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4124 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u78 Z797 78),(R (R (R Z5405 u56 56) u90 90) u120 120),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R (R (R Z1868 u98 98) u99 99) u108 108),Z6795,(R (R (R Z1868 u98 98) u99 99) u108 108),(R (R (R Z1868 u98 98) u99 99) u108 108)⟩,⟨(R u126 Z2816 126),(R (R Z7753 u28 28) u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4567,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1054,(R (R Z5735 u56 56) u120 120),Z1054,Z1054⟩,⟨(R Z2077 u120 120),Z6898,(R Z2077 u120 120),(R Z2077 u120 120)⟩,(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z367 71),Z4843,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u120 120),Z6030,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R Z2347 u125 125),Z7200,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3501⟩,⟨⟨Z586,(R Z5197 u90 90),Z586,Z586⟩,⟨(R u127 (R u91 Z1597 91) 127),Z6530,(R u127 (R u91 Z1597 91) 127),(R u127 (R u91 Z1597 91) 127)⟩,⟨(R Z2556 u117 117),Z7490,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4243 u56 56) u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z851 65),(R (R Z5569 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6814 u108 108),Z1924,Z1924⟩,⟨(R u57 Z2943 57),(R Z7838 u108 108),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z289,(R (R Z4664 u56 56) u120 120),Z289,Z289⟩,⟨Z1105,(R Z5775 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2128 121),Z6990,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨Z436,Z4883,Z436,Z436⟩,⟨(R u91 Z1369 91),Z6182,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u126 (R u78 Z2393 78) 126),Z7263,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,Z3563⟩,⟨⟨(R u78 Z679 78),Z5272,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1656 u94 94),(R Z6646 u99 99),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2619,(R Z7541 u98 98),Z2619,Z2619⟩,Z3783⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4391,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5636,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1974,(R (R Z6841 u28 28) u99 99),Z1974,Z1974⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1139 7),(R Z5833 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),Z7057,(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123),(R (R (R u107 (R Z2239 u99 99) 107) u108 108) u123 123)⟩,Z3382⟩,⟨⟨(R Z514 u27 27),(R Z5067 u84 84),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1439,Z6350,Z1439,Z1439⟩,⟨(R u127 Z2443 127),(R Z7335 u98 98),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3615⟩,⟨⟨(R u7 Z710 7),(R Z5308 u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1734,Z6731,Z1734,Z1734⟩,⟨Z2668,(R Z7594 u28 28),Z2668,Z2668⟩,Z3861⟩⟩,⟨⟨⟨Z141,(R (R Z4502 u56 56) u120 120),Z141,Z141⟩,⟨Z974,Z5691,Z974,Z974⟩,⟨(R u71 Z2013 71),(R Z6879 u108 108),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z335 7),(R (R Z4781 u56 56) u120 120),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1175 71),Z5954,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2304,Z7119,Z2304,Z2304⟩,Z3437⟩,⟨⟨Z553,(R Z5146 u84 84),Z553,Z553⟩,⟨Z1553,(R Z6422 u99 99),Z1553,Z1553⟩,⟨Z2500,(R Z7419 u108 108),Z2500,Z2500⟩,Z3670⟩,⟨⟨(R u71 Z748 71),(R Z5374 u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1826,(R Z6760 u108 108),Z1826,Z1826⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z7689 u28 28) u98 98),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4150 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z802,(R (R (R Z5415 u56 56) u90 90) u120 120),Z802,Z802⟩,⟨Z1879,Z6800,Z1879,Z1879⟩,⟨(R Z2848 u56 56),(R (R Z7798 u98 98) u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4580 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1073 u117 117),(R (R (R Z5747 u56 56) u117 117) u120 120),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2081 u120 120),Z6926,(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨Z386,Z4853,Z386,Z386⟩,⟨(R u57 Z1242 57),(R Z6062 u28 28),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 Z2356 62),Z7216,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3510⟩,⟨⟨(R Z596 u108 108),(R (R (R Z5205 u56 56) u90 90) u120 120),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z6554 u28 28) u108 108),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,(R Z7497 u108 108),Z2582,Z2582⟩,Z3750⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4274 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z859,(R (R Z5578 u56 56) u120 120),Z859,Z859⟩,⟨Z1935,(R Z6819 u28 28),Z1935,Z1935⟩,(R u57 Z2947 57)⟩,⟨⟨Z296,(R Z4680 u117 117),Z296,Z296⟩,⟨Z1115,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1115,Z1115⟩,⟨Z2159,(R (R Z7012 u98 98) u108 108),Z2159,Z2159⟩,Z3351⟩,⟨⟨Z456,Z4887,Z456,Z456⟩,⟨(R u91 Z1375 91),(R Z6206 u99 99),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z7273 u99 99),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,Z3570⟩,⟨⟨(R u78 Z685 78),Z5285,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u1 Z1666 1),Z6682,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z7568 u28 28),Z2632,Z2632⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4408 u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z917,(R Z5648 u117 117),Z917,Z917⟩,⟨(R u7 Z1981 7),(R Z6852 u108 108),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4724 u56 56) u120 120),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1146 7),Z5841,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2254,(R Z7075 u99 99),Z2254,Z2254⟩,Z3388⟩,⟨⟨(R (R Z519 u27 27) u43 43),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨Z1464,(R Z6362 u28 28),Z1464,Z1464⟩,⟨Z2459,(R Z7345 u98 98),Z2459,Z2459⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5333 u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1788,Z6737,Z1788,Z1788⟩,⟨Z2675,(R Z7607 u98 98),Z2675,Z2675⟩,Z3866⟩⟩,⟨⟨⟨Z163,Z4523,Z163,Z163⟩,⟨Z982,(R (R Z5699 u56 56) u120 120),Z982,Z982⟩,⟨Z2030,Z6886,Z2030,Z2030⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u7 Z339 7),(R Z4793 u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1193,Z5970,Z1193,Z1193⟩,⟨Z2318,(R Z7147 u98 98),Z2318,Z2318⟩,Z3446⟩,⟨⟨Z561,(R Z5155 u84 84),Z561,Z561⟩,⟨(R u91 Z1580 91),Z6450,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2504,(R Z7440 u108 108),Z2504,Z2504⟩,Z3692⟩,⟨⟨Z777,(R (R Z5378 u90 90) u117 117),Z777,Z777⟩,⟨Z1831,Z6768,Z1831,Z1831⟩,⟨Z2740,(R (R Z7705 u98 98) u99 99),Z2740,Z2740⟩,Z4006⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4176 u84 84) u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z817 1),(R Z5538 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1897,Z6804,Z1897,Z1897⟩,⟨(R (R Z2874 u117 117) u120 120),(R (R Z7804 u98 98) u108 108),(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z247,Z4632,Z247,Z247⟩,⟨Z1077,Z5762,Z1077,Z1077⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6957,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z415 65),Z4862,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z6118,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u126 Z2377 126),Z7227,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3525⟩,⟨⟨(R Z620 u14 14),(R (R Z5244 u56 56) u120 120),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1638,(R Z6586 u108 108),Z1638,Z1638⟩,⟨Z2590,Z7510,Z2590,Z2590⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4291 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z875,(R (R Z5595 u56 56) u120 120),Z875,Z875⟩,⟨Z1953,(R Z6831 u98 98),Z1953,Z1953⟩,(R u121 Z2953 121)⟩,⟨⟨(R u7 Z306 7),Z4686,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1124 u94 94),(R Z5819 u117 117),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R (R Z2183 u98 98) u108 108),Z7038,(R (R Z2183 u98 98) u108 108),(R (R Z2183 u98 98) u108 108)⟩,Z3357⟩,⟨⟨Z464,(R (R Z4895 u56 56) u120 120),Z464,Z464⟩,⟨(R (R u91 Z1389 91) u123 123),Z6294,(R (R u91 Z1389 91) u123 123),(R (R u91 Z1389 91) u123 123)⟩,⟨(R u107 Z2432 107),(R Z7288 u108 108),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3595⟩,⟨⟨(R u78 Z693 78),Z5292,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R (R Z1706 u98 98) u99 99),Z6702,(R (R Z1706 u98 98) u99 99),(R (R Z1706 u98 98) u99 99)⟩,⟨Z2646,(R Z7584 u108 108),Z2646,Z2646⟩,Z3821⟩⟩,⟨⟨⟨Z88,Z4416,Z88,Z88⟩,⟨(R Z942 u27 27),(R (R Z5660 u56 56) u120 120),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u7 Z1990 7),(R (R Z6859 u98 98) u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u71 Z327 71),(R Z4762 u84 84),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1161 71),(R (R Z5850 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2258,Z7082,Z2258,Z2258⟩,Z3415⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R (R (R Z5112 u56 56) u84 84) u120 120),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1485,(R Z6386 u108 108),Z1485,Z1485⟩,⟨(R Z2477 u64 64),(R Z7378 u99 99),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1818,(R Z6744 u108 108),Z1818,Z1818⟩,⟨Z2686,(R Z7623 u108 108),Z2686,Z2686⟩,Z3875⟩⟩,⟨⟨⟨Z182,(R Z4540 u117 117),Z182,Z182⟩,⟨(R Z992 u28 28),Z5710,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2055 u56 56),Z6890,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 Z343 7),(R Z4822 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1205 u56 56),Z5986,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2332,Z7172,Z2332,Z2332⟩,Z3471⟩,⟨⟨Z573,(R (R (R Z5175 u56 56) u84 84) u120 120),Z573,Z573⟩,⟨(R u127 (R u91 Z1586 91) 127),(R Z6493 u28 28),(R u127 (R u91 Z1586 91) 127),(R u127 (R u91 Z1586 91) 127)⟩,⟨(R u57 Z2509 57),(R (R Z7461 u98 98) u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3712⟩,⟨⟨Z783,(R (R Z5393 u90 90) u117 117),Z783,Z783⟩,⟨Z1835,Z6782,Z1835,Z1835⟩,⟨Z2772,(R (R Z7714 u99 99) u108 108),Z2772,Z2772⟩,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4215,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z5548 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R Z6808 u28 28),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2939 57),(R (R Z7823 u99 99) u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z271 u14 14),(R (R Z4640 u56 56) u120 120),(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1088,Z5768,Z1088,Z1088⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6978 u108 108),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3321⟩,⟨⟨(R u65 Z424 65),Z4866,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6154 u108 108),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),Z7246,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3545⟩,⟨⟨(R u78 Z631 78),Z5261,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1652,(R Z6622 u98 98),Z1652,Z1652⟩,⟨(R Z2610 u98 98),(R Z7518 u108 108),(R Z2610 u98 98),(R Z2610 u98 98)⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z887,(R Z5628 u117 117),Z887,Z887⟩,⟨Z1966,(R Z6835 u108 108),Z1966,Z1966⟩,(R (R (R u121 Z2964 121) u123 123) u125 125)⟩,⟨⟨(R u7 Z314 7),(R (R Z4699 u56 56) u120 120),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1129,(R Z5824 u117 117),Z1129,Z1129⟩,⟨(R (R Z2188 u98 98) u108 108),(R Z7043 u28 28),(R (R Z2188 u98 98) u108 108),(R (R Z2188 u98 98) u108 108)⟩,Z3375⟩,⟨⟨(R u78 Z479 78),(R Z5059 u84 84),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R u91 Z1393 91) u123 123),(R Z6310 u28 28),(R (R u91 Z1393 91) u123 123),(R (R u91 Z1393 91) u123 123)⟩,⟨(R u127 Z2437 127),(R Z7322 u28 28),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3610⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5296,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1723,(R Z6723 u98 98),Z1723,Z1723⟩,⟨(R (R Z2663 u99 99) u123 123),(R (R Z7590 u28 28) u99 99),(R (R Z2663 u99 99) u123 123),(R (R Z2663 u99 99) u123 123)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4464,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u91 Z961 91),Z5670,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u7 Z1996 7),(R Z6867 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R (R Z3120 u108 108) u123 123)⟩,⟨⟨(R u71 Z331 71),Z4771,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2262,(R Z7097 u28 28),Z2262,Z2262⟩,Z3425⟩,⟨⟨Z547,(R Z5133 u84 84),Z547,Z547⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6410 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2482,(R Z7407 u108 108),Z2482,Z2482⟩,Z3649⟩,⟨⟨(R u71 Z740 71),(R Z5366 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1822,Z6753,Z1822,Z1822⟩,⟨Z2700,(R Z7639 u108 108),Z2700,Z2700⟩,Z3879⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4546,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1032,Z5725,Z1032,Z1032⟩,⟨Z2067,(R Z6894 u99 99),Z2067,Z2067⟩,(R u127 Z3245 127)⟩,⟨⟨(R u71 Z363 71),(R (R Z4835 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,(R Z6002 u99 99),Z1222,Z1222⟩,⟨(R Z2342 u125 125),(R Z7194 u98 98),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3491⟩,⟨⟨Z578,(R Z5181 u84 84),Z578,Z578⟩,⟨(R u91 Z1591 91),(R Z6506 u99 99),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u121 Z2541 121),(R Z7469 u99 99),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3727⟩,⟨⟨Z790,(R (R Z5399 u90 90) u117 117),Z790,Z790⟩,⟨Z1863,Z6788,Z1863,Z1863⟩,⟨(R u62 Z2789 62),(R (R (R Z7741 u28 28) u98 98) u99 99),(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z4038 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27600 ok27600)
