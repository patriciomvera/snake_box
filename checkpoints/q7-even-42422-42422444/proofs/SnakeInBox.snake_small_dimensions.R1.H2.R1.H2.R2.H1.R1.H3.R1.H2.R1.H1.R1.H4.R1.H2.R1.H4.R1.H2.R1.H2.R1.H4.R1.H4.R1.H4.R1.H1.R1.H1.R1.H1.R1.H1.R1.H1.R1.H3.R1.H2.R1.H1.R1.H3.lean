import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s31908 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 7305676349792728727578) (lf 57349)) (node (lf 29140078338083) (lf 864776894657396764) (lf 29140078338083) (lf 29140078338083)) (node (lf 1477237857751474244) (lf 900825483422728244) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 66527500738601) (lf 8265123246295321624660) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 702640716170477700) (lf 3416479) (lf 882806693175001126) (lf 702640716170477700)) (node (lf 11068532859376786292772) (lf 8634085118581622439964) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 1053944574500094006) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023669) (lf 134705744666728) (lf 2023669) (lf 2023669))) (node (node (lf 47832446984211) (lf 94567328940076) (lf 1044953874094161990) (lf 47832446984211)) (node (lf 3691405331) (lf 119852807847976) (lf 3691405331) (lf 3691405331)) (node (lf 51133398278171) (lf 105565599039546) (lf 51133398278171) (lf 51133398278171)) (node (lf 16040845503) (lf 1103509466014089296) (lf 16040845503) (lf 16040845503))) (node (node (lf 8117414155484147122316) (lf 13422911560) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691323553) (lf 900814488574951468) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025113761) (lf 9150639008433912496192) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 972891878117212172) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3440987) (lf 8560199061995336056858) (lf 1597579)) (node (lf 56628540153895) (lf 864776894657495068) (lf 56628540153895) (lf 56628540153895)) (node (lf 1663051) (lf 13422362676) (lf 1663051) (lf 1663051)) (node (lf 109412288176133265261609002) (lf 9150639019429028773972) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1433759) (lf 900805696709787676) (lf 909828291207708714) (lf 1433759)) (node (lf 8707709976289488486564) (lf 981879282806915112) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159329702032) (lf 1053952271081603126) (lf 123159329702032) (lf 123159329702032)) (node (lf 2040053) (lf 792721503199559712) (lf 2040053) (lf 2040053))) (node (node (lf 1515681) (lf 123154631229492) (lf 1515681) (lf 1515681)) (node (lf 16644571321) (lf 1008926169741606952) (lf 16644571321) (lf 16644571321)) (node (lf 990912328639266970) (lf 116560715481146) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 6051225687487578062860) (lf 3227907) (lf 3227907))) (node (node (lf 10671579287) (lf 116554004594699) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 11543347244) (lf 13624713411) (lf 13624713411)) (node (lf 7181459523) (lf 981894676641169480) (lf 7181459523) (lf 7181459523)) (node (lf 3506477) (lf 828753600833699860) (lf 3506477) (lf 3506477)))) (node (node (node (lf 10000375941) (lf 3424613) (lf 6494001601647080685604) (lf 10000375941)) (node (lf 1333122667527872550) (lf 837755297698627612) (lf 1333122667527872550) (lf 1333122667527872550)) (node (lf 42336231399437) (lf 1053958868151468084) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742797) (lf 15435874390) (lf 7315742797) (lf 7315742797))) (node (node (lf 1450129) (lf 10470121500) (lf 891817192172601406) (lf 1450129)) (node (lf 11879702699) (lf 426024) (lf 11879702699) (lf 11879702699)) (node (lf 1744981) (lf 14227767350) (lf 1744981) (lf 1744981)) (node (lf 206716307144808) (lf 118758396878886) (lf 206716307144808) (lf 206716307144808))) (node (node (lf 120409073868947) (lf 119852807667723) (lf 120409073868947) (lf 120409073868947)) (node (lf 855786745484361882) (lf 94561624293420) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14832853149) (lf 8043681241621995257920) (lf 14832853149) (lf 14832853149)) (node (lf 3326221) (lf 7010501415318493364236) (lf 3326221) (lf 3326221))) (node (node (lf 106113677910173) (lf 123154631229526) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 981879283478380588) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076773038304280612) (lf 981901273039798348) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 7453178242589612261398) (lf 3391803) (lf 3391803)))) (node (node (node (lf 352267) (lf 3424627) (lf 1044936279626416164) (lf 352267)) (node (lf 129205167022243) (lf 1053928081825824796) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449747535) (lf 1053965465221333044) (lf 7449747535) (lf 7449747535)) (node (lf 1076488969238724782) (lf 1035951066443448416) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 7748434236364146507923) (lf 1138728) (lf 999910180299456586) (lf 7748434236364146507923)) (node (lf 11215841098488869093392) (lf 981886979388424232) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 12618104422856248672326) (lf 1053965465221333046) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105581) (lf 122058139721822) (lf 2105581) (lf 2105581))) (node (node (lf 10478164982626875768844) (lf 12483387450) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405471) (lf 1035922479140749356) (lf 106115691405471) (lf 106115691405471)) (node (lf 14967070927) (lf 8634031095177303195712) (lf 14967070927) (lf 14967070927)) (node (lf 3162395) (lf 7453277316283856453644) (lf 3162395) (lf 3162395))) (node (node (lf 1335331) (lf 15033524320) (lf 1335331) (lf 1335331)) (node (lf 56630151012419) (lf 116553870131252) (lf 56630151012419) (lf 56630151012419)) (node (lf 135805324288199) (lf 123152013983820) (lf 135805324288199) (lf 135805324288199)) (node (lf 3457347) (lf 6272613645666841002010) (lf 3457347) (lf 3457347))))) (node (node (node (node (lf 155659) (lf 3277139) (lf 8781415875692177211418) (lf 155659)) (node (lf 55528894308389) (lf 1008892084880736284) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027399367) (lf 981890277923356724) (lf 14027399367) (lf 14027399367)) (node (lf 136355080093896) (lf 119860995244116) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 253969) (lf 3539325) (lf 118759605190694) (lf 253969)) (node (lf 97318390292645) (lf 1053928081826021404) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 105558217064502) (lf 53331750395921) (lf 53331750395921)) (node (lf 2023651) (lf 909804098797781004) (lf 2023651) (lf 2023651))) (node (node (lf 10604437650) (lf 3624304651) (lf 1044953874362597450) (lf 10604437650)) (node (lf 29140480991253) (lf 622632) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357961290) (lf 954865381221695546) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140753462083774) (lf 134705745428584) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 2214846487) (lf 119852807847947) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933595545776) (lf 8265042159511796252716) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 8302034753247350751392) (lf 109957874286664) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3408169) (lf 6125012668180596998164) (lf 3408169) (lf 3408169)))) (node (node (node (lf 873787397950750852) (lf 3178845) (lf 828753601639006240) (lf 873787397950750852)) (node (lf 88859811120685952352403462) (lf 85768618278940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 119852807847988) (lf 120410416439491) (lf 120410416439491)) (node (lf 130307900334283) (lf 1035947767908483158) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1187857) (lf 954848892238331932) (lf 972888581595545642) (lf 1187857)) (node (lf 8707709976289488437388) (lf 11543085096) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5704933443) (lf 119852807847990) (lf 5704933443) (lf 5704933443)) (node (lf 8121147479) (lf 101166076616740) (lf 8121147479) (lf 8121147479))) (node (node (lf 972878685320429716) (lf 1138740) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 11585104751532957909034) (lf 1117012562409111592) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 6241869909) (lf 981886980059775034) (lf 6241869909) (lf 6241869909)) (node (lf 3293443) (lf 828747003226963980) (lf 3293443) (lf 3293443))) (node (node (lf 14966579351) (lf 1008922871206674443) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 8265096202707324796972) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 8486511190180933402696) (lf 15504007331) (lf 15504007331)) (node (lf 3309873) (lf 936849887495585812) (lf 3309873) (lf 3309873)))) (node (node (node (lf 13221666949) (lf 3359079) (lf 7010528450110397169700) (lf 13221666949)) (node (lf 58827831877675) (lf 864776895462899740) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928820162629) (lf 123151745466420) (lf 59928820162629) (lf 59928820162629)) (node (lf 7315497005) (lf 16643981398) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 105557411561483) (lf 1044939579503476798) (lf 14027202705)) (node (lf 11745452199) (lf 5100716072) (lf 11745452199) (lf 11745452199)) (node (lf 12544308438262509879364) (lf 6711590966) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 9445854497302812360920) (lf 1103509463463952426) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 8043618171440365453450) (lf 128652189450294) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559213) (lf 954857684640104492) (lf 12953559213) (lf 12953559213)) (node (lf 1826911) (lf 109964048269376) (lf 1826911) (lf 1826911)) (node (lf 3260687) (lf 972867688861040652) (lf 3260687) (lf 3260687))) (node (node (lf 123708011454623) (lf 1008926169741606923) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111478853827) (lf 1008900881242652716) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 1053958868151468108) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 828753600967917590) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1400971) (lf 3252619) (lf 972886382169604132) (lf 1400971)) (node (lf 8633913990596238000266) (lf 8486457122796149047324) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 6375989319) (lf 819252) (lf 6375989319) (lf 6375989319)) (node (lf 958547) (lf 9150621011627589025888) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 900814492802809900) (lf 127557845844072) (lf 46732801187861)) (node (lf 864788446912544912) (lf 954868679756480552) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 128649974808630) (lf 15101272277) (lf 15101272277)) (node (lf 2007261) (lf 118760007491646) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682651) (lf 1008911876090232843) (lf 121506840682651) (lf 121506840682651)) (node (lf 12819325103) (lf 837764093791649836) (lf 12819325103) (lf 12819325103)) (node (lf 53332689952801) (lf 12885606464) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293467) (lf 999900281742016524) (lf 3293467) (lf 3293467))) (node (node (lf 2886000675) (lf 819207) (lf 2886000675) (lf 2886000675)) (node (lf 127007486189767) (lf 6711328820) (lf 127007486189767) (lf 127007486189767)) (node (lf 8781695141208057757862) (lf 128649974808652) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260743) (lf 6272631660065350516762) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548899) (lf 3473749) (lf 936849887898239002) (lf 548899)) (node (lf 88255274378863047984037892) (lf 1116978477548240924) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027399365) (lf 109956263641140) (lf 14027399365) (lf 14027399365)) (node (lf 136355080093896) (lf 123159530176596) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 81605370723245044590002182) (lf 774704907143184412) (lf 7674737338654227218470) (lf 81605370723245044590002182)) (node (lf 130303739125901) (lf 9150638988642703196188) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 105559827677238) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1859763) (lf 134704671146006) (lf 1859763) (lf 1859763))) (node (node (lf 1515671) (lf 5100699659) (lf 1515671) (lf 1515671)) (node (lf 11363716796102272647188) (lf 1008922871206674472) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610379350219) (lf 102261292892218) (lf 122610379350219) (lf 122610379350219)) (node (lf 2105537) (lf 1071984262918291560) (lf 2105537) (lf 2105537))) (node (node (lf 4228112411) (lf 6711509003) (lf 4228112411) (lf 4228112411)) (node (lf 1597507) (lf 109962706092076) (lf 1597507) (lf 1597507)) (node (lf 9445746396616225063072) (lf 1117002666804346952) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3244331) (lf 972862191839690772) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630618117) (lf 3375457) (lf 7453277327278972731424) (lf 4630618117)) (node (lf 15436464295) (lf 954848888547098652) (lf 15436464295) (lf 15436464295)) (node (lf 981897982089117834) (lf 128649974612020) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 131407411765419) (lf 123152013983830) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 3288604689) (lf 981870490002604060) (lf 999900284157935664) (lf 3288604689)) (node (lf 4228259887) (lf 105557411659816) (lf 4228259887) (lf 4228259887)) (node (lf 6107586579) (lf 128649974612022) (lf 6107586579) (lf 6107586579)) (node (lf 7986667575) (lf 134704671260708) (lf 7986667575) (lf 7986667575))) (node (node (lf 85232590831888008332066826) (lf 102258474139659) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015911276715) (lf 1117015860944044072) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321741) (lf 123157785346106) (lf 6510321741) (lf 6510321741)) (node (lf 3514795) (lf 972862191302819852) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 116557561495636) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 116559775957036) (lf 1613893) (lf 1613893)) (node (lf 59930162520133) (lf 1035937872303915080) (lf 59930162520133) (lf 59930162520133)) (node (lf 3473717) (lf 972888580119150612) (lf 3473717) (lf 3473717)))) (node (node (node (lf 581639) (lf 3441003) (lf 8191120070829955956772) (lf 581639)) (node (lf 90068884532267569981440010) (lf 105563585773596) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 100344237589254090412032012) (lf 136347495612468) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13503516619794991923246) (lf 1035947767908565082) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5570207763) (lf 5771689995) (lf 999906881764573252) (lf 5570207763)) (node (lf 16040452263) (lf 126450682740776) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 136347495612470) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007723) (lf 118759067967536) (lf 1007723) (lf 1007723))) (node (node (lf 18143888236557) (lf 864793387331960843) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356244535) (lf 1053936877918650412) (lf 35738356244535) (lf 35738356244535)) (node (lf 52232909938767) (lf 1008911876090331200) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227925) (lf 972868788372684812) (lf 3227925) (lf 3227925))) (node (node (lf 106113677893777) (lf 1053962168901124186) (lf 106113677893777) (lf 106113677893777)) (node (lf 109964384813188) (lf 11543543852) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808136231) (lf 128649974693964) (lf 61029808136231) (lf 61029808136231)) (node (lf 3350935) (lf 7453277321781414592534) (lf 3350935) (lf 3350935)))) (node (node (node (lf 80999653353768227677749252) (lf 3449251) (lf 1044953871812460580) (lf 80999653353768227677749252)) (node (lf 26941055131661) (lf 10469687324) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1117021358502264884) (lf 14966989007) (lf 14966989007)) (node (lf 974899) (lf 15435874404) (lf 974899) (lf 974899))) (node (node (lf 10537312403) (lf 954857684640038923) (lf 972888582937722942) (lf 10537312403)) (node (lf 105564995944592) (lf 1116998268757737512) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 1117019159478976566) (lf 136904298930377) (lf 136904298930377)) (node (lf 1810621) (lf 1103509465208782916) (lf 1810621) (lf 1810621))) (node (node (lf 121506572230797) (lf 954873077803057163) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 864785691555921964) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 1008911876358930496) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3490077) (lf 972885281047347212) (lf 3490077) (lf 3490077))) (node (node (lf 15235063971) (lf 15436177510) (lf 15235063971) (lf 15235063971)) (node (lf 126457663258823) (lf 136347495350324) (lf 126457663258823) (lf 126457663258823)) (node (lf 1908841) (lf 15704342604) (lf 1908841) (lf 1908841)) (node (lf 3162443) (lf 8560027925209495666714) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3424599) (lf 7453376403172240179226) (lf 1335429)) (node (lf 11074289796) (lf 8043555121041219354652) (lf 11074289796) (lf 11074289796)) (node (lf 14564335817) (lf 1008916274136809524) (lf 14564335817) (lf 14564335817)) (node (lf 59930565173323) (lf 14227898452) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 1695889) (lf 85771235541020) (lf 8781587019075087368230) (lf 1695889)) (node (lf 130304007577741) (lf 864785690750451752) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008921229322158224) (lf 109956934729782) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 765696606900404250) (lf 991349) (lf 991349))) (node (node (lf 14563942549) (lf 5771788299) (lf 14563942549) (lf 14563942549)) (node (lf 11437512784544503578646) (lf 1117009263874179112) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 8043735281518988918842) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162371) (lf 7453151215494289850380) (lf 3162371) (lf 3162371))) (node (node (lf 6375858207) (lf 128652189450316) (lf 6375858207) (lf 6375858207)) (node (lf 5033746499) (lf 981879282807177260) (lf 5033746499) (lf 5033746499)) (node (lf 6778806307) (lf 116561655005256) (lf 6778806307) (lf 6778806307)) (node (lf 3375405) (lf 7453205263087864905748) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155205) (lf 3514795) (lf 7453340377673756033056) (lf 1155205)) (node (lf 57727649128487) (lf 85768618295324) (lf 57727649128487) (lf 57727649128487)) (node (lf 8634058124478159274122) (lf 981901273039798324) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1062978719843958954) (lf 126450683117654) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10805715085) (lf 85771235917852) (lf 972888581998198832) (lf 10805715085)) (node (lf 7449468971) (lf 119852807651368) (lf 7449468971) (lf 7449468971)) (node (lf 14295916691) (lf 981901273039798326) (lf 14295916691) (lf 14295916691)) (node (lf 2039929) (lf 134702523793446) (lf 2039929) (lf 2039929))) (node (node (lf 102814874558611) (lf 116553870131211) (lf 102814874558611) (lf 102814874558611)) (node (lf 855787295844221098) (lf 15435874344) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241755165) (lf 136351925076026) (lf 6241755165) (lf 6241755165)) (node (lf 3195149) (lf 7010483400919983849484) (lf 3195149) (lf 3195149))) (node (node (lf 10625756967207516225564) (lf 14228217940) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 55531042021443) (lf 1053936877918928940) (lf 55531042021443) (lf 55531042021443)) (node (lf 59930430971941) (lf 126457259802696) (lf 59930430971941) (lf 59930430971941)) (node (lf 3408183) (lf 972891878654083092) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13422952580) (lf 3309935) (lf 7674638258362913259556) (lf 13422952580)) (node (lf 129204227498147) (lf 109961632350236) (lf 129204227498147) (lf 129204227498147)) (node (lf 1695823) (lf 1053962166686400564) (lf 1695823) (lf 1695823)) (node (lf 16040943823) (lf 9150621008329054142554) (lf 16040943823) (lf 16040943823))) (node (node (lf 10403111059) (lf 6711214091) (lf 1044943977549987910) (lf 10403111059)) (node (lf 35737416622121) (lf 864793387331960872) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 14630469686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1007709) (lf 134703731900490) (lf 1007709) (lf 1007709))) (node (node (lf 51129505521685) (lf 102260353220619) (lf 51129505521685) (lf 51129505521685)) (node (lf 11732417495893935505438) (lf 954857684640120876) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15101321435) (lf 954868679890862144) (lf 15101321435) (lf 15101321435)) (node (lf 3227927) (lf 7453250294686092181516) (lf 3227927) (lf 3227927))) (node (node (lf 15100813457) (lf 123154631262304) (lf 15100813457) (lf 15100813457)) (node (lf 1630279) (lf 136350985551916) (lf 1630279) (lf 1630279)) (node (lf 131407277777123) (lf 119853479051340) (lf 131407277777123) (lf 131407277777123)) (node (lf 3473729) (lf 936849887629803542) (lf 3473729) (lf 3473729)))) (node (node (node (lf 86321394720901) (lf 3187075) (lf 828759099599880230) (lf 86321394720901)) (node (lf 26941055082509) (lf 8634058096983858167836) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 102260353220662) (lf 16040714443) (lf 16040714443)) (node (lf 811091) (lf 136354877866086) (lf 811091) (lf 811091))) (node (node (lf 14295474325) (lf 981879286095626284) (lf 972888583474593862) (lf 14295474325)) (node (lf 3557187619) (lf 109957874253864) (lf 3557187619) (lf 3557187619)) (node (lf 1117015867454554312) (lf 864793388137316410) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 17248805055) (lf 1044943973456347206) (lf 17248805055) (lf 17248805055))) (node (node (lf 6936696433977169445004) (lf 1008916277022687304) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691421881) (lf 8265006130714777223212) (lf 106115691421881) (lf 106115691421881)) (node (lf 123710025179345) (lf 1053947873035321408) (lf 123710025179345) (lf 123710025179345)) (node (lf 3244321) (lf 7674755338759085572108) (lf 3244321) (lf 3244321))) (node (node (lf 12013887651) (lf 16644137080) (lf 12013887651) (lf 12013887651)) (node (lf 57729259987013) (lf 981886979388424244) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500755017) (lf 1008922871206690900) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391821) (lf 6494019610548032061466) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 7453250302382673575962) (lf 155653)) (node (lf 55528894275619) (lf 85767007567900) (lf 55528894275619) (lf 55528894275619)) (node (lf 119310502125765) (lf 105558217064500) (lf 119310502125765) (lf 119310502125765)) (node (lf 57731139051561) (lf 981901273710936148) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 774698310208405636) (lf 3441021) (lf 891813892429758502) (lf 774698310208405636)) (node (lf 11068532859376786292748) (lf 123155772080156) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 12482723894) (lf 1712209) (lf 1712209)) (node (lf 2007267) (lf 1103472078054785036) (lf 2007267) (lf 2007267))) (node (node (lf 47832447049751) (lf 1053936880133685292) (lf 972891882277961802) (lf 47832447049751)) (node (lf 12550824099) (lf 123151745384488) (lf 12550824099) (lf 12550824099)) (node (lf 52232909905995) (lf 900822185156345914) (lf 52232909905995) (lf 52232909905995)) (node (lf 140753999085790) (lf 1044949471014486096) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 8117414157133615890572) (lf 116553870311435) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197744817) (lf 7822320301741961707564) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345441489) (lf 136352327729216) (lf 141302345441489) (lf 141302345441489)) (node (lf 3211559) (lf 5682272796012252938260) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335443) (lf 3473755) (lf 6272631663363885400096) (lf 1335443)) (node (lf 56628540137507) (lf 85767007666204) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979623499) (lf 1117002666804314164) (lf 58829979623499) (lf 58829979623499)) (node (lf 109412288167125515646877738) (lf 136353669906516) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1695903) (lf 85767007469579) (lf 999900283755282474) (lf 1695903)) (node (lf 8707655931444491223180) (lf 1008900880973791272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 13422362678) (lf 1728595) (lf 1728595)) (node (lf 2007253) (lf 134704671227936) (lf 2007253) (lf 2007253))) (node (node (lf 1777825) (lf 6711312395) (lf 1777825) (lf 1777825)) (node (lf 1531963) (lf 119853479051304) (lf 1531963) (lf 1531963)) (node (lf 999919527894007962) (lf 102261292974138) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 6125012663782550487052) (lf 3252619) (lf 3252619))) (node (node (lf 12819095707) (lf 116557561380948) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 1116987273641558060) (lf 14161584323) (lf 14161584323)) (node (lf 7181459491) (lf 8634058121173113978952) (lf 7181459491) (lf 7181459491)) (node (lf 3522861) (lf 7453232284685629177876) (lf 3522861) (lf 3522861)))) (node (node (node (lf 11074117765) (lf 3457381) (lf 828753601907441700) (lf 11074117765)) (node (lf 1333122667527872548) (lf 8043618171436002656284) (lf 1333122667527872548) (lf 1333122667527872548)) (node (lf 51132458688525) (lf 14227767348) (lf 51132458688525) (lf 51132458688525)) (node (lf 7315742765) (lf 1117019159478976598) (lf 7315742765) (lf 7315742765))) (node (node (lf 1712273) (lf 1116978478823964700) (lf 909831590682116158) (lf 1712273)) (node (lf 11879702695) (lf 136347495333928) (lf 11879702695) (lf 11879702695)) (node (lf 51132995625029) (lf 1117009263874179126) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905775456441) (lf 1103509463195516966) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6862900449933387776138) (lf 119856096297014) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12953559227) (lf 837764092583641132) (lf 12953559227) (lf 12953559227)) (node (lf 15101305045) (lf 8265042170506912530496) (lf 15101305045) (lf 15101305045)) (node (lf 3162383) (lf 7231862344203410636812) (lf 3162383) (lf 3162383))) (node (node (lf 123705863954589) (lf 9328951382) (lf 123705863954589) (lf 123705863954589)) (node (lf 55531042086981) (lf 8634058105779951190060) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678058756990325784612) (lf 1008922871206674508) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3440955) (lf 7453205264187376533526) (lf 3440955) (lf 3440955)))) (node (node (node (lf 614411) (lf 3473779) (lf 8560145024297365651492) (lf 614411)) (node (lf 6862972516324592599178) (lf 10469605404) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302214727) (lf 15033172020) (lf 5302214727) (lf 5302214727)) (node (lf 974965) (lf 1053965465221365856) (lf 974965) (lf 974965))) (node (node (lf 1220629) (lf 94561490010123) (lf 1044946176573243466) (lf 1220629)) (node (lf 11215908654132681342992) (lf 102261292744744) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104422856248672278) (lf 15033172022) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105565) (lf 134705745166440) (lf 2105565) (lf 2105565))) (node (node (lf 88521223397525) (lf 954868679756480523) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 1053936877918666796) (lf 12953575611) (lf 12953575611)) (node (lf 14967070879) (lf 116561118134336) (lf 14967070879) (lf 14967070879)) (node (lf 3195163) (lf 882806691430170636) (lf 3195163) (lf 3195163))) (node (node (lf 2617548835) (lf 1117015862219309152) (lf 2617548835) (lf 2617548835)) (node (lf 98530627489893313900199942) (lf 5771804724) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407143297191) (lf 1053965465221333068) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178821) (lf 7010483408616565243930) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 286731) (lf 3375445) (lf 7453277323980437848090) (lf 286731)) (node (lf 29140078338053) (lf 85768618180636) (lf 29140078338053) (lf 29140078338053)) (node (lf 128107668906183) (lf 105559827677236) (lf 128107668906183) (lf 128107668906183)) (node (lf 16644907238) (lf 9150566961834990714964) (lf 16644907238) (lf 16644907238))) (node (node (lf 385041) (lf 3383707) (lf 999900283486847014) (lf 385041)) (node (lf 97318390292621) (lf 10469802012) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 954868679756480566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023635) (lf 1044912087619141644) (lf 2023635) (lf 2023635))) (node (node (lf 1237141) (lf 105557411659787) (lf 1071975472126869578) (lf 1237141)) (node (lf 1387137825643986964) (lf 136347495530536) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 104576584825608357357961242) (lf 102260353368122) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 135255903944894) (lf 127557845344360) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 4228128799) (lf 119856096297036) (lf 4228128799) (lf 4228128799)) (node (lf 9445602264933595545760) (lf 900814490185564204) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9445746397716005191840) (lf 1035937872303718472) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457321) (lf 6272586620770541846548) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1089541) (lf 3162463) (lf 7453232291282698944544) (lf 1089541)) (node (lf 11678310562) (lf 1035913683047710748) (lf 11678310562) (lf 11678310562)) (node (lf 129206509461699) (lf 123151745384500) (lf 129206509461699) (lf 129206509461699)) (node (lf 130307900137643) (lf 1053962166686400598) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 2214731789) (lf 85767678558219) (lf 972891880130478122) (lf 2214731789)) (node (lf 1433647) (lf 1116987273641295912) (lf 1433647) (lf 1433647)) (node (lf 6107619411) (lf 123151745384502) (lf 6107619411) (lf 6107619411)) (node (lf 8121147447) (lf 1103492970386636836) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 136347495333895) (lf 1269787) (lf 1269787)) (node (lf 11585104751532957909018) (lf 123152013983784) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241869901) (lf 8486484160886587736122) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 7010456379322219577356) (lf 3318163) (lf 3318163))) (node (node (lf 14966841503) (lf 1008922874092453972) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 954857685714108460) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 8634085142770878251080) (lf 15772442819) (lf 15772442819)) (node (lf 3375413) (lf 7453340371076686266388) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221798021) (lf 3457383) (lf 7231889378995314442276) (lf 13221798021)) (node (lf 90067113590792198824411146) (lf 8043645193033766928412) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 6711590964) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 8634085152666482901082) (lf 15906726061) (lf 15906726061))) (node (node (lf 1543675923) (lf 5100601355) (lf 891820490707484740) (lf 1543675923)) (node (lf 12819226795) (lf 116553870131240) (lf 12819226795) (lf 12819226795)) (node (lf 12544308438262509879316) (lf 126450683002934) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 9445854497302812360888) (lf 1044928580293558314) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 8043618172539877081226) (lf 442379) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953559197) (lf 94563771777068) (lf 12953559197) (lf 12953559197)) (node (lf 53332690034775) (lf 954868679756578880) (lf 53332690034775) (lf 53332690034775)) (node (lf 3293455) (lf 8560027917512914272268) (lf 3293455) (lf 3293455))) (node (node (lf 10805813393) (lf 119853479051271) (lf 10805813393) (lf 10805813393)) (node (lf 117111478853765) (lf 8634085127377715462188) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616135) (lf 14227767372) (lf 61029942616135) (lf 61029942616135)) (node (lf 3211583) (lf 7453232285785140805654) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1663115) (lf 3375481) (lf 8560199067492894195748) (lf 1663115)) (node (lf 8633913991695749628042) (lf 8634031075386093895708) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7449731143) (lf 136347495727156) (lf 7449731143) (lf 7449731143)) (node (lf 1007735) (lf 128657893703776) (lf 1007735) (lf 1007735))) (node (node (lf 46732801122309) (lf 94563100622859) (lf 1044957171689521246) (lf 46732801122309)) (node (lf 105564995961004) (lf 105558888153128) (lf 105564995961004) (lf 105564995961004)) (node (lf 136903762026697) (lf 819254) (lf 136903762026697) (lf 136903762026697)) (node (lf 2007229) (lf 1103509464806129726) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 1008911878976176192) (lf 86322065875085) (lf 86322065875085)) (node (lf 12819325087) (lf 837764095402262572) (lf 12819325087) (lf 12819325087)) (node (lf 53332555735073) (lf 1116998268757917760) (lf 53332555735073) (lf 53332555735073)) (node (lf 3375389) (lf 1044936278015803404) (lf 3375389) (lf 3375389))) (node (node (lf 11208532131) (lf 819211) (lf 11208532131) (lf 11208532131)) (node (lf 113263121064130) (lf 126450682740788) (lf 113263121064130) (lf 113263121064130)) (node (lf 9076843046387410583718) (lf 819276) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342663) (lf 6493992588950267789338) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490133) (lf 999900282681540634) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 774704901304713244) (lf 94569074278532) (lf 94569074278532)) (node (lf 14564270277) (lf 954873077803057204) (lf 14564270277) (lf 14564270277)) (node (lf 16644907208) (lf 9150593983432754987092) (lf 16644907208) (lf 16644907208))) (node (node (lf 1187979) (lf 85765396856843) (lf 972888581327110182) (lf 1187979)) (node (lf 97318390243469) (lf 136349911810076) (lf 97318390243469) (lf 97318390243469)) (node (lf 123709085573321) (lf 12885426230) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 118757323137046) (lf 1728691) (lf 1728691))) (node (node (lf 1777815) (lf 9328754740) (lf 1777815) (lf 1777815)) (node (lf 1387172460461588500) (lf 116554944118824) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 122610379350171) (lf 1035930175722324026) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249018081) (lf 6051198665889813790732) (lf 17249018081) (lf 17249018081))) (node (node (lf 6375596059) (lf 9328951372) (lf 6375596059) (lf 6375596059)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 1859683) (lf 954873077937373256) (lf 1859683) (lf 1859683)) (node (lf 3260715) (lf 6051252713483388846100) (lf 3260715) (lf 3260715)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 909828290536620064) (lf 2483200005)) (node (lf 126455515504802) (lf 85767678771228) (lf 126455515504802) (lf 126455515504802)) (node (lf 1053955576127045770) (lf 622644) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1071986469458690250) (lf 1053965465221333078) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5436088337) (lf 1008892084880637963) (lf 1044936280431722544) (lf 5436088337)) (node (lf 7449485359) (lf 5100699688) (lf 7449485359) (lf 7449485359)) (node (lf 102157552558725185994768402) (lf 622646) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2040055) (lf 1103509463061299236) (lf 2040055) (lf 2040055))) (node (node (lf 85232590957989897410068490) (lf 105557411676171) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911276699) (lf 128649974808616) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321693) (lf 1053944574500438074) (lf 6510321693) (lf 6510321693)) (node (lf 3547567) (lf 8781343810401557757964) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293649) (lf 1053958868151468043) (lf 53330676293649) (lf 53330676293649)) (node (lf 42336097181763) (lf 9150539918246993887276) (lf 42336097181763) (lf 42336097181763)) (node (lf 59930162520101) (lf 1053952271081832520) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506485) (lf 8191264177221939052564) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1187973) (lf 3457387) (lf 828759099465662500) (lf 1187973)) (node (lf 102816082665643) (lf 900805692481929244) (lf 102816082665643) (lf 102816082665643)) (node (lf 100344827939109294114947084) (lf 1008926169741606964) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943847) (lf 1053962166686482522) (lf 16040943847) (lf 16040943847))) (node (node (lf 1812127763) (lf 119852807553035) (lf 1044942878038360132) (lf 1812127763)) (node (lf 16040583343) (lf 128649974431784) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 1008926169741606966) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007707) (lf 134703329247300) (lf 1007707) (lf 1007707))) (node (node (lf 51129505521691) (lf 900822184887795723) (lf 51129505521691) (lf 51129505521691)) (node (lf 35738356211759) (lf 11543150636) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 105559827775552) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3277077) (lf 828755799320117260) (lf 3277077) (lf 3277077))) (node (node (lf 123705863938193) (lf 14630469643) (lf 123705863938193) (lf 123705863938193)) (node (lf 954873085387358340) (lf 1116987273641754668) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 704588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 855785094336987158) (lf 3375425) (lf 3375425)))) (node (node (node (lf 81000833945388945089052676) (lf 3473785) (lf 828755801064947750) (lf 81000833945388945089052676)) (node (lf 24741897609229) (lf 1116978477548617756) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 16643981364) (lf 16040730831) (lf 16040730831)) (node (lf 1007715) (lf 15704342628) (lf 1007715) (lf 1007715))) (node (node (lf 14295408787) (lf 954857688331354156) (lf 972886384317087812) (lf 14295408787)) (node (lf 1466419) (lf 109956263641128) (lf 1466419) (lf 1466419)) (node (lf 15101272265) (lf 15704342582) (lf 15101272265) (lf 15101272265)) (node (lf 1153055660864929980) (lf 134704671539270) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 103914654638221) (lf 954873081494143048) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028272) (lf 7822284272944942678060) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323032608) (lf 8486511185782886891584) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3522845) (lf 8560172032700990390284) (lf 3522845) (lf 3522845))) (node (node (lf 11476983971) (lf 15704342539) (lf 11476983971) (lf 11476983971)) (node (lf 126457663250626) (lf 102259682132020) (lf 126457663250626) (lf 126457663250626)) (node (lf 66527500755045) (lf 1117021358502264908) (lf 66527500755045) (lf 66527500755045)) (node (lf 3195211) (lf 6272640667264605274138) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597573) (lf 3490135) (lf 972886381498515482) (lf 1597573)) (node (lf 94569074278532) (lf 774704904525938716) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638077641) (lf 109957874253876) (lf 15638077641) (lf 15638077641)) (node (lf 59930565173291) (lf 1117009263874310228) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 1302667) (lf 837755296490422283) (lf 1044953871946678310) (lf 1302667)) (node (lf 103915460010125) (lf 94563100622888) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912791167120) (lf 981894675969933366) (lf 114912791167120) (lf 114912791167120)) (node (lf 958565) (lf 909811794976522266) (lf 958565) (lf 958565))) (node (node (lf 1515669) (lf 119852807651335) (lf 1515669) (lf 1515669)) (node (lf 11437512780695877238806) (lf 6711590952) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253867210) (lf 8265096210403906191418) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3187075) (lf 972858892767887372) (lf 3187075) (lf 3187075))) (node (node (lf 10805829787) (lf 622603) (lf 10805829787) (lf 10805829787)) (node (lf 6644392003) (lf 1008900880974053420) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 9150539933640156676168) (lf 7181492323) (lf 7181492323)) (node (lf 3391789) (lf 972865490374623252) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3539297) (lf 8560172043696106668064) (lf 1220741)) (node (lf 57727649128485) (lf 1053928081825644572) (lf 57727649128485) (lf 57727649128485)) (node (lf 44535388921925) (lf 1008922871206674484) (lf 44535388921925) (lf 44535388921925)) (node (lf 1071985919098699946) (lf 128649974808662) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 11879456909) (lf 1053928081825431563) (lf 8191264192615101841456) (lf 11879456909)) (node (lf 4228243495) (lf 123151745187880) (lf 4228243495) (lf 4228243495)) (node (lf 14698569923) (lf 1008922871206674486) (lf 14698569923) (lf 14698569923)) (node (lf 1693419988264583272) (lf 101166210834470) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120407060603027) (lf 116557561364534) (lf 120407060603027) (lf 120407060603027)) (node (lf 855787295844221082) (lf 15704342568) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105180088500219139439820828) (lf 900825483691229248) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244301) (lf 7453205258689818394636) (lf 3244301) (lf 3244301))) (node (node (lf 87046201075363972919820304) (lf 1117009265149542484) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 11543429164) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731139018789) (lf 128656283091016) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506487) (lf 999917874464931860) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1138699) (lf 3482023) (lf 972874287541518372) (lf 1138699)) (node (lf 129205167038635) (lf 9150485866255372320796) (lf 129205167038635) (lf 129205167038635)) (node (lf 5436465227) (lf 14630469684) (lf 5436465227) (lf 5436465227)) (node (lf 16040943791) (lf 128657491050586) (lf 16040943791) (lf 16040943791))) (node (node (lf 14161207443) (lf 128652189450280) (lf 1071965575314260038) (lf 14161207443)) (node (lf 35737416605737) (lf 102259682132008) (lf 35737416605737) (lf 35737416605737)) (node (lf 47834326425623) (lf 1117012562409111606) (lf 47834326425623) (lf 47834326425623)) (node (lf 893021) (lf 134704134553680) (lf 893021) (lf 893021))) (node (node (lf 10478164982626875818004) (lf 981886979388424203) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 11732417495893667069982) (lf 94563771793452) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 8043735284817523802176) (lf 123710025195679) (lf 123710025195679)) (node (lf 3277079) (lf 7674611223571009454092) (lf 3277079) (lf 3277079))) (node (node (lf 15101075617) (lf 1053965465221333003) (lf 15101075617) (lf 15101075617)) (node (lf 47834058006599) (lf 102258474139700) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108608643271) (lf 1053962166686400588) (lf 128108608643271) (lf 128108608643271)) (node (lf 3506497) (lf 1044936278686892054) (lf 3506497) (lf 3506497)))) (node (node (node (lf 95118293082253) (lf 3219847) (lf 7453277330577507614758) (lf 95118293082253)) (node (lf 59926672416805) (lf 119857237147676) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 981886979388424246) (lf 14966972615) (lf 14966972615)) (node (lf 811059) (lf 136355146301546) (lf 811059) (lf 811059))) (node (node (lf 14295408773) (lf 1008900880973791239) (lf 972891882009526342) (lf 14295408773)) (node (lf 3557187603) (lf 13422362664) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 7822284280641524072506) (lf 1794139) (lf 1794139)) (node (lf 16577847519) (lf 1103509465611436106) (lf 16577847519) (lf 16577847519))) (node (node (lf 8117288054694580748428) (lf 109957874253831) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421873) (lf 864785693166534700) (lf 106115691421873) (lf 106115691421873)) (node (lf 141302345490649) (lf 12885721152) (lf 141302345490649) (lf 141302345490649)) (node (lf 3277089) (lf 972888579582279692) (lf 3277089) (lf 3277089))) (node (node (lf 15235113123) (lf 774704900767809564) (lf 15235113123) (lf 15235113123)) (node (lf 57729796874311) (lf 102261292744756) (lf 57729796874311) (lf 57729796874311)) (node (lf 66527500754985) (lf 1053958868151484500) (lf 66527500754985) (lf 66527500754985)) (node (lf 3457357) (lf 828755800259641370) (lf 3457357) (lf 3457357)))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 7674611231267590848538) (lf 286725)) (node (lf 29140078370853) (lf 954848888546983964) (lf 29140078370853) (lf 29140078370853)) (node (lf 128106595147973) (lf 954868679756480564) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 8486484175180238897236) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 774704907278172292) (lf 3473789) (lf 909828290939273254) (lf 774704907278172292)) (node (lf 11068532857727317475340) (lf 9150593952646429409308) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 53331750412365) (lf 1116994970222805046) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007251) (lf 738667312957390860) (lf 2007251) (lf 2007251))) (node (node (lf 10256632915856606773254) (lf 11543085067) (lf 8191291228506517274698) (lf 10256632915856606773254)) (node (lf 12550824083) (lf 6711509032) (lf 12550824083) (lf 12550824083)) (node (lf 52232909840411) (lf 8265042167208377647162) (lf 52232909840411) (lf 52232909840411)) (node (lf 140753999085758) (lf 134705074339934) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 1302559) (lf 116557561364556) (lf 1302559) (lf 1302559)) (node (lf 106115557171377) (lf 900814489246040108) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345375905) (lf 981894675969966152) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227943) (lf 7453160227091591118868) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597587) (lf 3490139) (lf 7231862355198526914592) (lf 1597587)) (node (lf 88858040197222780681601030) (lf 954848888547082268) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99739700883462732043010058) (lf 116553870311476) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 131407546245323) (lf 1008926169741606998) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695919) (lf 85771235721244) (lf 1044936280029069354) (lf 1695919)) (node (lf 8707709976289488486540) (lf 1035922479140667432) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 116553870311478) (lf 5839167571) (lf 5839167571)) (node (lf 2023543) (lf 1103509462792863776) (lf 2023543) (lf 2023543))) (node (node (lf 14564139169) (lf 128652189450292) (lf 14564139169) (lf 14564139169)) (node (lf 34638576050203) (lf 1053962166686400552) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810525) (lf 12482953274) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 6272586616372495335436) (lf 3260675) (lf 3260675))) (node (node (lf 14966579355) (lf 981901273039798283) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 954857684774584364) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 119860189937736) (lf 15772475619) (lf 15772475619)) (node (lf 3178801) (lf 7453277320681902964756) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3506533) (lf 7453232293481722200100) (lf 13221601413)) (node (lf 1400875) (lf 837755299309240348) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1117009263874179124) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315693645) (lf 15704342614) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879587985) (lf 3489988619) (lf 936853188446388286) (lf 11879587985)) (node (lf 12819243183) (lf 102258474139688) (lf 12819243183) (lf 12819243183)) (node (lf 46734814781461) (lf 119852807929910) (lf 46734814781461) (lf 46734814781461)) (node (lf 141303956185273) (lf 1044926381270302758) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043492070650799079562) (lf 123151745204235) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12685107373) (lf 864785690750517292) (lf 12685107373) (lf 12685107373)) (node (lf 15101304989) (lf 900825485301841984) (lf 15101304989) (lf 15101304989)) (node (lf 3211535) (lf 7453223273088327909388) (lf 3211535) (lf 3211535))) (node (node (lf 12953329823) (lf 126453166162006) (lf 12953329823) (lf 12953329823)) (node (lf 55531042021381) (lf 119858310889516) (lf 55531042021381) (lf 55531042021381)) (node (lf 107598678076771388835266596) (lf 116554944118860) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3473723) (lf 6272631657866327261206) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1155211) (lf 3506547) (lf 972885282657959972) (lf 1155211)) (node (lf 8633859947400709554314) (lf 1116978477548535836) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6375989323) (lf 1117015860944044084) (lf 6375989323) (lf 6375989323)) (node (lf 1007733) (lf 15033204832) (lf 1007733) (lf 1007733))) (node (node (lf 29139004465171) (lf 94561624227851) (lf 999913478834339920) (lf 29139004465171)) (node (lf 106114751783085) (lf 1053944574500093992) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622493385) (lf 1117015860944044086) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105533) (lf 127555697860712) (lf 2105533) (lf 2105533))) (node (node (lf 88521223397517) (lf 105562445103168) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 11543167020) (lf 12953575599) (lf 12953575599)) (node (lf 1008928926708908190) (lf 1008911876090413120) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244315) (lf 909828289194442764) (lf 3244315) (lf 3244315))) (node (node (lf 2885984291) (lf 128649974808587) (lf 2885984291) (lf 2885984291)) (node (lf 98531217785703672605851654) (lf 119852807667764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 15033172044) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227973) (lf 7453205266386399789082) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 855785094605422618) (lf 548875)) (node (lf 55528894341157) (lf 1053928081825529884) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 12885426228) (lf 14564270279) (lf 14564270279)) (node (lf 15638249672) (lf 1008922871475208276) (lf 15638249672) (lf 15638249672))) (node (node (lf 647185) (lf 85764591550475) (lf 1044936279760633894) (lf 647185)) (node (lf 130304007577771) (lf 126454307012636) (lf 130304007577771) (lf 130304007577771)) (node (lf 12396576851988690042896) (lf 105558888153142) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023603) (lf 134704671129620) (lf 2023603) (lf 2023603))) (node (node (lf 1319063) (lf 109955995041803) (lf 1044953874765250640) (lf 1319063)) (node (lf 1387172460461703204) (lf 116554004594728) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 104576584825608357357895706) (lf 981886979388571706) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 2105593) (lf 1103509466953613406) (lf 2105593) (lf 2105593))) (node (node (lf 6375612447) (lf 123151745384459) (lf 6375612447) (lf 6375612447)) (node (lf 9445602264933595480224) (lf 8486403088396713525292) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 9445746397716005126304) (lf 1053952271081635912) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162411) (lf 7010456383720266088468) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 972868789714862112) (lf 1409392645)) (node (lf 126455515504802) (lf 10469408796) (lf 126455515504802) (lf 126455515504802)) (node (lf 129207314800843) (lf 6711509044) (lf 129207314800843) (lf 129207314800843)) (node (lf 131407411962059) (lf 14630469718) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 3288473613) (lf 85771235803164) (lf 909828291610361904) (lf 3288473613)) (node (lf 3288719403) (lf 3624304680) (lf 3288719403) (lf 3288719403)) (node (lf 5839151171) (lf 6711509046) (lf 5839151171) (lf 5839151171)) (node (lf 7986798679) (lf 909817292937314340) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738724379) (lf 136347495333899) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104749883086422042) (lf 1053965465221333032) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241869853) (lf 8634058113476532584506) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 7305604284502109274124) (lf 3326211) (lf 3326211))) (node (node (lf 1318945) (lf 116554944118791) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 8486457131592242069548) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 123158724870216) (lf 15772442787) (lf 15772442787)) (node (lf 3391797) (lf 7453367392674450538516) (lf 3391797) (lf 3391797)))) (node (node (node (lf 188423) (lf 3359083) (lf 7453250307880231714852) (lf 188423)) (node (lf 90068884478223274941366282) (lf 8265006121918684200988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59928820162573) (lf 128649974693940) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906717868) (lf 123159932829786) (lf 15906717868) (lf 15906717868))) (node (node (lf 1812111379) (lf 9328754728) (lf 909834889216999492) (lf 1812111379)) (node (lf 16040452267) (lf 5771804712) (lf 16040452267) (lf 16040452267)) (node (lf 102762974726246480931749908) (lf 128649974693942) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 9445854497302812229816) (lf 134702523875376) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1286173) (lf 1138742) (lf 1286173) (lf 1286173)) (node (lf 12684992669) (lf 981879282806980652) (lf 12684992669) (lf 12684992669)) (node (lf 53332690034767) (lf 105558888251456) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178773) (lf 828753600296828940) (lf 3178773) (lf 3178773))) (node (node (lf 12953329821) (lf 119853479051275) (lf 12953329821) (lf 12953329821)) (node (lf 116561655931074) (lf 123156845821996) (lf 116561655931074) (lf 116561655931074)) (node (lf 61029942616103) (lf 1117009263874179148) (lf 61029942616103) (lf 61029942616103)) (node (lf 3277119) (lf 8560036930209727168534) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1155085) (lf 3408249) (lf 972891879727824932) (lf 1155085)) (node (lf 1417261) (lf 116558702215196) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 15435874356) (lf 14027448523) (lf 14027448523)) (node (lf 974947) (lf 9150639026026098540640) (lf 974947) (lf 974947))) (node (node (lf 10182836931262867980292) (lf 94567328743468) (lf 1071984267011932264) (lf 10182836931262867980292)) (node (lf 97318457409680) (lf 105559827677224) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564368585) (lf 136347495727158) (lf 14564368585) (lf 14564368585)) (node (lf 1941725) (lf 1044939575409836094) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230805) (lf 12885426187) (lf 121506572230805) (lf 121506572230805)) (node (lf 864796144299262110) (lf 8633913990591875072044) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1585320401457348688) (lf 981890278594658368) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 7453340366678639755276) (lf 3391773) (lf 3391773))) (node (node (lf 11476967587) (lf 1138788) (lf 11476967587) (lf 11476967587)) (node (lf 1035941177416278210) (lf 128649974431796) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 9076870068535266164902) (lf 136347495727180) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408201) (lf 7231862351899992031258) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 1138821) (lf 3539285) (lf 7453340374375221149722) (lf 1138821)) (node (lf 11544076450) (lf 774704902915325980) (lf 11544076450) (lf 11544076450)) (node (lf 15638012101) (lf 109956934729780) (lf 15638012101) (lf 15638012101)) (node (lf 1925227) (lf 1035944469373681748) (lf 1925227) (lf 1925227))) (node (node (lf 1302673) (lf 85771235524636) (lf 972891879862042662) (lf 1302673)) (node (lf 130304007577765) (lf 94561624227880) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085524113) (lf 1116998268757737526) (lf 123709085524113) (lf 123709085524113)) (node (lf 1108019663920054450) (lf 1103509462121775126) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1319061) (lf 116553870114827) (lf 1319061) (lf 1319061)) (node (lf 34638307581975) (lf 1053958868151468072) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245066955) (lf 1053944574500241466) (lf 122610245066955) (lf 122610245066955)) (node (lf 17249018049) (lf 6272559594774731063308) (lf 17249018049) (lf 17249018049))) (node (node (lf 4228112407) (lf 128649974611975) (lf 4228112407) (lf 4228112407)) (node (lf 5033730115) (lf 954857684640301100) (lf 5033730115) (lf 5033730115)) (node (lf 6913040483) (lf 954873078876897352) (lf 6913040483) (lf 6913040483)) (node (lf 3309867) (lf 6272613642368306118676) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 936849888300892192) (lf 4630683653)) (node (lf 26940786663461) (lf 981870486713974812) (lf 26940786663461) (lf 26940786663461)) (node (lf 1053962173398212746) (lf 136347495530548) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1071986469458690218) (lf 15033172054) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5436219409) (lf 1008892087766876188) (lf 7453376415266868084784) (lf 5436219409)) (node (lf 3154468903) (lf 116553870114856) (lf 3154468903) (lf 3154468903)) (node (lf 14698586323) (lf 136347495530550) (lf 14698586323) (lf 14698586323)) (node (lf 16712130791) (lf 1044925281758674980) (lf 16712130791) (lf 16712130791))) (node (node (lf 102815008792731) (lf 109955995058183) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911211163) (lf 819240) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 12483067962) (lf 6241820749) (lf 6241820749)) (node (lf 3383707) (lf 6051252709085342334988) (lf 3383707) (lf 3383707))) (node (node (lf 10625612834976808796176) (lf 1053958870366240852) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 46734412128323) (lf 1008900880974135340) (lf 46734412128323) (lf 46734412128323)) (node (lf 55531981545509) (lf 13422592072) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522869) (lf 8560199058696801173524) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646725) (lf 3211631) (lf 7010555471708161441828) (lf 1646725)) (node (lf 129204361732267) (lf 900805693153017884) (lf 129204361732267) (lf 129204361732267)) (node (lf 100344827939107644646129676) (lf 119853479051316) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 131407411994831) (lf 14630551642) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10134659219) (lf 119856096297000) (lf 909835988728627270) (lf 10134659219)) (node (lf 1450033) (lf 442408) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 119853479051318) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007675) (lf 134703463465030) (lf 1007675) (lf 1007675))) (node (node (lf 15944730714125) (lf 102259682131979) (lf 15944730714125) (lf 15944730714125)) (node (lf 35738356211743) (lf 1116987273641361452) (lf 35738356211743) (lf 35738356211743)) (node (lf 12913148743045081579550) (lf 1035933474257207360) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162391) (lf 7231889365801174908940) (lf 3162391) (lf 3162391))) (node (node (lf 123708011454621) (lf 14630871130) (lf 123708011454621) (lf 123708011454621)) (node (lf 116561454579844) (lf 128654404042796) (lf 116561454579844) (lf 116561454579844)) (node (lf 108203214782563847118798886) (lf 136347495612492) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 882806692101259286) (lf 3408193) (lf 3408193)))) (node (node (node (lf 81000834017446539126980612) (lf 3506553) (lf 7453250308979743342630) (lf 81000834017446539126980612)) (node (lf 59926403964965) (lf 981870487385358364) (lf 59926403964965) (lf 59926403964965)) (node (lf 13893198023) (lf 102259682132022) (lf 13893198023) (lf 13893198023)) (node (lf 1007699) (lf 1117021358502264932) (lf 1007699) (lf 1007699))) (node (node (lf 117108525670547) (lf 94567328825388) (lf 972891881875308612) (lf 117108525670547)) (node (lf 3691421747) (lf 954873077803057192) (lf 3691421747) (lf 3691421747)) (node (lf 16711950553) (lf 1117021358502264886) (lf 16711950553) (lf 16711950553)) (node (lf 17248936159) (lf 118760544362566) (lf 17248936159) (lf 17248936159))) (node (node (lf 121506840682637) (lf 109960491614280) (lf 121506840682637) (lf 121506840682637)) (node (lf 175926223028256) (lf 864785692227010604) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212121) (lf 123158187999296) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178785) (lf 7453376395475658784780) (lf 3178785) (lf 3178785))) (node (node (lf 12013854883) (lf 15704612970) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 954865381221548084) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 16643981388) (lf 57731273498697) (lf 57731273498697)) (node (lf 3244363) (lf 828753601236353050) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 7674755346455666966554) (lf 1204363)) (node (lf 11544076420) (lf 8633850931400998748188) (lf 11544076420) (lf 11544076420)) (node (lf 15638143177) (lf 1035937872303685684) (lf 15638143177) (lf 15638143177)) (node (lf 61030076801099) (lf 126458065109076) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1433739) (lf 864776894657298443) (lf 7453277332776530870314) (lf 1433739)) (node (lf 130303739076749) (lf 954857684640038952) (lf 130303739076749) (lf 130303739076749)) (node (lf 123159329751184) (lf 1008916274136809526) (lf 123159329751184) (lf 123159329751184)) (node (lf 958549) (lf 909811795379175450) (lf 958549) (lf 958549))) (node (node (lf 1777813) (lf 119852807651339) (lf 1777813) (lf 1777813)) (node (lf 93696104730988573316399126) (lf 704552) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 999920078253867162) (lf 954865382295502906) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3195139) (lf 5682272791614206427148) (lf 3195139) (lf 3195139))) (node (node (lf 12819112095) (lf 1138764) (lf 12819112095) (lf 12819112095)) (node (lf 97322144410151951708749891) (lf 94564711497772) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 6913024067) (lf 1053952271081717832) (lf 6913024067) (lf 6913024067)) (node (lf 3440941) (lf 972867689397911572) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3375461) (lf 972888580924456992) (lf 1351813)) (node (lf 10920940892388331929636) (lf 10469425180) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 44535388921869) (lf 116554944118836) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941613) (lf 819286) (lf 1941613) (lf 1941613))) (node (node (lf 14026940557) (lf 1053928084040663068) (lf 8781560002974881234992) (lf 14026940557)) (node (lf 7449468967) (lf 6711312424) (lf 7449468967) (lf 7449468967)) (node (lf 14698569875) (lf 116554944118838) (lf 14698569875) (lf 14698569875)) (node (lf 1693419988264583272) (lf 882796794684669990) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 120409073885339) (lf 5771804683) (lf 120409073885339) (lf 120409073885339)) (node (lf 855787295844155546) (lf 1117021358502264872) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101305051) (lf 7822320312737077985344) (lf 15101305051) (lf 15101305051)) (node (lf 3260685) (lf 972865489837752332) (lf 3260685) (lf 3260685))) (node (node (lf 10625756967207516209168) (lf 119852807929867) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 55530505183301) (lf 1116987273641639980) (lf 55530505183301) (lf 55530505183301)) (node (lf 59930162274341) (lf 9150639012831959007304) (lf 59930162274341) (lf 59930162274341)) (node (lf 3522871) (lf 5903651740395191353366) (lf 3522871) (lf 3522871)))) (node (node (node (lf 106507) (lf 3359091) (lf 909828290805055524) (lf 106507)) (node (lf 129204361715875) (lf 85768618475548) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 1117012562409111604) (lf 5436465223) (lf 5436465223)) (node (lf 16040911055) (lf 9150639022727563657306) (lf 16040911055) (lf 16040911055))) (node (node (lf 12013756563) (lf 327687) (lf 936859785516154954) (lf 12013756563)) (node (lf 35737416605713) (lf 954865381221548072) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 123152013983798) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711434936395595868) (lf 16443441336) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 10478164982626875817996) (lf 102261292744715) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 11732412989545260630046) (lf 1008900880973873196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15101321423) (lf 8265096213702441074752) (lf 15101321423) (lf 15101321423)) (node (lf 3293463) (lf 828759097855049740) (lf 3293463) (lf 3293463))) (node (node (lf 123708011454609) (lf 1053965467436007520) (lf 123708011454609) (lf 123708011454609)) (node (lf 56630687899719) (lf 109955995058228) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407277777095) (lf 14630469708) (lf 131407277777095) (lf 131407277777095)) (node (lf 3522881) (lf 6051252716781923729434) (lf 3522881) (lf 3522881)))) (node (node (node (lf 95118293049477) (lf 3375485) (lf 972874287675736102) (lf 95118293049477)) (node (lf 59926403915789) (lf 9150566931048665137180) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714439) (lf 1008908577555300406) (lf 16040714439) (lf 16040714439)) (node (lf 679987) (lf 134701181263908) (lf 679987) (lf 679987))) (node (node (lf 117108525670533) (lf 1008900880973791243) (lf 8560226107782356140102) (lf 117108525670533)) (node (lf 3959873587) (lf 116553870311464) (lf 3959873587) (lf 3959873587)) (node (lf 52233044189259) (lf 8043645209526441345082) (lf 52233044189259) (lf 52233044189259)) (node (lf 16577847487) (lf 1044946172479602762) (lf 16577847487) (lf 16577847487))) (node (node (lf 8117414157133615939732) (lf 109957874253835) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691389105) (lf 8633941012189639344172) (lf 106115691389105) (lf 106115691389105)) (node (lf 123710025179297) (lf 126456722931776) (lf 123710025179297) (lf 123710025179297)) (node (lf 3326241) (lf 8191264172823892541452) (lf 3326241) (lf 3326241))) (node (node (lf 8338730055520019054755) (lf 85765396955164) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729796874309) (lf 1053944574500094004) (lf 57729796874309) (lf 57729796874309)) (node (lf 57731273269289) (lf 14227783764) (lf 57731273269289) (lf 57731273269289)) (node (lf 3490125) (lf 7010528444612839030810) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 548871) (lf 3342673) (lf 8191120065332397817882) (lf 548871)) (node (lf 55528357437477) (lf 981870486713860124) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512069) (lf 105558888153140) (lf 13490512069) (lf 13490512069)) (node (lf 136904835915977) (lf 8634058127770183745620) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 139275) (lf 3506557) (lf 936849888703545382) (lf 139275)) (node (lf 11068532859376786243596) (lf 1035913683048103964) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750395977) (lf 900825483422728246) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007219) (lf 765688910721662988) (lf 2007219) (lf 2007219))) (node (node (lf 10256777031044682629126) (lf 11543863340) (lf 999917878088810570) (lf 10256777031044682629126)) (node (lf 102266595197074) (lf 128649974612008) (lf 102266595197074) (lf 102266595197074)) (node (lf 50033349713947) (lf 109963645616186) (lf 50033349713947) (lf 50033349713947)) (node (lf 140753998954686) (lf 122060287205470) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 2214846491) (lf 9328836684) (lf 2214846491) (lf 2214846491)) (node (lf 106115288670369) (lf 8043681230626878980140) (lf 106115288670369) (lf 106115288670369)) (node (lf 9445746397716005191888) (lf 1008916274136842312) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3309863) (lf 6051225691885624573972) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597603) (lf 3539291) (lf 8560027928508030550048) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1008892084880834588) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 5771984948) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131407546245291) (lf 119853479051350) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 927837191354318986) (lf 954848888546885643) (lf 7674755355251759988778) (lf 927837191354318986)) (node (lf 8707709974640019669132) (lf 1053936877918584872) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 5771984950) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 134702523777060) (lf 8121147495) (lf 8121147495))) (node (node (lf 1777849) (lf 425995) (lf 1777849) (lf 1777849)) (node (lf 32439015923739) (lf 14630469672) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510321755) (lf 8265123232001670463546) (lf 6510321755) (lf 6510321755)) (node (lf 3285391) (lf 6493947545257412608012) (lf 3285391) (lf 3285391))) (node (node (lf 12819095703) (lf 981901276328181844) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 8043735273822407524396) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 1008916274405441608) (lf 15504007363) (lf 15504007363)) (node (lf 3211569) (lf 909828289731313684) (lf 3211569) (lf 3211569)))) (node (node (node (lf 11074183301) (lf 3539301) (lf 8560036937906308562980) (lf 11074183301)) (node (lf 25841543503907) (lf 102265050841116) (lf 25841543503907) (lf 25841543503907)) (node (lf 51132727140421) (lf 119852807929908) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315693613) (lf 1117021358502264918) (lf 7315693613) (lf 7315693613))) (node (node (lf 14027071633) (lf 3624206347) (lf 999903583229689918) (lf 14027071633)) (node (lf 16040468655) (lf 105557411676200) (lf 16040468655) (lf 16040468655)) (node (lf 51132995510293) (lf 123151745466422) (lf 51132995510293) (lf 51132995510293)) (node (lf 136904835801273) (lf 101166479269930) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8043618172539944263818) (lf 9328951350) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12685107357) (lf 94563100688428) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 8486403099391829803072) (lf 14832803997) (lf 14832803997)) (node (lf 3244303) (lf 7674584201973245181964) (lf 3244303) (lf 3244303))) (node (node (lf 15100813471) (lf 1138774) (lf 15100813471) (lf 15100813471)) (node (lf 97926681079912863791333380) (lf 9150566939844758159404) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678076773038304034852) (lf 1035944469373550668) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3506491) (lf 8560027923010472411158) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1269899) (lf 3539315) (lf 8560172045895129923620) (lf 1269899)) (node (lf 8633913991695816810634) (lf 954848889621086236) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449731147) (lf 128649974808628) (lf 7449731147) (lf 7449731147)) (node (lf 958563) (lf 126458870415456) (lf 958563) (lf 958563))) (node (node (lf 46732801122323) (lf 837764092583575563) (lf 1044949475108126800) (lf 46732801122323)) (node (lf 106114751766673) (lf 12482723880) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930389) (lf 126450683117622) (lf 136904298930389) (lf 136904298930389)) (node (lf 2007277) (lf 134704671473726) (lf 2007277) (lf 2007277))) (node (node (lf 103914654638235) (lf 981890277923356683) (lf 103914654638235) (lf 103914654638235)) (node (lf 12953575583) (lf 1116987273641377836) (lf 12953575583) (lf 12953575583)) (node (lf 1843297) (lf 105559827857472) (lf 1843297) (lf 1843297)) (node (lf 3277083) (lf 936849886958714892) (lf 3277083) (lf 3277083))) (node (node (lf 6644080675) (lf 128652189450340) (lf 6644080675) (lf 6644080675)) (node (lf 98531217821735768226848774) (lf 123151745204276) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076870068535266394278) (lf 1117015860944044108) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227975) (lf 972865490777276442) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 548883) (lf 3424597) (lf 909828290133966874) (lf 548883)) (node (lf 55528894275589) (lf 10469310492) (lf 55528894275589) (lf 55528894275589)) (node (lf 15638012103) (lf 1116998268757737524) (lf 15638012103) (lf 15638012103)) (node (lf 136355080093896) (lf 8634085149367948017748) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 385035) (lf 85771235426332) (lf 1071957877524906022) (lf 385035)) (node (lf 95119232770189) (lf 128653330300956) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396644407632502292496) (lf 1008911876090232886) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1859795) (lf 101165137092630) (lf 1859795) (lf 1859795))) (node (node (lf 14563942551) (lf 109960491499572) (lf 8781695128555888640080) (lf 14563942551)) (node (lf 1387172460461703188) (lf 981901273039798312) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584816600607743361050) (lf 1008908577555447866) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 2105569) (lf 1103512766159634536) (lf 2105569) (lf 2105569))) (node (node (lf 2080595991) (lf 123154631229516) (lf 2080595991) (lf 2080595991)) (node (lf 9445602263833815416992) (lf 8633977040986658373676) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 9445746397715736690848) (lf 13422395464) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3195179) (lf 7453178241490100633620) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2483134469) (lf 3342687) (lf 7453250305681208459296) (lf 2483134469)) (node (lf 15436406946) (lf 85767007682588) (lf 15436406946) (lf 15436406946)) (node (lf 129207314768067) (lf 126450682921012) (lf 129207314768067) (lf 129207314768067)) (node (lf 131407411962027) (lf 1117012562409111638) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 5435957261) (lf 981870486713761803) (lf 936849889374634032) (lf 5435957261)) (node (lf 3288719399) (lf 102258474123304) (lf 3288719399) (lf 3288719399)) (node (lf 5839151123) (lf 126450682921014) (lf 5839151123) (lf 5839151123)) (node (lf 7986798647) (lf 1103496268921569316) (lf 7986798647) (lf 7986798647))) (node (node (lf 85231410240267290920763402) (lf 136348770959412) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 103916399583387) (lf 15033172008) (lf 103916399583387) (lf 103916399583387)) (node (lf 6510321749) (lf 1008908577824047162) (lf 6510321749) (lf 6510321749)) (node (lf 3449251) (lf 7453178237092054122508) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293663) (lf 116554944118795) (lf 53330676293663) (lf 53330676293663)) (node (lf 15235375299) (lf 8634031084182186917932) (lf 15235375299) (lf 15235375299)) (node (lf 57731139264581) (lf 9150593976835685220424) (lf 57731139264581) (lf 57731139264581)) (node (lf 3424565) (lf 7674755343157132083220) (lf 3424565) (lf 3424565)))) (node (node (node (lf 319495) (lf 3391851) (lf 7674611236765148987428) (lf 319495)) (node (lf 90068884532267570048622602) (lf 864776897073512476) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939109294114947140) (lf 704564) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1957999) (lf 9150593986731289870426) (lf 1957999) (lf 1957999))) (node (node (lf 3422724115) (lf 116553870016523) (lf 936856486981271620) (lf 3422724115)) (node (lf 12819226791) (lf 6711328808) (lf 12819226791) (lf 12819226791)) (node (lf 12544308438262509764628) (lf 704566) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 9445854496202495295672) (lf 134704671359024) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 18143888236565) (lf 136348770959414) (lf 18143888236565) (lf 18143888236565)) (node (lf 1564735) (lf 1008900880973856812) (lf 1564735) (lf 1564735)) (node (lf 53332690001999) (lf 981890277923455040) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195157) (lf 7453232280287582666764) (lf 3195157) (lf 3195157))) (node (node (lf 15100813469) (lf 1053962166686400523) (lf 15100813469) (lf 15100813469)) (node (lf 954873085387358340) (lf 1053936877919043628) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 57731273252903) (lf 123151745466444) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309887) (lf 7453250300183650320406) (lf 3309887) (lf 3309887)))) (node (node (node (lf 42334217805837) (lf 3424633) (lf 8560226089090658467876) (lf 42334217805837)) (node (lf 26941055131685) (lf 85768618557468) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 15704342580) (lf 14027448519) (lf 14027448519)) (node (lf 974931) (lf 136354475212896) (lf 974931) (lf 974931))) (node (node (lf 10182981046450943836164) (lf 954857684640038919) (lf 7674755366246876266558) (lf 10182981046450943836164)) (node (lf 105564995960976) (lf 12885426216) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885013) (lf 15435874358) (lf 16711885013) (lf 16711885013)) (node (lf 1941693) (lf 134704671522884) (lf 1941693) (lf 1941693))) (node (node (lf 103914386186381) (lf 109956263641099) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581121) (lf 7379562415175108132908) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 8634058116775067467840) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3440925) (lf 7674728317161321299980) (lf 3440925) (lf 3440925))) (node (node (lf 12013838499) (lf 15435874315) (lf 12013838499) (lf 12013838499)) (node (lf 126457260597442) (lf 442420) (lf 126457260597442) (lf 126457260597442)) (node (lf 9076870067985174806694) (lf 15435874380) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3457353) (lf 7453223280784909303834) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204357) (lf 3408215) (lf 7453367395972985421850) (lf 1204357)) (node (lf 94569074278532) (lf 7822194192156302082076) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668971721) (lf 981894675969933364) (lf 128107668971721) (lf 128107668971721)) (node (lf 61030211084363) (lf 1053958868151599188) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1433745) (lf 85765531074571) (lf 8560226090190170095654) (lf 1433745)) (node (lf 103915728511117) (lf 837764092583575592) (lf 103915728511117) (lf 103915728511117)) (node (lf 123159329751240) (lf 109956263641142) (lf 123159329751240) (lf 123159329751240)) (node (lf 2007157) (lf 1044917585177280534) (lf 2007157) (lf 2007157))) (node (node (lf 12416458901) (lf 116557561364532) (lf 12416458901) (lf 12416458901)) (node (lf 11437512784544503578662) (lf 14227767336) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 12482871354) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248821441) (lf 7010429357724455305228) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375596055) (lf 128649974611979) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 94563771973676) (lf 5570601027) (lf 5570601027)) (node (lf 7181475939) (lf 8634031099575349706824) (lf 7181475939) (lf 7181475939)) (node (lf 3326251) (lf 7010483405318030360596) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4630814725) (lf 3490145) (lf 1044936279357980704) (lf 4630814725)) (node (lf 57727112241189) (lf 1008892084880850972) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053962173196812426) (lf 116554004594740) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1071986469458493610) (lf 1117015860944044118) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187981) (lf 85768618082315) (lf 7674755358550294872112) (lf 1187981)) (node (lf 4228243499) (lf 5771788328) (lf 4228243499) (lf 4228243499)) (node (lf 14295916739) (lf 116554004594742) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 101166210785318) (lf 2023655) (lf 2023655))) (node (node (lf 120407194837147) (lf 5100716043) (lf 120407194837147) (lf 120407194837147)) (node (lf 102816351084699) (lf 136347495727144) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 126456320278586) (lf 6241820701) (lf 6241820701)) (node (lf 3178765) (lf 6272613637970259607564) (lf 3178765) (lf 3178765))) (node (node (lf 10625756950164884652048) (lf 14227767307) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 55530505150531) (lf 94564711579692) (lf 55530505150531) (lf 55530505150531)) (node (lf 59930430971973) (lf 1117002666804543560) (lf 59930430971973) (lf 59930430971973)) (node (lf 3359031) (lf 8781559987581718446100) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646737) (lf 3285391) (lf 7231916400593078714404) (lf 1646737)) (node (lf 102815948431523) (lf 8486403079600620503068) (lf 102815948431523) (lf 102815948431523)) (node (lf 100344827939109294114897932) (lf 1035947767908483124) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 131407411994799) (lf 126458467762266) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 10403094675) (lf 123151745089547) (lf 936857586492899398) (lf 10403094675)) (node (lf 35737416622125) (lf 136347495350312) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 1053962166686400566) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1007725) (lf 108864000188486) (lf 1007725) (lf 1007725))) (node (node (lf 18143888187405) (lf 954865381221548043) (lf 18143888187405) (lf 18143888187405)) (node (lf 96111964126363120197550110) (lf 94563100704812) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123710025195727) (lf 12885524544) (lf 123710025195727) (lf 123710025195727)) (node (lf 3211543) (lf 7305676342096147333132) (lf 3211543) (lf 3211543))) (node (node (lf 12953329809) (lf 123152013983755) (lf 12953329809) (lf 12953329809)) (node (lf 116561655931012) (lf 9150638997438796218412) (lf 116561655931012) (lf 116561655931012)) (node (lf 108203214755541699262988326) (lf 1008926169741606988) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3440961) (lf 909828289865531414) (lf 3440961) (lf 3440961)))) (node (node (node (lf 81000834017453136398098442) (lf 3539321) (lf 972870989140803622) (lf 81000834017453136398098442)) (node (lf 59926403964941) (lf 8486484144393913319452) (lf 59926403964941) (lf 59926403964941)) (node (lf 14966972619) (lf 954865381221548086) (lf 14966972619) (lf 14966972619)) (node (lf 1007667) (lf 16643981412) (lf 1007667) (lf 1007667))) (node (node (lf 10537312389) (lf 981879282806915083) (lf 1044953873959944260) (lf 10537312389)) (node (lf 3959857203) (lf 1008916274136809512) (lf 3959857203) (lf 3959857203)) (node (lf 16711885001) (lf 16643981366) (lf 16711885001) (lf 16711885001)) (node (lf 17248936127) (lf 1103509465343000646) (lf 17248936127) (lf 17248936127))) (node (node (lf 121506572181645) (lf 981894675969933323) (lf 121506572181645) (lf 121506572181645)) (node (lf 175926222913568) (lf 8043645201829859950636) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025212113) (lf 1035933474257403968) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211553) (lf 972886380558991372) (lf 3211553) (lf 3211553))) (node (node (lf 15235080355) (lf 16643981323) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453701) (lf 102260353220660) (lf 44535120453701) (lf 44535120453701)) (node (lf 57731273498665) (lf 981901273039814740) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342667) (lf 7453232287984164061210) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 972888580521803802) (lf 1335435)) (node (lf 1368103) (lf 94568469331996) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769540) (lf 1053952271081603124) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 109412288176133265261609034) (lf 128657088397396) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1695883) (lf 900805692213133323) (lf 855785095679164458) (lf 1695883)) (node (lf 6936768500368374268044) (lf 94563771711528) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229322158224) (lf 109957874253878) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 958517) (lf 1103509462390210586) (lf 958517) (lf 958517))) (node (node (lf 14564139157) (lf 119856096297012) (lf 14564139157) (lf 14564139157)) (node (lf 16711688377) (lf 136347495612456) (lf 16711688377) (lf 16711688377)) (node (lf 999920078253801626) (lf 8634031091878768312378) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3219847) (lf 7453160222693544607756) (lf 3219847) (lf 3219847))) (node (node (lf 14966595743) (lf 136348770959436) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1053936877918847020) (lf 13356277955) (lf 13356277955)) (node (lf 6913024035) (lf 13422477384) (lf 6913024035) (lf 6913024035)) (node (lf 3457325) (lf 8560027921910960783380) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3391845) (lf 6272640672762163413028) (lf 1613957)) (node (lf 1333122667058085924) (lf 1116978477548355612) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 59928551710789) (lf 1035944469373550644) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742821) (lf 136347495727190) (lf 7315742821) (lf 7315742821))) (node (node (lf 1319057) (lf 10469212171) (lf 972891880533131312) (lf 1319057)) (node (lf 7449600047) (lf 126450682724392) (lf 7449600047) (lf 7449600047)) (node (lf 981901281160872082) (lf 1053958868151468086) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 206716307161204) (lf 134704671277094) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 120409073901723) (lf 9328836662) (lf 120409073901723) (lf 120409073901723)) (node (lf 846779546229620890) (lf 16643981352) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853205) (lf 900825484362317888) (lf 14832853205) (lf 14832853205)) (node (lf 3293453) (lf 6272631652368769122316) (lf 3293453) (lf 3293453))) (node (node (lf 10805829789) (lf 119856096297046) (lf 10805829789) (lf 10805829789)) (node (lf 42336097181701) (lf 8265123224305089069100) (lf 42336097181701) (lf 42336097181701)) (node (lf 107598678076773038304280644) (lf 136352864600136) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 828747003898052630) (lf 3359035) (lf 3359035)))) (node (node (node (lf 221195) (lf 3391859) (lf 936849888569327652) (lf 221195)) (node (lf 129205167055019) (lf 1035913683047907356) (lf 129205167055019) (lf 129205167055019)) (node (lf 6376005711) (lf 123152013983796) (lf 6376005711) (lf 6376005711)) (node (lf 16040911023) (lf 136354072559706) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161240211) (lf 327691) (lf 118760813297738) (lf 14161240211)) (node (lf 35737416572945) (lf 102260353220648) (lf 35737416572945) (lf 35737416572945)) (node (lf 65426780905495) (lf 1035951066443415606) (lf 65426780905495) (lf 65426780905495)) (node (lf 2105589) (lf 14497022075) (lf 2105589) (lf 2105589))) (node (node (lf 10478164980977407000588) (lf 12482723851) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115691405487) (lf 94564711317548) (lf 106115691405487) (lf 106115691405487)) (node (lf 15101321375) (lf 954868680830386240) (lf 15101321375) (lf 15101321375)) (node (lf 3326231) (lf 7010555458514021908492) (lf 3326231) (lf 3326231))) (node (node (lf 8265006124671624773776) (lf 15033171979) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 47834057990211) (lf 5100716084) (lf 47834057990211) (lf 47834057990211)) (node (lf 131407277777063) (lf 1117012562409111628) (lf 131407277777063) (lf 131407277777063)) (node (lf 3547567) (lf 6125039693076896153626) (lf 3547567) (lf 3547567)))) (node (node (node (lf 6346382602072256233604) (lf 3391869) (lf 855785095410728998) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 1008892085149630492) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040845519) (lf 102261292744758) (lf 16040845519) (lf 16040845519)) (node (lf 111830139851395718072385586) (lf 16443179131) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 954848892909928580) (lf 1008900883859898412) (lf 8781587036667273412678) (lf 954848892909928580)) (node (lf 3691405347) (lf 5771984936) (lf 3691405347) (lf 3691405347)) (node (lf 51133398278219) (lf 864793389747929146) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577716415) (lf 134704671621200) (lf 16577716415) (lf 16577716415))) (node (node (lf 8117414157133615939724) (lf 13422362635) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691389089) (lf 105564659515436) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345490641) (lf 128655746220096) (lf 141302345490641) (lf 141302345490641)) (node (lf 3227941) (lf 8781559983183671934988) (lf 3227941) (lf 3227941))) (node (node (lf 1351717) (lf 85765531172892) (lf 1351717) (lf 1351717)) (node (lf 12101532530700077023300) (lf 12482723892) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 66527500738633) (lf 1117009263874195540) (lf 66527500738633) (lf 66527500738633)) (node (lf 3178833) (lf 7231889373497756303386) (lf 3178833) (lf 3178833)))))))
set_option maxRecDepth 524288 in
private def p31908 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x489c905812120560dc417147639f96034c0268191064a018409787650ec621a443d87590eee489c905812124a240aa3a2c06504da020a03fc06100ca094412781e504da01fc82240918f221e3c434887b0eb21d140488106a4db03347c240918aa20242935c76704a148761a2833c8ecf48743b347cf905a1f3a934c6e30de20e22905d085062a3f5a3fbc7d10fed1d8643c87608f0f004c9058786820b032c082526781760bba932c02507a9498e1049120a3e347c4128512580d24492930c03d00b11d263a48090a46f013c91b525f89e6164292ec40f00b1496e064846f014d4966064925788e2029a92ac2c705dd1d4e42b8752a4a707341c7525186e206d28d1c0bd03051d0e04891a30e8510d60358434a49f0ad48db47f390f61fca926c0690582029a8e6c091239a041a21cc06b0871492e16180a6a493026405282eca48f1ac4894443588da10d2922c09905dd490e8f08070a48309b4176523f812a0284176523d86a206d291dc7430121217e440885f0cfd0d5e19283568f9b215c3e6523986de09b4174523781a6063c0308325062a04bc9139235a39e1d928d9c39308ba1c76009809123661c72919c82d0f29470603491c0a27b15a422f913c8fcb21a43f2523183da0a923f5c7d10fd548be1be82eea3c34784048522d8e8a0242915c325237f02448df812ea27b0244248913d0e8548a605d82e8a44f034c082424b864a092a912c5270956152c285521b8142486a911c0610495488616d83768f8322043e0521fa39e1de290ec8570f25486e04a82eea43302ec9045217818a0bba90ac8070fa21d02909c795105a1cfa908c2c305dd483e13682e2a41b21bc3eb520b905a1ca2904c29305d9481e161822a8d7b1af4902c6dd10da220443f52038f621e2e42d878a8e631cc440951af858646ba8cfc4a10add207e440881e8f7f467c3df486f90e221ba3a5c74b01212036440880ca4031a7c17b830e8e6b0dcc39a87bea3ff07541c651fd85ee0c328fdc5f3224147e62539128a3ef11cc05351f5816e47728f9c24d23e302448d9878e8f1b21e43c651ef90d21e128f6c88b0f7d47ae0358434a3b31a7c18691a70d79474e3c791d305c11ce643d8738a36b46d417051298cfe1b74894885ca37719fc8dd883c80ff010c03f478380c2013c0f491d9049a1e0c8f4c87b0f1d479e0ea838ea3cb013c8ec51e3830e0544048807323c31d0c43c8736a3bf02b413c82e0a3bb019401c807e807700e401d81808e8f1d1c04851db81220f943a387e790d21f9a8ecc1e9044d475e01e914aa3ab1ce48e9c87b0f4d4746035846d014d1c9e3938090a39f21a43ac51cd8eb221a43a347278e4e1d223d4c0910e960b8c395c72b0f51472e43c8754a39308245a9471b809a1c6a8e3c2cf04551d6e42b87668e4f1c9c3ad81048103019404051c5831e04128e1c87b0ec547060f6826aa37f1d8c8d9c87b0e891c8e3ba81b68e3f0dbc22c81b5012246cc3ba414780ce051a38dc0d301221d0c3a287470e361c7c39187750ec61d640db81310a96041a8dec7770e9f21ec3a751bb9116217210ec069043946e63958786909f2204427421d8596099a10ac215003208720a5c067029546de0f48224829703640a551b581221e948d9c8790e8546c616791af83d608aa8d6c01b004e084a89bc03f226d21f643e86dca357030417651a980ce052a3dec47b0b0d1cce39987bca31b46343df41f783ea07dc34a430b81c607fc18547318e6221d28bed17d0f7d469e43687ad91021eb2397c86f0e5e1f5c1b951a585aa0dca8d1c71b0ffe12328d0c6ad07ba13823e9c8370e621f6c1ba47358e6a1f4a10bc043042d467e39a87d306e946761ba831923371f4c3dbc88b0f6d46662b69197901a2204419519583620dd28c9c1cb231d46460d6918f81f205f23d7c7af06ea1cbc3eb518d91161eaa8c5c30f22af1b748ab87ae8d7f1a6435f518985ea088418b486190c219fa407c871101d207640e888b0ed5461e3598704a30b011c10b5183904a20e43e35181901645fe445881ca2fb222c435517b83aa16428bcc33b067a0c0c132517790e21eba8bac1fb059a09928b9c34b0de545c61658262a2df1aec8b6c56d094321bc4388834892f125c04c84a0a2d71c3436551698d3a1294264516783de07b419f516586c60cea89cc3a722711e06170878110f21e928b1c345067d458604a80990ac9457e388915d86921bca2f0c8570eb5176e2ed85e10d29456e04f8028a2b31b74420915790e2220a8aac1ef03e21a528a9c47507d5454623f80a6a29f067c2b246cf8e2a1b3a8a6c45b091d20ae43c882aa297106c02c51498d421b3a8a3c6a10d661b328a2c471093d450e17780a103bd45060608058a27f105402c513d90f21ffa89dc6b30d6e182289cc06b08ea10c22bfc57f0aee1bca89ac06b074244d289bc0c30822016289ac46d086144ce237840907d544c636e837310fe22043ea512f8a561b4c2118641225b1424895c6dd103a44a6445887ca24f189c892c2cd04cd448e0f98262a2431a6435e85c1223f21b441fc881107d0a06140911d8dba1e7c42d8884a2371b4c29584230a1d1256293850a8927124c24a80a6a233037c0a251178d321aac35f5115896e12e401451138daa0bf41a88328846707cc1648232a223149c369854b0956142235dc6990d75) (ReplayFast.packedGroup 6 0x117420790189f670ab40308039016e019403f8883207a013c0f480b10236049c92881870f2647a43ad877b1f6648b2885d03d110607a401c8745220f02c44344fb1816e01fc441903d1f6202c40208745228d441634186389f6302dc7d84fb7835615927d8c1e9055a00e409392510162061c02782ad00c21e4c8f4875b0ef648b422c8fb1029e03340db81310ace13ec2a691050aca441a7d9c1871f66053c06681b7026213ec2a68fb7220b06ac8834fb78ace116405382d31f6e11848854fb78aca44127d9c4591f5e117c2308fb31f6e06ac8f1523ba4760db2938c0ef0ea71d4c392526f8ece0c8c1b64767825e1d9c128526ba2aa086a928c7450499493e39687aaa4770b4c3815227a212173c87c521387260f9281ed2132066049c81e5225814a0db290fc0390101484e091812121bd3e6632582a085473cec7d182a31f31483e1388868854700b4038429f85461bbc14f51fd8172020a8f1c2d3014d451e0f48869855a21a2002c071000a09328a1c36f06d9424e05e808291170e7c1e948898c960a92443c02f03ca221603892130499220e84281272125220636e83a58fba0dd21d1c3a507461a5243fc461091921e6386914690e30c5c3db87aa90d3474c126477f8efe1e4242dc15510b5219e43288370ad9218e22788618ffa219242dc0cd0f2902460cb80908e37064c38d48598156478a3cac2b70f29092e030824a90af03148a14105831204123c1c2b50f05188e36886228c431b44310461f8da2187a286c6d30a19142636985088b871a6c2e145c58d361712097c05f025d0896027822480eb017403a424d80c20932098c05f026104ce02f813287cb01441f2407180ba01c2213c063084d0f8e02883e287cf01441f34229809e08a2113c04f044d041e0268106884b018c212407380ba01ca03bc05d00ed0c4634f8310861f1a7c18743138d3e0c4a267c69d099d133634e84cc89971a74265430d8d3e0c32128c06104a10ca636a83288a1f1b4c287450b8da6142a24ac6d309290cb636a832c86571b5419546c18d321b02264c69d0991171e34d85c68b7f1a6c2df45c18d361702429c87110c120664388818908321c442048399102218a3fcc8810ff11e6e440879a8edb22043b6472190d21c823bfc8690efd1d4643487508fe321e491d471990f21c623efc8790fe11f763ef87dc8f931f7c3e447b58fbe1ed23d1c7df0f451dce3ef8772906f20e441b48259072209240dc8391035204e41c88128ffb20e43fe477190721dc21cec85b0739213642d88529097216c42547fb90b61fea3f7c85b0fdd210e42d88428e5b222c396484991162132417c88b10911f463e8882e900f1f44403482d905a2162259c85709651dee42b877a8dbb222436e4865910e1b72431c87f0db9217644286dc9053220c36e467f90ce19fa404c8650cfd1f86431867e8e5b217433f453b905214ea259c80909650e763f0839c80271cb400947298e52004a392c72500251c8639080128e331c6400951d7809e493a8e2c0d3009a47128c9c54723253f2e0c38fcaa36f1a7c8fe51758da648928b8c06922e945ae0349170a2a71a848b546cf8d421b3a893c04b227d10c60358430810b0194042408380ca020a219c06b086510de035843684d701a4135426380d2098a132c06904c9099e0348266a24701a4891426980d209a2364c6a10d91134e35184d2a23301a489344d98d46136226ac6a309a9134635184d089af1a8c26b46cb8d421b2a366c6a10d9941d60339118828b019c0a2414380ce050a0a4c067029141161d39152a05700f48a04fcf8186475a0bdc70f0de501fe03f817b0222430a7e5c05f019a053c09747a78b5600a23cfc7b10f1f216c3cf417b80fe05ec08890ac82f701fc3c787a71f9505e60bd86f102f13f2e08890a08f4f04343d34fa39f4605440a78f189f473cec0aa8f988f4f1e9c43dc111201d1e9e0f482b10f4e1e5406687cb8222042c7d347a78222042c3d2d033029e3e9a3cac06103220c94935812e8f1f0444842407f80fe1da23c2cfab0236430a3b4d0c3024e43c23acc039016e1d12170c23505c1093e09090c280ff01fc805907b213a3f4402f8325057607a43ac407f80fe093c3b490031f9e3d64056878f205e0dc40a8819105c6487c0da4769856201840f487851f823c7c0c88325015a09c41288795105a1cfc3b48fd702423f0c0a88071000604ba3c2c1e900c20ac40ca83150f4a3cbc138824d0f0a1e423d2c1e900c20ac4192875984a21d563c882df90d21d64171424f856241d47fb8fcb1e9e01840c8832501a609c41278795105a1da4097815102aa40ac08a8fa280ff01fc16f90031f9e064405b82b105c61d5443c87750f4a1e3c81780b106e206d40a6920f23b91e3e09090a085bf0b7c7e083570f1e02c47f2478f862a06540f482b106ae3f941b8878f0f0b21a43c2900e8f1f018405b87790f2206d4126814d04da47723c2c04f0eb204143b1c11b1f1d0d5e090900e85bf07a4030804f0562064419282510f221e3c434887b0eb21e143bb87cb0ec602c43d38315236e0b7c1ab47a79fae04847e1476383220b8c7eb81211f860dc40da814f02363e12171c191009e0c54913407f9fee01fc058902b0246424a03fcfcb009a064483a8325016e0ac43b1814d23ba01fc13687910f1e21a443d87590f4e)) (q (ReplayFast.packedGroup 6 0xed415183e10ec61c7c0d58fd720ba40ac81990df056a018420690e121aa11a438d4723a3961c8a38fd0ad009e07a415a83b505460f843b1871f1fae005400f82c5056a07a4069876706464174819821304da09343c9877b1f691c7e1da82c5056a07a4030804f014e116491691e904a20c8c38f43e182a240ca151c06d058a01841be811b05d23e8c136824d0f2647a4919877b245a1cfc151807100ee06dc0168031090a3eb489b8fae86b3055408a8fa683bf0ad40f4835907c2077c79d818702163e8c78c80cd0ece0c8c7b281a7058a0df41b641df834e0b1415a81e900c2013c0328111014e1164819818703be1d2c3a4814d24661dec0da923904990f8615a81e9009e0ed47b68f1f1eca034c162806106fa0ba4136824d02363e8c3b383e1064642747be4f6d876a41ec7b68fd700ca0b1415a81e900c2013c069876706461c7c0d590e107c23de6920824c8e3f0ad4030804f0e3e40ca7b6d07b1d351c7e053871f06d93a6e819814f21be04747d343e18f261d6c069809102610ed60c3818f1f850d660868359029a0e740908fd6873b06741c082c5056a07a40c780d324dd0d660ce82c502423f5c15a81e9009e063c0ef8f64845309b412641df80c201948fa80a704da11648f9400580060304441800303be405442d83591e5e0d5c7f2818b1d3a3a6c15a81e900c2013c18a824f1f1e00b40ab810501961d5c3ae85e10e4a1ce43a791e923721d24002807301de08a413b8535076a12a42ce83e1073a21721acc85b06ae3f941ac8fef190300e4149808286b30c543b4814d06b221ee15a81e9009e041401980cb0eae1d743a791e9237203b4126820523ad1da615a81e923ea09b41268791239e1da442dc87b1f811da60278315020a0d667c7824f8236403a0efc88303be093c2c083590ed11f36293882886b307a442d923706b1160603682b503d205447d19039064a09443c891cf05c6042c7e1424f8f0a160412747cb858e0bb22c0c1e910b648dc2c0478582aa1d5612782b503d20c941288791239e0b8c2c0c10d022a3e120efc1df11061da40f48795246e03341acc7cb1f0a046c7eb4297a18607a43ca80cd1f4d077e001888303be1d5415a81e9052e0bbc0f482b5029a47d4136824d0f261f342c0836f06b240e40a7878486b30ad419283588eab053444182b50b0b07a42c28f6d064a09443c891cf05c6043478f4585856a07a48fa826d049a1e448e7810d0242430c1718fd683bf053444181df056a07a42c28297852e3db22c2c14d243d16060c8818720710a5e7d18325021609443aa8f1e83bf000c15a81e9009e42ec14b8003058e02840ef85850b021c2214bc003058e0a5c90f90b6852f000c8778f79216a0c940868121052e0a64905833d190142ee172838723ea3d9285bc0611eda3dfc192819108c247c285ad1f51ef142b6162838105dd42760d5836ca0f70df416282ee990318dc640436186c2029a81ec2950c7207c410c5031858a06ac92c477f858a48623a6c1ab0e9908460f2824d0efe08427e8c5a50c713ed68a181b480ff0e4c1f14003800601fc85640d581aa04227d2c1b700e6221e39c877680ff000c03f90a0844f0e8c1e94011844e00441f2475988f60fca3a6c2d322a11d1623d83f08aa31d4439d407f8006403c44181e9055e01fc138824d24661cfc3c9877b015a01840278003207a061c0a89277036e1d2c03b80310ace116424290cd21ba030c208849880ff000c807800300fe3d9214ec47b07d501fe001829d00fe047486f407f807202dc4418003221601fc11c803500b2438c20a90cc853b000c2a883df007202dc81e888300061d1414e4551807202dc81e81870162220c0f48061055e013c001910b00fe08d411c80cd00b24174871841b224e103c86e90cd236643521efc10b1fad0a7602780b100c2061c15781e9049a47a491684590f22473c06981070e420f7c1c890d507d6441c207823921c501fe7d3800380fe1d64001909d053a046c7b0907b056a402c818815101561d8c7d2802d20f60ad40c381e9019a1d9c193805f009e0d3c3a691cb0ec21c643f881310aa2041c0888fd08aa30e441ef8551216a42ec89990b70e02118485e476384e6221a001c759110640f400182af20063cbc0f487630162055c01692508057112c03940039f6607a40c3805f01620abc027920f047249e4015800324ea09c40a8802d049a1e4c8f492330ef648b439f81b700ee121408d8faf1f6a49ce061914a8007013c15781e924f2000c0c3805f016249cc1388151049a1e443c991e92466473c3ad877b245a1cfc0838131036e01dc04884ab0a5614242428831a2fe20c42b65279a4ee49ca93ac1111e3d483e93a811b03d2483c0169272a41f02c49078f18a4eb046c93a527781620544928527583d202c40d682af1f464944939c1271ef549461388884a3c7009c10c50b988de0faa3a6c74d0eea03b40da830d0f5a1f541b9429d824a42e214dc29d05361bca8a3c0bd02ee0202884d1ed10f93ec601383d08eb3451c3ac8fb28f031e0411347598eb2049c80f475991061d6401c80b71f6208e402c8127083644223acc759228f049c85c47598eb23ece09390a88eb300e405b8061055a3ecc7fb901d009e07a405a8059024204447f28fc103121d6412691e323d208e48a351e3816a21a28a3d22d2042) (ReplayFast.packedGroup 6 0x1b5434c92a0922f1b5434c8913122e247c324927c9f8b41247e28315207d4a8632486dca53f108c284529d894e132a4a1c4cb094e250a94dc06b00ce14fc7c152998b2e09242118622a52f132c884c30f1fd71ed440a4fdf9e4a09e47fc4fbd80ca01a40338f211fd209c47f54f83896a148278ec015003e084a74cce99062a3e0c7de81571e393e2604d801d02113a6603280671fbe3e240ab8f22865b1b540348067065a3a6488452958692019400a8069003e4a4e10c82a6a523217442185be9f17019403480671e4a3f840ab8f8aa51f005400f8218a51b3cec310528b825a27427f1c6d510713e5e4fa8643120d0ca636a83289e5727b431f89f49e2f01940338f171e553ce6355928a9e2f3c5c7cb81551e713cae7958fe29f1b1ed47c6528b86321afc944c73310ed4a1e815838e81ff007400a80fe928f191c4a3528585ee462a941c06500ce15140e7817ea5031cc4265527f813a024c176527d894e3eae7d58828a4f742ec2644f8d90ee1aea795cf8d02ae3caa78bc14f02a23c5a79ec1551e7949e6022808295eb2c4c57e83bd15e90ca6321824910fa47b4194527783f207ec34a52758d2a07ec19f526f83d608b2936d093069a020292dc0bb0516020a928c0c5248306740535239818a48de0cf80a6a46b11f41f8522f85820bb2915c46f0935489e0ce82c507020db2193c6d5064e217a6dcc5ff1b7148662fc85f31b69483e88f86baa417165c2e251f5a40a445a8f8c4310c7547a62828424a3cb0b141b651d7906e21928e6c0690596029a8e5c0dd235146e602691cca367063c0979235020d452e3878702a28f068406cc0d902110f5e23a83d6a287068c19a82cb06d90bc614c80bb01050bae178809705d544fe8bb87d6a267162c2c684f30935449e639910b958218046345107871e40c42c850f98b2a1702878c4a5099543be417883ca1c713d42a2858aa1c3035c0a150df8eda20ca86ac4b509a1430e05e849c87af0e9c1f643cd879a006c1eb50bd85ea1ed418650bb9026219285bc5270add42d629f84b509a542b631f87a6a0f7203441f85bf0cf2132282ec5350786115281ec4b509ad40e609e8180a0671fe4419501d90ba2134311501790921e627ebc7c322ee48027e1c25b22c53f060ea838a9f6b15047d9c13d0a393ebe4098fad90ea1afa7d5c80f09953e9e43686be8f1b14cc3c64fa3896a146a7c7c68b0a353e161a286f28ecf14a43b34f7fa41a0dd20e1c1d30386029a7bcc0f909a53db6074815e9e77213442e4f19a3da1daa76cc25b0c693a6e08f817c99031b7433586be910f21f417b91ed0659221612d833891071fec411487b85ee0cb242dc1ed04c91e9e03180610ed11e9690286be8f2b1bfc19d478d80be01743c2c1b102b91dfe8ba882110de1afa3b4c5970c451d9e253850e8ec7019405c80a68eab01940bf471b873e100c1f5458f8baa212c3f04589808a02022c2c04704311606016804d01560f7c08283e7a3961cda1efc15700e10ed62d28632875715140c1439d9efe17447ba4383858e11cc330437b80ce157405343598a2e41d21abc4f305d3163c371858885bf01c444381b6852f00fc89f416381ae066c0b1814284a30ad40f48884849f050c0a380df0a3508a62d687a6821b13ec2b2410b8a8e1bca046c3ab07521a52045c061056e48aa001c0030e350016052849c80070014054888300060234085901501163cbc05583b48117093c08590150efe3fbc01c80a906ae3f94059901d011608dc8a5902081173f94059901d021640543bf8fef1f1e00cc807877f1fde00e4162808b01520df48a5913705d2408480b826d0b760842085c24f02163cbc05583571fc9042e7c780a906ae3f943b4814d19023fbc42d831510f50236002888300060944046810b0236045416f410b811a0104054811b215a08a4085810c845302a42c080590836438c3bf823720b90436054808b215a046c0449033021a02cc86e811b0082451c14b835900ca40c416281e91fae4384069876706460db40518229239e47bc08391e509ba172486f90d508320fc21acc37b07063b6437942978532020a086c0a9215a046c74d408d811a0a5c08682df9eca02ac819410d852e04347b28359073a3f5a114c7910451023603282c503d20234044808b015200e485682972066016405983f507be04a40d385812062496c16f841b21c23e9c13682ef019a053c126836f0f221e4c3f3875b0ef604c40dc854b21f2489c1f34581a06602cc86e43df8832437216fc03901050a5e16280a9245d094614b82511106046c861923707bd0a5e441800504a2046c04580e30eaa16040a6810b05bd094644180050116094414b8111024e43c40f4923724da1e52128c1e90b0a1d8c19282510f22473c171878d02221e922c2c14d0f0a161216fc1e91eca47d4136824d0f22430c16f8fd68f1b3f0c0a78f848ec73eac0a790388e3f129c2844005800a1c6e7d990a087c3117c3f842a3812a0db20efd19b06e500164418003000a077c06082c505460bba1dad0ad1fc90a8e1be900e83bf03040ef422984520ba20efc2c503be01b485682a3034e04441da810b02f20f840c3903287c30ad43b181e900c2013c82e803d20660f843ba81b506de0ba4136903d049a22f48f480a708b248b21f0c78d1ef10ed608883e0854742b415a81e9009e))) (q (q (ReplayFast.packedGroup 6 0x1f2c1c748918696019403385411f790076359871501fe1b3427780ff013e026c00e856500ce224445489ab112a269a450c12d2025224607f801d1122148c38a809f0136159425288bd1182228445a48c18a96275245ec0651ed2024c03490a304e242c43e587029163027400f822a9123027c04d856500ce23fc44888f9112b04b42a59012803b03fc035806725361acc00e85210946241c38a86cd013e024c0328021002a148c24c83cf112a22a44d5898512e601bc2438f6f077a26c244acf170daa22c42978894916322d427b88a192f214dc34e86d51e2e263c1dd927a803b03fc359929b129a1ac417e86d500ca008400a80690dda149429183cf003a25e447f88b51356263c1dd806f0d3a129449f8f5504922772291c71509ee1b3200ec52501fe1c5435986cd2536253436a801d11e623b434e84a51202219440984c9077613dc474401d8a4a1bb407f87150d661b3494d86b105fa1b54035806500d23c5c291801d0d1e18e444a88a9136a01bc1248f52912b1a7485d88948a473c5c292929b0daa261434e886510262284878401d80ce01ac29185491e2e149407f87150d9a4a6c36a801d11621a6c4d848b190ca20dc2b6848709ee25ca00ecf170a4a1a8400e801f0d3a12948948593114b0c1c34a48a1914a03a44894895894a43c426484f7112a03a445283bb1141225648983bb121d0ca68eb856e84fb25347c480ff120e09f444a832911823cfc34c809d00ca01a400f80670a5a04b413bc2fd0daa3fec7948fbf04ee1b743e4832b062a08ac7fa489983b60e3a194c90704fa225446086990daa0ca44d5853713b2191c36e87b5122e2482194c90704fa225419488c1133a03fc032806700de3ca40968f3713a9141e07184cc865303fc483827d112a01ac03489470a7a141c12483291162250c452432985fa1a6412486430a4a1b5419486dd065a0d3c3d18f4120a9141e483827d01fe22544a3853d0a4a1bb417e86ab0d321b54283806b00d2226445488b1117a129c31c85932251141e17e86d500ca019c283899920923c9a283c6ab0d320274035806500d2007c03386390b26169411680031316192403791291e52141c4ea498b9326261489484a71315251e07f88b5131e01bc4d58065004200544ec83d507863d8a4a1c423214124fe03580690c7227642c983c31013202449dc813099122e629a87a4912b223c4f0427d920e0194033893f04fa22541a58fde912b241c49f827d25361a6436a88b10a4e226436e87b51172225448bc20d236d226632388b884fb226448b80ff11321aac34c86d500ca01a4454852f112a1afc43687ad107246dc13e82751ea5245e17e86990daa0194033834b039a05fc0bc85250a82038c48b830f0f6a3c5c36e48998d321b540328067128e22641a59023127614bc4328813039a05fc0bc854101c6250a811c34b00ca019c7efc5471f7b07340bf4f9580de261a7afc5650e113d06934806f05aa0a0a793c06f1e5124fe29989070d321b5449f86ab0d7e21b441c8f178c8e27b249fc5330d32251c41c886d0d7e1aa449f48db8a7a3cda07fcf89063e27e407f896111b6241a78acf13061d2406322890091b73a6404e801f0456236c4a64f138f6a21dc35f48db86fa0e1c46d834900ca01a400f89ed0b0a3c4c15348db80ca019c0bc88c11e2a3c5c19288da9e272384355863d0c9627d47898f1d841224a2789c59711c218048904e9980ca01a4947829e924b1394268491f8b82235642187b0919b0bd418740ff81fe2582447c34b00ca019c81f482d81c606023a5c82d0e950de6272856484273e4c0a88f1281ff0c7c4fc806500d2019c48f83790426223c0908f1501fe4a6c46a88cd025a01bc7924213803e09b400a82131d3201a403389251fd13a66102812102363c5444a4925824224924a4c8e10c0227b21bcc09d04da024c176837891b701940338e991e2d0de61bc831f13f2007c13680151f2a1b8c378891f11b60e3412486ed04da01ac03480671e3a252431b86390e021a3c291927c9293149436a869912921aac4cc86490f49236e1368065002a007c1bf8f27064a236c1098f409e4f09b4793437982420de2793cf271e3a3ef246dc27304de3d7a1c2d157236d0de67c4831f13f2247c1bc838511b6230478a812d01fe3cfe94d89d4924b3cfc46048db84da02740498f1d11b60bb481148db8492236c7ef82051249408e811927da5164156452812d1315408e035806900ce148428f868f0c761c44380838c9fbf252435586bf124a3f1643687ad236d0e161368015003e0e1493e8f959e4e084c7de4385813a09b4049806500d2019c7928f1d1fd209e41768ff886f301940348067070a408c1bc8fdf1e4f0194033827304de3c9a1bcc379070a3e5408d8fc51e29408e1bc83851f2a09b400a801f04263ef479f811b1f8b0c9478b4f9584da005400f8213013a08ac03280691132223c44a82051f7a3f141928f419e8209c482a4f8b8b2e170279bc06b00ce156428f4f1580d23e2c78a815102aa3e5278acf8b00ca01a478a814f1e6d3cfe03280691e7e0544811528b93aa2304032806900ce04b40378fbd1e4e09bc792527d84da49fa824d28b117940fe2a281d502fd264e3238992923f0d2c0328067039a05e40bf80e301f214942a0891724021ecc3da8813123e261494e898a923f) (ReplayFast.packedGroup 6 0x18445f808502ba010c2b49050a55b47ac21984b50742135a7d9c8fd041a275a134d1eb0866009c1d68fb304d14aae00c801b04ca029421952a98dda1b8438187090d160cd428e52a78cf2143a952c13d0a3d4a8e37786ed254304f494cc51d0d260cfa949c05f00c221ea90cc6ed0dc24862945c0970132099401384328f4f27cc3d38926a4fb11fc16680a68f4f1a7c3d34f3b88f61c6a3d3c6d10c7a27ac79d87a6a4d31a7c36a885ca4cb1a3419c521f841a0a124d4c99b0dda18f4031805d00c2276c32588fd13ae0834142879d0f321e848bb917f0ffa11541d883c31352487c26b80e30625487e02f8063094612d428789c8a43313942c351ff90de1aea8eec1d51079475e09e904892e313c4273897d078625c280bc285202e1e9a8d0c3630e0946762fb82070c8e43e28cbc2c30461457601180170431454e0f5822ea18f02f48ee50bb88f20b343188660a1631c3c38350a38786482a7f3cf531ce619146f84f538c8218fc6f54f3d9ea63cf47f350a18a86134a82ac0c105dd2bce1e183c115e536c66db92191b610d7606f835c844b078c15d8224943702dc90f4a17942a286c1e18a16a09312d428e503f834a4382811c3950876109206cc1a301b1404e2ef82309ff700dc1fe85bb078d284e7fd90131426082450d5013840a081c5144ffb93f6282c10689fc9fbf096c1504fd1839a0d2c388838a9f7f19142df4fbd8d4e165446186ba88a314c42284fad85ea44a27a0c1571e813e960b280809f2f14a425384c89e3b00b478e4f95900e123a7c4d1d70ae53dbe28c81449ed31a8c35084f89ea7055c0a78f30832f065c26e81069e8309e4038417382e61bca79fc4c1079d3cde35484e110363eb2795c73900e13ca60ab80ab00e53c9e016815501dd1d9607787510ec93c760ab8fa48aa300b405585509e2f09e403a49f590e61b02398c7310d8127c61a3814493db1aa435f49e18d76469c18749dd91aa171a4ecc6b30d9127567c688cc93a314a494e49c78ce20c3a3f4c86d0f5a23323a3c7310d7500263f487e70bc21d1c0048106847f1ec43c5823e938b165c31f85c090b3017c42c49c38b2a16fa2f6c7ad062517a62f686890bd115460ab8550938321b44dfc7ad061926c610686470b8d1546039855101dd26ae297856e934f465c26749a38d66454a4bcc34712f10076323801c932712948d0498f863e21e24c5d24f0619261e46a830c92f3150409e817c92eb0c3c4b9d177106925861b1894d86860e324a3c5410de5250e3759292927f063c0c8919c925f1a3c34981fc924315040c1491780360084013911509a9244e3f287f487db11f41f6435d8a2e46a20fbc1f7045506660cc82bf06b9243e1d7869481b7036c0844907816e0162481cf7f0d8124061a6817f0756035c8d448ff88f218b41d7843291f31aa43558cce91eb070c41e48f390ba213430f48ed909a208a474c69b0f561ed439688770b5e1aea461c86d107e16fa460c81d02b922f635b8702916b1a9c35d48b18c92113a367c6450d9d22b638b915c91530f04450c5970b7d22463378671252d20f62a2858c8d9f0ef42ff85be8d9b1bbc37091fe8d97192403785fd90ba1fec22b458f802e4992291c647040e0b6c143450389d242d227ec06b00d23f4224cc4fd12c2000c07f84990a050e1634f838489331c5436a806b00d2253447089f105fa088435789ed0d36148c2ca864b0d6618dc24c86cd0c9e1834275858f138e12944dc452393da27c44708f2b0a4620f478e90f88a4727c44fa859b013e027433089ed0d361abc47082210e2a1edc417872d0bae461c1a7831d09b6271a281c60b09fa027400f822b01fe253447089f10442423227ec4fd0be203fc47089f10bf617f44fc898109ee1b3a27ec6b70be203fc24c894913f1126638a86ca84fb1c5427786cc8007258407f80030e2e09f4196c6b309ea1b3213ec27d13f10c96357859b225109de49780e91185000e13e800313f1007610385c6800703fc00e800304ee0c941a586d511ea27044d18f170a5e1a740328067065a0ca425381ad137e15040bf432d8a5e1a740328067065221940d6881302f2038c26543258696027c04d806500d2019c94d854702fe23d42b28f692026428c1928271218e0e0485842778006007407f827725360cb44564277803a22b400e8276865b027c04d8067137e1594450427781fe019401080150d6623d44d1852312ea261c03783bb079e3d8a001c01d01fe027c0498065004200542a4800325361acc3e588f5138222b44d18523079e12644c3897500de0eec2438f6e8007007407f8277065a26fc458806b00ce01a4001850500ca3ca447a8f9511590cb64df88f500d2019c12488ad025a3fea13bc0ff116225347c485030a4a151c27e8f9704ee275448382fd00d601a412490a1049214141964277813a01ac0328069003e019c48189b513a2000c34e850504ed1766320929889fb140c37680ff0e2a0074458894d00d601a403386150c6e18e400186b30d96176447a8f1709f9140e1a58715003a1acc2a486a1129a1bcc31e889111521c0c32984fd85fa1b544df89c51386140c27e86af0b2a1a6c89448a98e2a1a8444ac64d0de5224635086f3116201ac03480670006185432647cb80d6019c2a0851e803b00741a580ff0e2a027c04d80930d6622442b28703039a)) (q (ReplayFast.packedGroup 6 0x4ad29c9c20516554e461038abaa69f18fc9a74a858762038c26b4a65a72229942988a84a72314e42998de6a71f13b4269538da71a14c42998a5c949b4e3c6a8853914994e3e29885331491282629c8a08a71b378429c8a7ea7174e2c6158539144d4e2e298853314454e2629f84b50096011c26b53878d3e42f270ac69f1c2a4d445d65385a2ee4cba9b0cbab153a18fc9b0538389562e92951c20d25454c0e29393028e5f1cbc35d53818c7e483c450537f895637fa9bec845114124ee1e088a9108b24ec422537b894e4de62528e2ea6ef08341048a98a6eb05c415353738a5214d46ec5371a2b222829b7c5290a6a30a29b6c1cd03054dae1e183c11b194d563da9354a6d314a42978e4aa6cf0f0c93d5365878213229b1c69d22554d862cb82090b814d7e3218864a6bb04ac122833ea6b7129c93d535985ea217c7d35357878641ea9aac6710619375e29485350a5e375a9a9c5f126a30834980534f8c862dea954c6810d061792951c205162509a637692a304d211e4954534d848a1da29a5c36324c9133e88484cea693006490345d387ba17e42e95347827e0dac28e868b0e0d4d1625292ce8ba7174c35f482f905e21aa2e9c8731096174a8fdc5950d4e47ea9a1c2f50d5e1cb25f5c6a717d546961a791a4a6832354189527b8d3a49ea99fc20d25fb4bf488b533d841a270617a89c10d7d4cee35f886d107e1eb489184c706254cb61a3813d26594ce63598702a66f261c2e253358c9e187a999c1db0b154cc6106932f85ea0c32950c541068e4a82487c3ad121d4c9631f9324a65b147434286f2a65708340378284a17b42f436e532988f2029a993d3270c8e19145cf5327979e19246f453258c8619045ce53238d161472990c0e925a14c7e29985391b854c760218080910306c44405317908a211c3da8813262e0c4298dc2d5054122d62f988b4a63311b42c352d191224b4298bc67d09994c56320863f1bd94c4e25e81410a394c463468fe8a61f11b4219530d8f661ed440986dd0cea133295cc0e925714c2e3228fbca4a3494426653098d3e1e92962c64125894c1e1d38475086549969328706a60b18fc41c530385ea12ac89453018da2165c31f92ffa2b2170297ec2f5138123ce36885970c7e23ca97dd201061e0bd463f44a18ade128435d52f98d321a6c63552f782c6162a7bfc3511efd4bd6386926ca5e71aa43d252f18046009413580a508714b5605080a325a94bbe01191a8a5db0604975c0e3061d4ba62528852a5cf1a8438986f28ed318fc3b452e5837e029a971c3b10be22282970c66d0d754b7e38788bca5bb1c4438152db894a38b2942c6d50d3e4a12953c813108919a623c82cd25a9199e95386670cd2188c476850ea54f21f480e917f254d4b668958766a5af1adc2f752d584d6009c21c52d3829e0dd2968c6bf24bb21b43d6880d24b94b3e7f584caa59b270436050bb86c642ea965c86d0d81271e41c882910da45dc4e386baa59306c40b052c78f560c32962c59b20394606253876723021322961d07b10d92cf61048b3ca4c71804931520d86ee483435d52c18036086295fc6810de54af617382a8a1771c4485d432585ea0c9243dc87b231a46da95dc5ef0bce181c1f547e98fd2445a95cc7b511993dfe7bf9116a56f2a4c0748e22a56b45dc18752b38d321a7462252b18336029a957d17711994076368901ca54b21b435d528b8d3648620adc1b102b542ee38487070d6e42ea936c6b30e0d3c36547863f15153a967528f0d0ad23c0290cc6d10c7e48627ddcf9b1f7215a47dd525d8996494633e830e910f1b5444352198b2e4072905d2050d812ff636a86d117f9475e634863f18dd46ce0d88f889203151448046cb8a721b2a16fc0ab05bd022e0c8808a9f7b17cc7de4f4181623d0278ec0ab1e39250e373894286f706941bd50a38c7e428a7efc64b1fbd3c9e0668f269e2f00bc78b48a98c7e22a2871c1cf21c536e62f98db8805702bc0155187858a49428b8c0d323650f7e01683de84970adc12549258a8624928b3c5412549459629f91d683eb07d4117502388b6408a809c2c320253dbe0d28f6e9e5300b479451238c7e482a13ec31f04f9414629790f0a09b02f49364105809a041280bc0c124b93fa61a1916486bb06941ae49d98e1a2762483c039120d0d660d283589f6718bc8b84ead8e1a461a744c2c922453a1e29385311311276e29c898c93533ecc02e806111fa275c80b89da92ff18ac14887a7a5164aac0414217924e1a7c31e806300ba01843d3864b120a27ac10682850f463a1c10b8e890db9085e74387a713d6249c4cd805d00c618f4030864b120a083414287a10ffa11541de897f078626dc3cc91ed2526257c8bf861500be085c801904d1352010c2a480850a1a04f44e942179d0e1e9c4f5892700ba018c31e80610c96241410682850f3247b4949895f0f461a7c13082171d5a1b72743c7a713d6249c02e863d00c2192c482820d050a1e8c34f862b1fd23a1c36e4fe98f4e18ac4f5892713360174031863d00c2192c482820d050a1e843fe8455077a25fc1e189b70f3247b4949895f22fe1854377805f1352152428689d30a323fa48b382169353018c02e863d1336018448282850f421ff422984830f3247b4949895f0ee21e8c34f92191352414495189d30da61b72828c05f00ba) (q (ReplayFast.packedGroup 6 0x32861a38c0116de35049a88c1f827a15042f882dc971f32845c790bd183d460629791810da614bc34e882922ee4d341e1935aa69b2e0464b9331182146061e0935aa2b314bc6a98d45288235e2898c20d22b1440e1e08c109c2b354c6bbc4871a89324634d84230da621f490c935d28b92f5621183c31f2e4604408812b109a4d3419f4325868e3a6c350870d068e13dc4ec85f10c0e193437985250a8e15041928e5b17aa30e45d3947d1c052f5634e93250da22f54a438e550da252025eacc55169a4e6c55c43258e1a1a8432686f30a4a27642f883251c3e1b4c992947f18861a7c70a9487105244c44209360864b1b4c992869d064a2f546374325894e1a74369941f0e1a27642f893252906521c2118325107244bc3ea854924da4ce41a783690cc20dd4239856922050c9634e948919220c946bb54898d3a4d445bf5487a64a2e849a88829195a5216582917727a1520e3698c3318d2520634e83c326e1508e1e19422a48f0bd42559246a8ff357c6028b7328fb1a6c9a8547b9aa62dc49a88c02a6031a6c980545da2fe2124a2e5159a2b2428aa3cc541027a09a428f535f8da24d7aa3bc6a90efd51d627b8c172876311a411c821104621bc42686bb0cda1882a39c0a5059a3d7aa38c47f0ac93d7e3888f5ea8df1adc382546d88ee47aaa35d17f0a1546661dd848723323e5aa34c821101e3e5a16ec9a305ba2762a33d3d1172151962a49463869e4bd2a30d1fd28bf01140c0545d8846446c28686790a92187c3279338a85b2e5c65393d115fd509e6ed942d1b461f5441984870ada152497a834f284e2c92898c4230d3e1b4443e884910ca209436e87b50b364b1430f864f26723ab42a4834f0a1244c433e826f06192f5636e87b517aa2cec9e88cf2a7ab0eec93d44bf8046009c25f4e9ba2f204f49ea42dd824a3a6a16bc2dd05ae1d22a2dcc4117c21b448fa52998a6214bc612517986c645e23d3c839106604f42a083471f1215b40d6854902fe4a643d3851ea8b311dc2194c8ba64a514464547478d521d1c8b4543b877645a26b0cd7f2876324a645d2ab1ac250ec64552ab8d3e04f42a08347256a320407187dd23fa05f400c81ad274a0dd4349834f0a424aac19e54579c3e50ec66054558a6a3792a29c6d1107151462988dcaa89f50649798c46a89b47d45f7544b8c9e1c0aa24d1f517d9511e17f875301d9511617a918aa87307b49f945a18a921c1a0c9c69f0da620a48bb932f00660bd443288251f5a168c369912f10a6446c0c985a11baf0334a1c4dc39bae370aa03c509280e143aa21d11717c151062538423287f0eec243943f0991506e211941b223550fe227943d8ff62042a1dc6d1279d3c9e34f86dd0f6a462c186820104e6199c06687531e4d50e6097875b0e4945b68b686bea86f129c24a51fd82fa47f40c05435894e446aa19c019004e0f3aa16c80d10721b4c33a86d1285a1322a18c6d30da2392a6e1cdc3285f14c42938dc09b87370c2958e008ce332043da830d0cee19c43d2542d9bb60eec6d1542b8da61b44703542985ea1aac18b4e4f8a5e14a4727542785b60dcaa12ce4f094e384aa11c4a524f546062949180a7ff500c19c48318a4e20c22b8d40b2832151c07c8839106615c40d6818327fe49e2a10c54701f2464c93c8180a7ab1acc1b193eb1d5a11fc2b2809b27a920c68ba854b1061507e8f5941d88ee11e499c541b8a12501e0959406a8331b4c3688c58a82f1aac3548be2a82b1aac35e541398b2152c626540fa81e2b02a08c19d02f9503e2fd8c6ca81b1a64905540b8a62149c614540986760cf40349402a80f1524988540580ce01a419e540386060c14014540180ce01940c053ff839602dc0c153fd8a62462a9fdc6bf191b1aac3548c8ca2f30cf419d80690d1a45e28c5c69f23154c4698893eaa7f30d8c1c553f78da61b4472e4c8190ee32029fac5310a4e32a29f9c2c104c94f560d293d4a2f31c441b19179067a4fc61668704a7df1aa43558cc6a7db1b8438251bd81de46f40db53eb8e220d8c38353e981f2060a9dec54727794f9e0959190a7cb152c4189110a64f1b449e15325a64a4c9a9f1c4871b494f8699386411bb94f7e2a380f909da13629eec1d107194db607c936ca5d7128c33e92eaa7b7081418653d98bd6179c9ebc47d07d54f5605081ab22f14bae97584d6a7a707fc8ec53bd89de4ef2416c69f105221748bb878f06220a14036882ca7a3081499753cf8d564c229adc6d326b54f362778df2a79714cc2988a60a79313849e3c81910414ce63869338a69739cc2ff8dbaa1770d0c85d871126954f161d08436a7871aa498452b5a56a19ac33b8f14937f4484436867b137d4f063388986a77f191443250bd841a42f29dec0f909b14eee07193b989de42d29dbc69f0ede1dcc8bb86dd0cee0c3a0adc53302b54eae32393aaa76b12ac284539d841a4e729d9c5310a4e37629d8c20d04122a8a9d7d3af0a56149c6f353af9c9e14c46ef53ad81f2135a9d5c20d270d4ea6106820915554e9e615852b18a54e9619f833b0596099295ac69925694e8e34c87a4a743121c2b6501d867a091480e46bd8d321af2906c1b124194e7e3488338a73b20a4542d17710820c4454285c4a737081c98053998a7e12d426890b5074201241e8539781c623329cac06f0f094ad698488290ce2) (ReplayFast.packedGroup 6 0x3604338820d0ffa4bcc5dd4d81926a2df46078d610a5e1a6c1059419224e482a6b0c52f255614bc63786d1184f1a6ca264c0f841639ec1058935181e14bc34d86d10b2e20a48bb88411ac208345de8c2716cd3586105893521464cbc65a4c0f8a5e314463884a50da249ec1e18c3496fb303c323934f16f9303e49a8c0f181a14bc6b04c0f926a14bc34d820b1ad6360460784a50da218fc2cb882918623252645c6470c7e2eba49ac20b1c464c9464589350d36515ca2d4c8b8416388c6cb8c8b2531365e992820b1c461a6c645945a978304ac09e8bc11c15362635d911f1f15114e67a8b6719a2114c66d4d799fd613326b7d46b0f5535069ee80a6997f0f0c1e08d8e9937326c5e64325864a142a4e5c9cb13b12e16441844e83271b4429582f5231612ac35881928417082c732820b170a39aa658c20d2721327e106898b85ea262a5c2c20b170a2f342cb86d119371a6c6718e4d18c638d410682f509561ac4927932e99232c0c2958b20990f1c3493683bf0ac9315661888289883149c85e482d841a0bd44164c098a8e3022618c2f50d62214a613c2f50d624ba260fc12b02f9302613e868b171d30061d885c49783149c2714b8f81f213bc2694b838b2e1882479c20911e526b693a93a492fb14bc70c49758da24dc23d1c20d13620a143d18846926b14bca1748f3a65e23547c547fd8da61b445e147d1841a1e9e4c38f8a8ae31b4c3688e5a8aab1b4c3688e5289c744ac8ba448584421752229d175104a4d7a1dfc70d1d5a11fc9364325a78e138a18ec4770ac9082e1a38e9b04150b76a34943684170c94992820b05ba0c746338de9179e33a46d98e170a62121c17a8547077e1b4c729813d096a459429085490ac24ab42b680e312e90efe34f882922ee4cbc1d9c20516650c7616e820b064a0c74292853127661f446e2431d868e1a84368831d264a1c34242869f0ae2121c1d98555264a1e9c70143b38d3e1b4424388650ffa21f4211945d089e114c02f83b1077e0ecc9de86d1175626b465e82f51e4d15c634f932512f91216368831d187a151c24287d118a91216616848708464f94625431da64a306c6c48b8b193e1a7c2988d4085bb082c19286b9063a14c42938935063a1494298820b064a4c942cb88f3090a04f42b8813d264a0d1c6528b9505ea083416e89cb861a17c448f44858a4e14c46e193f517320bd41068485061923ce29285270a620c9461492990fa304f42b8c4b50a4213bc9cc44858f62210c242431d84160c9499286a10e1a1ae41a3831d0fa215c44e588f30ce619dc49a83bd17062e1638686a1068e307a5c1cbc316df083499b49359b92376c2a3813d096a14849e6939891e71a6c43288290ffa45dc42088f3090e0ef42278421126a2f0c4588bae93971c343508c268ae31a6c27d86d30ae221f4414917f22ee21044798487077a17f40368935175e151c07c8bb9030204ac8ba4935841a26c499785f112f632fa479cb9f266232c22b8cc311882121c9de94130ae11f4634d83471b2e2e3c2a386d30de6368ca3c813d096a12c62b0852101f24ab218ec69b04160c9499286d1063a1f442588487077a23cc4148841224608343d38485174d23ce24386d10d3620a442087a7090a30e2458c547027a3e0a431d033089d1f46192820b063a1b4434d9325068e20a48bb88410fa2218c09e8541090a0b749a98b8290c7326c9988b868fa31b4434d882910821214609431d8da21a6c992831d0962121c1de842310c512c6368869b105245dc4208485184a3294254d3311729121627793bd25c6276218ec4a90da21a6c9928347029a0c8c43e882922fe1edc4249177215a4d342118c9128ba4864479911105e604ac122864f05720cf499c834f0a9244bc33784b122e20c7441c88330ada0ca40598485035e46fa18ec04f063a24d2254d325068e12a445887d092f713bc4ec48b18da21a6c992886510521ff48bb88b1090e0ef4211844e91632dc49988c888fa31c343508c050aab151c44a44a98b2e1b4434d83471a7a300469d8b6f190e151c10682f5105232443498a8484170c9499286a10e1a0d1c2978b85041637a46d983bb26b6307c729420b970a3024297869d264a1a843868347029a0c8c368897b1ade35e460f869d0a5e20a48bb886510261ff441c8833139a33545e089cb1bb20bd4997848707760c3c10582011f1215b493d88b122d2039c0d784650aaa12a43e880129af34c9462a8c2d090e1e9a6b7d32518362e2c64f8d41905245dc9978ca1840a2be24bdc6d10a5e1a74253897b288230b44beccad173a5214414497b8da2306c6c4897d12f6327c21182f5225e21f48c585491092064c99c866d26693026297869d264a35e470a91590da21e9c6b64b85a64a1a843868347230230245c28c1f0a5e1a74a138bc2984f0d1c60f8c58970b4604297869d0da22e146138487194220a43d38841214608345e24ca18a5e309c24386d10d3a219441487a710262104a3a88a90be22762613c3c10da21a74414927b22ee1294a168c26970b1b4434e882922ee21049a690a3078649ec2528c15041a2e12604c6a1264a46043868347181235bc60fc54111293026297869d0da232841e08c1f181244c41a38b77027a150416e8d4116e930261a38c09027a150416e8c071a8317c4252937c983f0d1ca3d8c1f1a9d))))) (q (q (q (ReplayFast.packedGroup 6 0x262e71093671be524d648d882d068e31145ea8c3492374c94134882d27ee382c71794231bbd214e3d9881322d120b61a380cf0a8a193497344b1894e4e0a1d9c4a726fd0b761b493f1067109a6067870f0a8a15648b382692659064e2a384d2819f064c0678e64841723b488d40cf8416064c0678e75179e33a463383b325f9033e99280cf05ba1b440c993b31c7a0c9634c92f2819f033c2a384b509610b7649a819384160c940c98c611b4639b20c9c2dd184e20b431f8325064626a44298b5d177e064c5da4853a67e338a16ec2dd064a309c41682f317ce1aac62985970da21a6c35f886d10be12ac624482d841639bc192c0cf10a60b7448d8325105a262c2938cd7267e2f0a4c5c2dd10a6033c48d8325105a0bcc992869b19021ed4186820d0ffa327a416c54705e61a4c09e8fb50a4211dc41680e31e2a1aa43558ccc864b246c429820b17ae0b744fa80cf0a8e1a4c61393f71cba149c192491b90a60b745a88647041631c45f680cf0d261a6c5dc941918b2149c8fa4853819e151c6138b670b2e18fc36882dd05e61a4c48d88530a4e319434d939c9237033c6138b67068e262ca05891a931726b45a6491b984e2d9c4c5891a96fb187c476850c96cf082c5be85970c7e1b4416e869b188e2d9c5de86b119164c0c5e34c8b8416033c2a382f30d26459409e85210ac220b45d180e327f9311e1058b7d019e151c2cb863f0da20b7417986930d3608345428829275e309e16e8693019e2ee62a384b1a2ca04f4258482d8a8e4ab216ec2dd105a39aa47dd3c10b81064e47d814d03262e6a416c5970da2033c62382dd19350406355810085bb322c613882d17720b7264fd3cf16c52ee629386d311d22ee499293c291d31a6c32388e89917309c41682dd0c7e149c632863f18a1319636993c3279e2d6a628c69b11d1313660f9174984f20b416e869b184e2d4432385270da65122613c82d13160b725d4c12b28ed26b62a3852716962d042a5911728ee21d40958837232215ba4c5c63f0a4e1b4c613477f8efe1702416c82d019e0b7462393e110a7214c36c8bc5186e151c10680f9135a165c4c584a30cfa135c1d88987930e448a4d6cc37267a335a4c5c69b13163362429cc3712361ff4984482d819e311c62d43258d360834192882888a71524a254325908245dc189830d01c619ec60084d685bb26b41058b7d05ba04ac41642dd8a4e1b4c27d89f50d360c94229820d177a12ac16e432593ea19e42cb83251c8d114e29386d309f627d434d8829270a114a416c20b135a2df429386d3019e151c4fa869b068e0cfc122882d0b2e214c1068b67248e2ef2416c9f517ae20b467a485396fa149c369820b13ea1a6c414917710a64cbc5b348538d3620a48bb8852935b26b409e8ba8935b033c10589ad1cbd311e09e89ad868e0cec35184b522ca1bfc4d64c418c7e3622575c60115d530de35486ab19892f068bf850c9753082c72f4b7d841631ca4fac6470c7e2f5a067c0cf1cca27d40678e190a5e2df45e786d10d322ea45db4b7d93ea033c70c852f16f92ea699292f296fb39cc34c86d10c8647d45f493c3199127d60678935841639da496d215091524ae297869b0ce220e49ad85bb2595246e323869b289e23a6106867090a731cc9988cf68fef30d49988cb48eff210c4fa44e38cba120224ac6011595040634d82f50e5a2024474886b061a16ec35d40cf82020d1c49a9179027a033ca18869b092a4fbc2718e331892331c712863f0b2e0bd429491f889c724d4067834722f204f4080849528621a6c25284e30efe3384669863f0a524bca3bfd4310d36188c2cb8bcb26d2191c9e744e3820224d41a39179027a033c24a93ef18c22d3c31f8abb196218046c44495a8621a6c1058e6d1c6e3194a128e4f19ca4c942cb8c5482030d1c49a9179027a033ca18869b0416383c7098ba91bf2380465d859727de12ac64f8c3a819f24d41a39179027a2df42978101019e12542718bb9199a38ac32386d3279d138e34d86d10c7e165c27184a7199e188e355935889c74f3c66244958a5e0d1c8bc813d02561aa43bf84950c8e18fc5e144958d364c9c5e18cd7041a0bd418687b51901033e1a39179027a04ac1b187110d365064a0b80cf1696313462386470b2e129c7d3881f109e217c24a82f30a920ce438482450c9e1882067d4190efe31645f2863f0b2e129429783630d360d1c48d891d222e21b4406884f10be414426482f305fe033c1e183b9078a0ce400982450fee1884311846788ce1092080cb7d0a5e24d41a39179027a04ac34d820b029a4fdc080932509c62ef485e8cd089c714bc2528325a7ee1a6c16e859709c6397216ec82910ca30c4412917519b504069fb852f0d36314462e892d125631c45f884a50a9645d42cb86b105ba0c9441083b9078a04044078853288e41425bec935068e45e409e812b0d36322c5be8bc12856322c61b869b174a32dc6208df6986f1a6c354942f0f492f0661c8c3722ea2084437944296fb0d1c8bc813d2856082c5e08dfe926b24d47088b7d1ac2368c368863f1b2e36026d1cbcb267e33826cbc6d927de1a6c2cb933b041a2ed45ae84a526b1360634d882925e645dc5da9331198d358649a8e1116fa318431f86d10d362f9c8fa8c0f8a6a30aa5bec20b1cdd24d69928b7d126a14bc34d8c0f1ac2) (ReplayFast.packedGroup 6 0x2b0c1068aaa98d708141038c6aa87750eca1f8b3496832d045f4820516bd2d061048207168150fe2f98b38a87717ec3008e70a86f39dc2fb8e78a85f180c73b542d852a0852a13c591019250962c584710935508e01083d0a833034c0985413869605faa05d27704c5469e35486050d76469c9ed53fd89f605129fcd27722d54fd635c8612a7e311b424d53e589d2162a1f2c39908c60f929f0c6ab0d5232629eec0950146126a9e0c54327814f36012801707a14f1e17e832aa78706940a153c189d216429d9c06100be3c921d1c027004a0e8a9d7d1370b214eb61a6864b19890b26389859083e707cc164822aa4230304908447588ea0e9c1f9431b809a013c18d45d78be6175a9d3c53d0ab2147298cc2d1046126fe2ab93190a3523ee4df866d11f526fe4df86baa74b03a429b92d0a16f152c85b46238d3e188a9cec45b09194e6e025821aa72314cc19450a181c642821d7c68f0a3a14841d79458a71f11dc2185385a22a13429c1c42f0a354dfe17e85330f0a0d443b591ed06554de60258e74a307460c28553718a92518c1ba536f8ba2173486c536984be094c06741758336050a0b9c17502e53fee21d8ffaa4af030c0d59256a6cf02fc2c8426788c60e641f141fb84ce098c0fd863287cf3ca41f38104a6c315e48a250498a7e41229afc4f710f1261e900861b9fd641422d0c34f0b4109d6104898684230ad430d82750b6608429aec5a50f0d4d6e09e93598d260cea9a9c52f25a11e56346868b027a3ed41a38794a6a302d41bb534f827a0d1c19d4f798a8e3de29a6c63108654cfe3e09334a2eb04b48ba533d81d2233299dc54701f24e3a99bd0bb0a354cd617b832aa66713b485a532785fa0c5a98fc54722e54c5636a82f70e594c0e3d686d505ee1cb441c852525d54a0694086baa5f30bf41a883169db321b44069168910b0d144424d618f0e096c9cf47878c963b62112c5e31ac1078e0f1878704493d060168f40a3231c448c84bb98c7e2ee25dec54117792e3e2a38b8e970718fc5c151dd8e2e4772977c537263d19a63188668914318fc4504fdf868a3f7a78bc0ad1e2d438e38990e287bf02ac1ef526d8e1a49b209dc5410275435629f90d4a5d31a7c97c4fad8d3e3eb28e9c2af23a51c9e0268726927f061c49f4091809a0242004c04d001139a60c48e68a5cf0b9c17280a6a5cb14ac41451bf8e1e14f48df45a78b4e0faa936c6b30e060b4c93652e389ca162a96dc6b70cbe1c12965c3830e114af60749200a56714d4a1d432d8e1e0cb2955c55f0b1949d638282cd05ba0cf406e8144a49f07748fc524789d2428290cc38924170b1c91c51f986ce0d9405346cd8e1e0d9438282c70d9947d62749332a37f15642c6519186864fe28c7c1b10a6615ba8c0d3151cf545c603d92bca2b3019c0358520a26302dc0415123a8164e9a88fc52926b5446e1a581d50755368ea018da2a17b14c419250a3896a12e48d450338a8e03e4a004da38a8e44546d180289f4f00a409c94089f1703e40e784e90b1605e41ae84d29f1314c45594f83a6de30e42958c2484df09bc1b94d0f9f06349c2958d0e9f07149c2988d0c9e4f019c034833e90c31b940c1444f890e14bca1f844f0cea218278ad2ef04c539d60358e749d3706ac19d4c538a5e15ca09dc13b18a500c616082c70c6900ae018802a9c5f068c8d449c19c5e27047234e75874200a2734c0cb020d3976165826a9c9f0eb42184e2589d2136270ac5472759384e1a787af8f5e0c32705c69f25653806167822c9bf3150425e813b1bf237fea2c85209bf3150464d851d086604ec8ad4df787664de47054df3826e14726d1ccd701ea0d1c09c80e1021e05f26cbc2050479362610291b69b0301148494d6185a208b267ac53119c3121c2b94cd78a8e445401480f509a5334e0c18181037e46a2666c11d02f1221e34f8886998f073c17443a3860e0e8a662c54525cd32de2a384d3024a060a658c1cb25c9327e0bf81190301326e2a0851a99170e84638c4790861319e36390ce98cb2cc41108e6898c301ec0bf4c598386029c03d890098a712f428e40f181e205f245cc69911713126619848718410d862a2817a86bf0d7c1b04c47826a0cf261ac34d00f60b9c1524c27897610ca5f6c2c70e092f9e2ff8ca2912b1804554482d894e14a44fa4269819e15141a382690d4620b438b889497af27741864bd58b2e1b3a5dec13d0a4120b61348bbd105a033c2a2832117aa2f5c8a380f902512f5e1a3918e97ab073c0674bbf8b0e16442ae81c2977b09a427480ce9773165c30f45f58bea39e25dac5ff0c022bea4e0c4231ba91fde25392da8f4b14a466c426984d24c943fb869b11f215c44e08bbd176a1e945dc8e5a977b2d4c5e28bb98a524c225dac5710d361e94106933b26111e962b88c5b0a521e924e0c8f91762310c10689c119812ece35486bc96cf38242958dca926b0f0c49a47f78fee1a1c0678545068e1934379870f019d123e90a848e96a32f641068c7293eb51ac43e49ad8d6a1c4c27889a98c0e1b223fbc2690fee20b44c5c98b0a5214ac6e6498b9c1614d46ef49358782364200ec3bd0c06007248dc1cf0b211fde1a3891b105a1fdc5d98bd717aa2e8a3fbc91b105a0ecc36993250d360d1c4c58597126a1b7441487b513522f543fb49a987661b4c6ff8c311985)) (q (ReplayFast.packedGroup 6 0x3eae34e8faa95eb2bd4383519ba3360c5aa87c36315ea4faaa86c20920d551fe388834328fd525636a82fd10bd123622e848ca0d71a7c42e86dd10861ed47cf4fc78c8e083441f87ad1f3f52542e043e79f3e409c7a58fc720d641bc21e83e6aa17104c1e653a18a624e8220bc417092d54260c481b68cff1654356867e97af0bdc5eb55078bbe4c62a82c6b70aba197438155038be61a9c8ec4af58e220e2c1c4920b0e0905260a18149034a146a579caf315ea2c12a80c08d07d553fe167909ca9fb306c57ccc110786304a57acaf515e60eec57c504b84f209c48254af395e62bd2a7dc6b70e0d48ee91d8706a7c711b421851e9887610fc4334db188ca47a26d0c17f008205f26c2c8290ce616fa670c0d702890206020808099174f8c6ee4b87991618e22fccd85170e368460b86490a6231422facdb10bea17fc2fc8e708beb17d473b48638a62121c4318ce0a9f3156c69654f7841253ac18954f5866a0d72a79c64b04b60d141534275878609d2a78c3c31f7d44863399120a9df19bc33585371f5553b61a6817ca9d723542e154e98a8616424f8c9f106714ca603582d1265148de0358477246d539e6ee86451ca953960d2831c9f831c5c1a58fc0970b14ac3208423170a4a7a3cfc27f0f3e0c32a71d15727a1538625283c30a6a1322a6fc5ff0b8d5376325825b0c71042e1a386a3021520b6369869d1059490616992409b730d2c1c648618dc621821f0c0b307c136c66d88db91b7d48be05d828b245d4e760f991af054d4d261fe939ca3df03049a44011855e11741fd85cf0922200c3f391ef0021484e22e83f72425536e32582a8a3ef03248fb54d98c62510aa6bc09907d518be37e862f0d29535638186890c6544f60c6913ca3ef0b1c8fb400980120f8aa69c40d208953461fb807ea99f49dc13554818a2a47c4a4041a7834e04221cac45b072a109a7fdc3951ff5533606080a68fe3062c15887f0a997043481154c987d6026402c4491816a12429a4d34900b152c620394b0a98f3f5c99a54bf869a01ec0c1482f89a63de487045e38da2178a2ebc8b5105e16542eb4df3868a52fa696c5411be5178e36986d51a59089623e82250bc6009c1f9472781961c9a9cec43b2739531623e83f2a987485424651b98d420c84771400fa372002400783e2a98313d436454bfa2c6068c19c54bd838e0ba2831c1c70b15144e0d28513028d411e7e39047062a418a06ec0dd02852ac6558937715d94cae3248284a47b191499551c58c8a2e02097c0d30e761cdc39e91cf0ec21dec8e2923d025d52c601f8058a1f70ff487d4dc78a6e14e46e34949929252c245cc6a91171261619485310a5e2612a5dc53526115216035806900ce0cf41a086f10d2614828bec0e929093cf688b917d22253c6e79e8f1aa97301940338547282552de0328069111152d634786389fbb17c47c9c4f713b13e1e32584fc9e6b01bc22b48818a662202001c3490686000a109c2131f0d055679a8fdd02aa3e4a8d9c533236552ce04e809b296552c6a5889f8a967000c1b654b18be2276409389a2a95f01a403394aca43b01a4033921ca95b0d0c19e54798d6e1694a3c54ab85de0a7a11fc23f06210c1e0138025060d52a632086d10d3e12ac2118c3110a2187aa53c6d10c8214e441c48f38c7e23ca926c2a7249a0aa2a52c5ff0d524e02a51c6db28d31804a3454a18a6614bc5334d41869a3502a4fc25b068a3f7c15380bb01010bee17d80e5061d52761e188a0a9371a1c37586e700d2019479382a50005526623c851aa207440c61654978d0e1bac00f8069002a019479389430005492e92585e6a76311dc23f8632a7271aac7c6932ea3c72aec62f8207169d0f4e02591e307a52f269d893931791525633d830ca9271a843095491807a08640f682150dd61b9c483902b0549523e1038b489a834b9c6a053f1817a4fc2902d205116951f6323947ca91b07542c551bba37616faa45c5952521522606282a892eb18fc4ba488b807e222a4ddce190be6387213bc0e30dd21bac35086a3280209dc4dd45fd8c8a17f23aec6011c790d6e3ae83150f9e0d6a5bec641084614ac5be52038c96169431a44858d5e1212864d08d1fb60c548644d97a406365a90cc19f03364c421dfc363077e4bd475683430e2248648c854878b4a194c31a531b86a2444c1b982452635521629b918aa9071a8c1a6810aa9030eb428a8438a8ff0d8c1c4547d841a23ea633cc6721e941ee83d92a4a8f7095c8b154798ca617927d8c0191f6151d636a86bca8d70b3c0fb5469841223ea905c47f2415518e3299338a8bb11fc23b83b49d37069474d545b8d6e194c2f3532784424c9a0ddc5690375515e37686ef02fd513e013801f00320d1c9ff544d8d4614fc3795031a67240c4756516f8d52152c8b751bd819606248de42df830e0b7a9c2c6ed0de20a92898c5472709244e1ca842712260f1a5b5c03922612d0e5b58b4304122a5a94fc4ab253d3dbe325825b067a0ce434880dd1ede18e2a25c54709ad512637586e902f9511e330847f0e0d510e166826aa1671abc11092f88e6b444c1a88734846f08dc83090b3046a423211bd443047608dc83c5443a0a608e482154418e2247e4383543f877a3efa7cdc587018e162a7c8c69d0a6e20e278dcf1b1f2205447cd5437a87650dc59f4ac3966e) (q (ReplayFast.packedGroup 6 0x4a2462e42139792478a0aac155042544369a58e7aa203019c9584f5da9fa30f41dd8c2c82ab05540ab814f1e4102d687d8ee2815b02b47b380b51eb902b605680af215d43dea64801921ed43ee87d8605976a36d43028b34a1f736fca178b3ea1ef08ac05283ea87f34b741b6439f873e101ca6b400f87f243ea006d0f722020fdc8864009801e00340044f2f80ba018c7974e4f8a2a11dc72749f193e246a2aaec3450671556e7398e3d1caa4a7c6f555599ce6395470c94351bd5485616d8bd880eb116c21e848b242a01d2aabc06100ba018c7ac555589ca554e2a184d8aaa3445426b45fd8a6a0f0c2fe51db80a211ac8ed5549aa92159289ec0b32279553625e954caa9f073c2a294ecaa9b12ec014554b99ee360c1a88d38aa931c3c38247a986e21ea2aa3c1eb2a8b00f410c55438b22067c2c355418e1e42c42c580c70b0d54fea6e84790f0d54ce0218218941314c4504551ba57a3862443c645110d0ad66a48a59036236b2126c1e9056a09329a6c64b0b5a096431a5349868a096c44449f193e20d02539ca7314c614cc6f2527d88f24d3282cc0b52691413e034927c81bb068c19980dc9e8f413c7a3827120b154662d585ad01e53f167e286baa94b0d8c823c34306710f9e82383e69f9b01340278fcca84700fc1ea53d7a1da4dbc84653c98b5610bc31d46298d1e18a4290520b8e0a482c38353a182f2060c2a08e2ea61b4c34187491b8dda1b8448d4f5780c201747ab503f8e220d8c6dc451386ba40fc28984d2a5c3191c3228ba0a55f0d34549519ba3360dd28eacfeb13a146ce36986d517f1077e1a881df216525d634d8974a31b23348c68a268f7f0d443df8a26a3071aac4f04e3f9f1a48026efc2b11e2e47548ef49c78d32271a6b7c549231d35ae32983b4993f17fc322953299170054a114c5d8d4e17ec35d47318bfe1cc49b244858b36121261bc32102512f9e032829e8f7b1bc4372846f0f792f1e68b86451a692e160968d6f240129f68c193c68baf1a9c2eb4a738a6214e45414a2786a24f1a4e0c8fb25fa2f9a431c52f144d1e9e10487a6906b06c49c8481ba55e1dba40ccd7b0c7e35fa3f6c26b053d1b2e4df95188bf323fc28d44e1951631a470c93211ced0ffe34686870d26533a1f7c65323e1012e181804b0d2603cca01803f09a9012e27683eb27ae11ec02580190d1a4b742fc870a813f12ac9e4929e8097012c27683eb013e03cc822847b1f460fbc9eb84ef09d21a3434983d925ba1c2c45e85f90dc21b8c37283b509ae0ec402283ff1b5a39bc7328e35294a39aa1ffc6cb10c60ffc35484ab0a96138440d881910ea20d435d93a10bfe37aa1ffcdd3090e38f42ff83ff0fda1fbc41f887325c1218e7f386d314fa38fc4e08dd51ad61a6c4318487236606b40c18a7294fb37d473d854b090e2e12365cdbf0a4e3f9c3698699105221bc19291171931012e27683eb013e03cc23d83ef27ae4114346870b117a1b841da84ed208a0fac23d8fa3014602941f793d70d1a1a4c1ec92dd117a1b8437186e509ae0ec402545f98146029404f940306d903ce07980fb0051012e27784ed09d20f44025804506da0cc41998c5d054e327c7268c8b0bf229f45e38ddf27ee1b2a2fccc8b186e17e435f88730fde0ffca88c5ff1ca954162d29510a6af19149ab40c7818e546a008c23900214d9629793649edf0d147b7529f8a564a7a4dfc53d137d37e60118df8a2e30d2c8b85473814251ca7b6c5371ed91e162998784872b10ec1ca51078a86441a24fc0c9093d47d638b91f4a91b1c5ca4654d188ba5342a2dc5a528b5430e23690c2a7671c3ca824fa38a7e3e8a0d0c05d2765052e0d0814a8b1302f42c4553d8a86389293ac36924e9113e34e844ea5e71a7497948098d3a2022333c6d30ccd474e11d91d29f4f0d1c7d347a78c7e1e9a338c69f0ce124ae369892a99031a64640530d8d3a4c329bec63f26f9174e35485d2a5771ad495d4df9802e37e27c5c5451f1532de07c8cb68fa3190c3e84c318d3e30c23d1c6470f45487e323921ea8e70d94a3951998a5e46628bcc34322f14d1e2b19346a65b1504996553b873e0ea426b5539842a08640f69384aa6f02e42c44c5d8d321a7c62e4fa581723e92a72c51929c920ae022877587420f422a9c55310561dd2a9ac54309ce1c4c2c342cf859e08c283dc531078641ea8f4c69923d154ce34c88290d7a210433686cea5c34b8436751e9894e1426432911f104a47a42845531907e1a6429886cf0c8a19cc41c52c3a5861b0228bc6930d164fac28b8fe8aa5f07441c74af58e222bd2a96c6af264d467e8cf89ec848317ec1108240aa571af435d8673118554a625a933aa20f139c26940db81b603542694fc18e2e15141a591071f81549e1e484d0aa4b13a47bc55238a5a04b44fa552186d20cf28bdc54522f54a76253929d0a16307e0718c1ea6af14d49ab53d58a6a4f52a46c5452919547e0e7883caa3b1654242551b88e649028fac54323e949ae9c4926aaa333e6c24d8586893f11cc24f55178dc61b8431c86370d1e1bd428d5515a23a029c2b19440a23b158432c92dc850f01bc29c911d050d544e102820718d1544632983b50c76192c74451fd868e150409e91fc9b2b1a6c34e8d948b5316942d4826aa3e701848f95341a68243e2105c4230416187a13ec6b304f9) (ReplayFast.packedGroup 6 0x54e17e8a2706a23ce449f837501a6054c09887610a7519963328d988cdf49ec33793a28ccb36d46ca80091b1e199429a8829101e53846cf4bbd8d6e4ecca2048458a6a0f0c83d866d0cde21147df4b93a6ae4a925c6c2090b2a0bd49a192c6971713d40e782c896df16f42db92cc95ef09aca2182cb0e09296e57a8367264e4b9ca974a57a8f2516c89c950494ab0d241c749358b4a194c31d48c38d4e1af2365c0bd093519963228db4866f0d14a17432f84b64e7ca6e42b7868e4d6c5de4273806248a2004c0091de9086e1a38946801300246cc821b00123664ac1957718420d1c2a0813d285e367c5c88db51b1e328c9988feb29c1086e36c86770cea296461080e9252d06566cd89351b6d04feaa69383005103ee8b3932d0c564a82025c34720710026ac184b50a7e002426b83b125361a8c57b95770db203ec09f804b04e6065415b832f07a20e846da91fd1f46148410d8a570a9204ac6a38d8b231e437c9ca432f9716086c5c642b78d6e1694329869506060c14a018e7527920cdc2904195aaee560c351853f096a002426b80fb009609cc85a84ef032a2e4a139c64b04b63e143ba9516832b560c00490b509de308cac18009216a13bc6db84b50a7e135c1d886770dae19cc5b7404b81f6560c00490b509de12d429f84d72aee4e2402294f3009636446118db717260834742806f14b60d1c09e94208097560c25a853f0012135c022957701f64e24a7986d90dae012c5c58c1b194219c2025d58301f612d429f800909ae0ec40ca821b183a1694025421b8dae19cc45a85f31185012e0ca95772b06006c07d8009096a14fc26b83b125361a8c36b86730d6e1a540258bdd28f2445c2f888c2832b560c25a853f0012135c022957701f64e24a7986d90dae31445c8413f81f60024ac184b5248e42d4277853f09ae55dc36c86d71b5e369c09f9389008a3064a798c51171104fe0049583096a491c64e80092b0612d49238da7216a13bc6d780fb0a7e135c1d8929b0d4655dc36c86d70cca445c7de886d10de36a441f8d850d6e16942f8869528f254eca0140fb8012560c85a84ef0da236f46ce89ed0da236ccac184b50a7e002426b83b10db21b5c332886d10de20fc8868d848013560cabb80091dea1acc38684ef0a7e12d4364929b0d4654649cc86950a420ccc7498eac81ab1acc29f84e708d10026ac18009010b14fc25a85590e1e13a4365400981c6560c29f84b514aa035400480850a410356ac1929b01c62954a8c853f096a55dc37780d50a420cbc31c40d5ab0604749cc4085ab064a6c0718a552a3203ecabb813f027a12d435186d100123e8ca6e856118261a541818333066e0354a8b863b092e3ba43298085043617d430480a7045a3a5c7818eb51d963a2c7768efd01523f340ca845b03ca0adc13991f29827560c0048fa30ac24a6ca8c80fb2aee04fc0a086d90d1a1adc37f86fb01aa0fc419c863304be09841198217227617d405380291e223b147768e971df202a41c882bf032a17448ed4009ab064a6c07d9577085e03cca0182610672002408f939894ab1b6436886d718de4ad46de44698ab2236caa08f0a80134d74abb836b069e560c36c866b0dae3b7c6df8c810d7e1f743da886d06e60dd440681ad182651fc770800909f214f48df931302123a3c23484dd1dae411485c84bb0a3511a664c8c1514aa4cf46c940099dc20634058957706d6560c57b853f262641247d18109228641147478ec71dae519c1568469001151fe9ae834f0db21b5c64087dd06ea560c57b85590569519e7708fa309ba411476b4c13aaee1b6433b867512f2038c18784cb01f2304a9aecaf71a91452e329935c9e1715648a54f07a9e24a9ca704ee986d2196c3824e938ca6183257bce9315ee1564ac14af78da6369474995770ac23bd4774831f15ed3ba61b194af281651fc8c8868d2472097ca524af7aaee0d0c1b194af1d2615842b18ee90e221b6436b8f0b071a4b9c6df8c811e0e1ed464e8b8918324f4457b4f0b8e22075c09280a71e164b6c3084f079d26158c2b085492aee0d8ca5783430e221b6433586d7094232040d687b5071a4b9c6518c2128ce2bea77ac6d11b753ba6abb83631dd21b4438886b70e0a194c6dd4ee9aaee0d8ca5785f5063e0efa749d5772b064cdcabb83630e224bd438494fb246a4c448a3834324ca08ccac084f91e0e3ba47608ef51d26137418a8c98ab071b4c6d25337a7d61a2c29e9336ab0342ec7d1557f8ca622f2abec5592af71c3c2c555798c961bcaabbc6d51a0d1f4e3e98572aaeb4a847da82572a9955ce2d286530c6a1b8445e55718a5a27d2896c6d3225955be19a8146a50319ac33a9280aadb07fc97e556b8c8a4b928f3c7170696479aab4c4890e39559e3258634837b1b4c35e41b98a721af2044c1bd011206e281ec53f2079559622e83e2aac713ec218426f86a209bc889556182fa41340bc52e58da64b928c1c2f52305557e17a86d3231551be387946ea0f7191483d529d8a524a72a87c35106e953f62d294d78ca64b5a630c1d118c15326130833ea8bf0124a2f542f8c96096c7e1833d0d0e1a4437986f70f0d41d625a9074a8170d0c1b194052a1d4d2e2b09048a64f47e457a52b18d4e1aac56852898c6618e4166940a87ff0b2c1ff505ba0a61b1c82d51e38a8e13625e4c351264e)))) (q (q (ReplayFast.packedGroup 6 0x37ac7a994baa347046408f838a9e6f12ac79b51738daa1b445b645f98d1e15642fc8f0aa2df14d42958ba68eb353143ac8702810302ec04041dda5ce07741a4838c8087010c0238182a2cf32c40c14c819b3615746a4486390c628942998c3a874b0e94640513b8a8a1c5c8b9510da21a5144708510d8a5e515286fcc3318de108c62d50cd9f2e132485cc5351bb9428657e85391409418e29a8a029deb2c5c5609321141d001604b80048b1b3bd458b455b8ab6163281cc64118dd33d60d88cf49fd74c741524a5f8a6a297a7d5c0e91f55335e1e48cd69f8314f43794fbf846649bc1504129883204a27c7c5391b893e2e00b80829b7b1b546de4f6586964db27b1c5351c193c460e0834b0a8204dc781cda10106504a77ec1fb0c6d3be627481db29d124861a589209deb14bc29a8b029ddb01140c14ee183a205f276fc6a3096a1a522f4c51b0dd21a522d3c5e90bce11ec2d34ed7854254cc1524ecb802e01f49d04e85896a3a12237c46f2a01218e29b88629d8f06ac0534ec58c8a14e49844c518a4e314275ac1d924810a1e3248286970b14b45c24d9b89e61c3c52c84931b3511a629e84689d2f14dc2948a749a931c3c6a44e938e1e15145df858b0abe124a747c70f0a8a13cc5df8a590925155e2ab851b23ba10a4216930e9d17197c32e80a69d0b1a8c9354dbd8da234ca6ddce191b6e528429b8a7e9b6f1ae42704d61868a35826dac2f527a536be071944a9b5b14a42538d79240136ae21786329b4f1c5c0ea8db891331c5c44c465783aa223c7e0948c8cab195432b80a69b4b1a6c9484c27a79a554260ec56325ea068c8244afb8d464c7a52cc55f20c523061a38c268ccb128c85044d79182143a06ac66501aa09f46d342b5a88e1c1206ac4d70cca369c15a8a590a6614b46d680d51b490ad615a8da713b217c40048db518422bec60e950c9b4f135c3328a591b4e14cc2968dad010a36926d3cdbf1b6a43ec00488f9183a1af26cdd367014d363e88a84d29a9355043814ca18a861c3c25a90b5274e156497b42b59a9219946da8d9b183a139c26b869b0012363c15a8ca11b59366e6da86650012363c2748dbf1b3e36b42998c1d0649363e26b8a589b1701141784c15826a4b9a26bc4d7182a0d2c33285470d461c443798d8f0c9a4db40e68d8b207d363e60a84d7069619942a386a30e221bcc6c793e9039a135a6c7c36305320a4481f8165295936362a390b509a612e46694d0f8e220e049054d079a0e343c21e843b1ec5343e866844b1ec9341e7b390dd0882433a682d4b323f1340e2af86610e11305633284d7182a0d2c2a386a30e221bcc32680f90696151c35187110de607340c18d030d161a24a258fb1008a20ac93c82f1012e36e413186fd0c75340e2a3834b039a05f43888d05096a12e46814d058a8e0d2c0e6818328021a8ca258fb1279a011411488a4982b199407c8c149a0738bc1ae8706982b135c1a586650a8e1a8c38886f3182a1a2ca2581cd29da060c03e829910560f441c680250dfe3e8c7174c1589ae0d2c33285470d46340c25a944b039a060c03e8c149a07135c1a586650a8e1a8c38886f3039a53b40c18299071a0e3c1b38e2f214600946d34ca3a352504a609c55d0abe2e461b28c589303157c97344d78cca135c609870d1302042c31e80091b6a36b46c7869b0a62340c5c88ca3105245dc9988c209a0726046d6866509ae304c3868d8f0a6236d434d8d9f021618f4004864b1b7630842cb8829171e328c2518c30993b4e64458498189ae199460983470a8e035427389811b6a367c6d28b890a92363c6108c9d1b764eb46134c9d895600242cb929f104230c46514c97a802029c0e191a3177d308e05381c3297d304e33284d7068e308c61380091b5a36d46df8d9f1b1e304c85e4c2781f2151c38781cf09d2060c2c88d8123c5308e6df86651b3e1aa460b8dad1b6a00246c78c1d0a62309a60cc547027a22c49a583372559305e07c8b818a8e1c3c0e784e90b161644a5f855d09352706975862289af19942a384d709de2e3c07c93bd13b212dc1d885f113822e446838db51842191c1068bd693830d344e0835d170130561d183d097131accaa0933893831acc38692f51b3248ea26bd0fb1b3619946da84d7138236fa5c0d45f07a1270633284b525d2366c360886b10da00249f08c1d17024e8c5c483b1138216d49818d0e89af03e46df854709ae0ec45c0c6c110da20fc450800927c230749d185c703fe1b0443b87dd10da1f045c0834d182e14c464b8d8d1a06305469d4c179a0a350c64e8dab182b192c98d4c118a4e45ba5c4c009184630545d98c190a4e305a5c0c009281a3044a3e8b810a622e22608cc190a6230426d4c6532249369e07c854709ae0d3465b804507a1367618395009b3719943878d9491eb23d40e180a7017a0eaa04dc09b014214ea6ccc1a3282136562a38f8b2a4a03e427481cf23c616442c5804506ba55826c9c3630e224faca3887049b231a34a524d8b8e2248bc05d94a505da1a347744d47a91a2efc2af92589a7f156499b4bbf8a8a2efa650d39128ca220264cc2290f0d31462a5919e984f4c246104c1d8c8a363a5dfc70f177d306e2ac93a7184e147a49fc93f1a75304e32391c497bb3e3c785493fa9c234fa127c24f0a3d1d868ee91f723cd14ee05193dd11e9) (ReplayFast.packedGroup 6 0x20342608d3d115224fa5eac0e30d5616e435d886d09821eb440688cd180e302a4e2c5b9272e1aac6a286b91aa62f5435d886d107e1eb44e24bd59702483c5ea8d5e9aa715140e784f3186e451c0be81790dca162c2c881a9209a005c0844d458d56038c07c89d5180934f66af8d671a8a4acc6a94bd59a962f5469e53979aea130c35586d1274614c46ab4dff896a37fc824516fa72e31ba5b6ccbd17c2528c5654ae58d561b4435e4aa7a2de2e52137d32f0b7209bc9ee93d116d909be553826f15c92f3e59993d1179d3d8e7b18e16a8ff385c58a946784124cbaa32c53119c550a65168aed18c54f76355932f0e5e08d4a14537785b62eea725ce4b188548ce6198bd501a9392e5c98c3295db14cca0649c5938a2bb45bd93d1181527164e28b45a6ee2ac41038b44980f301c60194e1180929ae99893dc8f2f29ac54445018b72392c72988451bb513fe9c59414898719046ab44b38c7e445c43586d10d560bd42619308872f1fac3cb42b9a662034601b90ad0b2e1b4435582f5119a080c311831b072e03443948725246612cc27f850117721da451382b924454d5e9c588388c87190465942698c86129435485b90d8221b4368869904d222e465642698da2165c9ab826910be2f7c17b8c74a8ab01ec05354518a625052517cca9145e4b9451a5443a17a317a4e0d4150a4a27025adccc928fa2d6a4e0d2fd076216d44e0533389d24cca0e4c53d039129663878a58a62b1a7c98a4ee186963b82682c3631a0950be3e5957498c30d246304bc98d4e2f22890c66b22410eb623b83ac837702cc0dd40dd8d1a03728bdc71722f53be638b8ef8a823068cab74b8b8a8a2e2a025c54100950cbe1a2832e8c531bb43144df9804a37e2797c05f1e5d0ffe19883fea6071a7c98152058d3e48128f4c52723d1500636a9522a51b1b449464b87970e18d26c2c69b1b09078e02781e28cc7198ca7753ff8a5e1af20c8c713298104be0c8812ea4eb028493a444f8776113a105c641041519fe34d867ea2431b5c89047f181621fc21f0c18d07c10eb61d69480905f428c41753e98c96527a9a1c69f268506ee0c681ba870b1b541c253e1a80a4ffa9eec26f1a652db61a88b6ca1b30bd43e850d3a1a643641fb90e69c4f0eec9598f971c4d29ae2dc8a61172629aa9e9c5b90bc64f2e6e1940c81bb1a4c06e93a6809301241ea53c98cba4c9a684c3c1077a3422261c6990b2e4e04261872ca73f0dac74d94faa73314b429c8ddaa72b1a6441486bd108219b435486ab0b7e3322989c71125370d8c15a51c583aa151488d80d7282534de69b85f31a693e262a08979009606b403e856f0a9255d2788c0f90a8e53b277ace731c324714634475d9f122aea36cc0951e2116e62dc86d90da23f9c77a875d217a4c4a85cc6e10dca0a82302c529217116e630284f30d7216e40e7854525364f7c07c83cb266630dc8a380db2ac206a4a5e53338e2e44dc8bd529b8eba4ccc94d535d81c61fa299bce6b0a6237c2999c6d90da23f9c45c9313961218046f5475d8eba2c7294dce190c022c5a566c6ab15993bd69898e648db339cc3008b3a8b73442c2dc935b0db21b6c9ae4a75a53629d22dcc6b9286e16e4302933309ca4d6c77a8fe7279d3bd677a8570a6674ccc9ad82f50db61b648be860120c54cce9ad93330c022cec58b86d10b2e040458e53339c322a2c074933d0f66204c8788e3c820312940804ef58d6e11a26e3d3c717f536ee388836329f516e653986b9224e36ec99b86050b724d6c9e787e90ae2038c9994dbb9b76180477a4a698da239ca52fca691b8e297a512d395144a14d451153958a6e14e46125391a72229ac29a8a60a72314dc29c8dc8a70733742998a38a6e7282c29c8b04a6db32b429c8a38a6bb4db49ae8deaa5974b2c1c6531fa63e2b528bece1922fa2a2a9b6c601141e2c2429c93cea6bb14e4545535b99d6180456a533791f239945458e730a661b447f393a2a65b11c423983f8a19b4f3c67547f78fee4332267c2f5099d4c8635486ab19914c7e2fd8ceea63b41d48b153138c022cba641c2f51905476e8ed8dcb0a7229b22dcc5b90c7e4bf4679530d8796011c26c40f389da134c276952701e54bde35586a719cd4a668db932f18fd3e3e694854b1a453d8e3228dc899971a4c74d4cab81c630da61dc6d50da22b925afd3731b8a14ac701455b8ab62d7a5f5c6ab17d5303e3538cca96c725f47b18de096bf3e3c5334a699b8e29a2581d299181e30ea51bca370a6614e46554a0994122c0c2998a028ab714dc29a8a5c839307242ad46438c862d7c31f8b628c87190c3238ce8946f28bc2988a3695034f2c54052cd87d21592963c4ed21a942868508ca50a7228c2850c5370a6a28ba831d0a10a6e418a952cb070a722832950c2f501d20f0c9864495892a32f2665c6a90d56332a2fcc53d0bf13fae7f582a0899f14dc07484ce8bf31a242fc40b981720a9294dc52d1ca94a5e94b8a630a5629ea94bc5390a5a377206ec55901b909267398ceb17a234d41248d7a81bb03748585279996642f46674ca98a7214b46544a7594ea14ac52e4d2f9a5e14c4688526fa5fa2b5248dc6ef039e246c6c083aaa4d7081497e52298cea19ba8fec53519653eae29b8faaa3b714dc29a8a62997332e42958ca48ceb19d4264424984923cf28e2c6ab0da2)) (q (ReplayFast.packedGroup 6 0x9a465344c38a4a1b6c27490d509b203e4517446988d247f45b644698d7213a452584c30d4a1aa42348ca91465130e36d86990d764e0443783b121aa28ba18cc03702b2338c36d86d124f109be63b8c7d18fe211463a4159806e1b4432185b92819040635d86a916b6505a01bc6ab063216e435d886d0f5a040401b8c6f05ea4e4c4f080e302b209bc2618a89267a385c27485430a0613642aa8e53076214b4992939489870bd42dc86ab13c2038c35d886d0f5a1a64a3e8a1d267a2ebc27485430a06491c26c8bc30ffa128c1d8852d10be16cc9ca426f84de0bd42dc86ab13c2038c35d886d0f5a21bc0e78979179e16e434c947d173e2f0c99292e484df1aac2dc86bb10da1eb43e0886b0f6e21dc3ee826e82b300dc0808c6f06324c9426180cf02b1130e99285b927261aac35d88770fba21b43e087ad14d616e45e58b9f22e65142259c86d10de20fc6c244afa8ce28321e2c53d2af90ee636a94148203040401b83b90d5616e435d886d0f5a31bc3cb933d28fd0ee61dc86ab0b721aec43687ad006e31bc46680e3020213a42a1850309b20ec435585b90d7621b441f886f0d3212bc9cc8fe70b720f149ca44af94c22a24ab58a78895b241c15443c59b0a15521dcc101006e0c647f381598d5616e435d886d0f5a31bc4669393006621ac3db82f5063621dc3ee8875106e20fc437815927221e5c17d933d1366383c70b8dfb036246546c28203020615bc2b983530a9e0ee46e441598d5616e435d886d0f5a31bc46680e310ea20dc41f886f02b229846f18de91ba214cc0d88d85216e0ec481e8dda82b3056429c8a8082b31aac2dc86bb10de1a64972886d0f5a31bc46680e310ea20dc41f94150ce605641e2903d216a0ec427685bf01aa33d473143c58d5616e435d886d0f5a0beca0a886f0d324b944669393006621ac3db82f5063621dc3ee8875106e20fc71594311ca6273c08181b1232a463c6c282030ae60d4c2a783b9876e55a20acca8914f222a46c241538cf21332080c03702a6040418c86ab0b721aec43687ad22de553c3e0812b144e345409e8ddb103e20346f48545039e0d3435c8a4b1b923e5c94e936b0a9213ccabd41539fce0c6435585b90d7621b408080370f5a45bcaa786b914961aac2dc86bb10da1f040958a27006e1eb48b7880d10de1ae434c8d5325ca054c29a8b9324520eec6d941539a3e04f47034101895a1aac2dc86bb10da20340a680370d3212bc4cb8de31bd237444ca852f094a45a41e283b909661b5c2d8810102a6056442f44b38d5616e435d886d101a378c82880e318de378c29789991bd21aac2dc86bb10ea20dc9e7892b0daa14047c48d14895f12b435585b90d7621d441b886d101a00dc29a84b320f6279c71d905101c612bc7f388b8896738cca708e62895f36f47c48554895b00dc2568e0f1b9237ec7b1853118de26d435585b90d7621d441b886d0f5a233419280e30daa50ac7c48d1e895b00dc6f88037266e3f9c07c86ab0b721aec436883f10de505433984af1b0a50fc25644af9b7a30642aa44ad8762119e9ef80d4863300dc6bf43018362543a17fc06900ca0a9a15cc841293909266888d231a523e3c94f415986020bfc3a94153901a1aac34c84a521e2217c18080ec81a312ac9a1403784921aac26185b90d7621b436882b9063200dc0688a29187a475c7c840d18d561aec43686d10c7e310c7c88a2c806f159c2dc86b9006e034436d84e081a31b442dc8567006e0bd48be40378d561aec43687ad119a4e4c019886b0f6e0bd418d88770fba213c3e086d10c7e165c9c090ad006e436410184b32612188c76282fb0a5a056406884ad02a6240c39083530f221fd49118b8308ce1da218cc31918d20c6412485b90d56392a18cc14d0492130c2dc80371de90ae612485b90da20ae418c8863144228a462f91d715d90c6612484c30b723bd435586bb10da00dc97789c48573092435585b90da20ae418c91d718be4ffc61e43199fce0ae412486ab0da24c244be8e311c1a22e46f042b9829a092435584c30b721b4431f803716061af201bc6ab18824e0401b86bb10da213c85685970c7e21ac3db87c10f5a1b4417a88cd04064c2431184b306360ae425684af24e1092635585b90d7621b43d686d1063219945c09325282a092452680e3119a31a2124c66517020c6446082489703199418c86b9149631a435585b90da22e047f3930897031aac35d886d0f5a23340718a4d8a0629d2525c0f91aa62e02332c3190a8613a435585b90d7621b43d686d10c7e165c9c086650762136486a80f9282a2706516852d18b50c662dc89c118d216e44e08a4a82070d54081831894971aac3688f53261239942988dea93831aac35d886d0f5a1b4431f9381138250a4355863f0da21aec43687ad270227041d8883f27be48ca332c8cd0cca188a510c6d10c7e5052454c3b12079130e45485b909862f5206ec6b701ba1a52261ca4d115216e435586bb10de21b434c84c31a8a288425a8a4b294e14b46a74a4b94924b945254d4589862b9269ec539282928863d692471a7a038ca5388cd144134f692380e3119a300a603c55925bd2f5660686ab0d7621b43d68a51267a358a526c8a90b721aac3688a4d09861af24e2c6d10d324c1249fc6e5068e3652454c9c50b724e5c5ea86b91aa61aac35d886d107e) (q (ReplayFast.packedGroup 6 0xec49814e4584120e126f0ce6b1c8a51dc72d435f8c963f7ca79917100ca01f460a835f2a7e1a4411481391f85279e44785450aae279a020c25b27d238340208017003640f48eb86911bc23f0a8ebd4dd2a7e10c28e2ca8b274a38628c7c539141d3e265e3951b15152cb67c489d4915b1a8c4564b15965a2c1c4228b149be339ac6f888451c3d305612d832f295a358423c8c14a2fb30cc6318845188545ce3098ee2915b192c4564b67a2422d9c35e516f89ca43547215125985e0f0c61f4895912a2f4246ac8d5136143ce1e18c32a1e30f0c2e350dba94628921d1c3a31dda0f4286cc11b09b142de0e690b7046e2dac869c11b124143160e68db8a16f07cc1179319059e00640118db90dc22282856cb6329462c0a850c307121d41ee09390d2a09b019c035851e9f6f0d2c4a34f8b840a414a460c70f1182365203ac0af00e93bb607b8eec8f4b1e942c84f8981c6140a33ac80d0ce93d9625293149a8b13946a24cd38a8e005c07e8cd29ec7151c7b24f459f16328a781c1d50a8a0d2c7814ca383aa15148e28ca29e730d2c07c81cd10c13bd61a383609d8b2c5c59d8b09164e129ca0d4e9796021af2731cb2f0a622c22729c2611b45393e9728b089c87390c62d92e51865366e1a6817905160e32366c1d52276393c81f92490d99364662190df18b6129ca0346cd911e07542a2903f1b361b341608d909c9f07542a2871706960d8c81f94272346446c91780bb294a0bb434686cc9c971c4457d4e4396a619246194e3b81d22246448925d0d7538cea0b86bc9af303a46bc933c9c633f8c5fa4e2b8d563e349e84a378d7621b43d693d127b628dc33b86bc964b40f4592499998de310c6318bef0da226625c3c25b170d385e2af80a69c1f1bc41544e0da7d20114a794e078cd647fa33ac675107137fe29e851c9bd309645c343e99bd22cfa131c6d51a410276049809d05de52da12ec06900ca024c04e94aa83f71a3c3298a571bf6184c744826307d24b5c12e86e1227207ea006c3cd0c1e003406a4dfbaae6393c49a4df3814610ca1f6c121275d0f5e1eb83ed0c6d11c623984710e1137b6225843b1e892aae5088b0b00de2aaa6f4d2151b0537962f8945b2875378e5938b1d28ee2cba6f0cdf3028932466488ae69bb7196c32c80a6992328542c68acd28e92c165828b2b217a2c6a1f4c6b70ca655fc38283e91f6d2c065808c909ba3157434486ff1b4e48bc178801b23e1179635b88bd0e0a17940d592cc9b9320e43dc90b29b67169432586b70ca62d6c6b591390bdd346668c8b349b57081c9804af7a4ee2bda6bfc71106ca4b6a6a9cd5d2a5a354a6aecdef0c8a39c25adc65303e6480c5ad4d539a3e33aa5b0cb650c9232ca519c66d0d4e4bdc519820716c1144635b864b0ca614446b545f98e221adc32586531ad655fc382847706ce159206ec4b50bf20372288c51122bd2b363548acc87d3194c2d283e908ee541496b4d458926164269bc6451b95347e3228cb29a3319145844cf19a3233443568cf09a331abc3588e429a2b2aa43248b089603149c2988b009a1b14f42ac870f237e04942c34d038d761af443686d30ce61b54517883f1a3253c46864cfda22a491a288c51125b932e61b381429487107c2368a4299531c4405080a306ce340a535ccd314d6518262fc70f0ca6480cabf946f04aa317a640cb5b28b506565208194943328646fa4c7d8846199a63bc4f3190131d636986d519f924961d8892498bf157c1b6421da24a08743824c41878625d260dc5410d16456434483610ab2326c09f862b03f92a269c7870284c7098c8b580a1014a196caa4870a8c4f189c5444c199c5e46a40d2870897ab0f2c81e4bcf8c6a18dc2d584309797051c0d181a50e0d2f0e2b18d2c975f10ac5d5c6590c6501069f4804129e52e7e73286451bc92e0637d938f0c652db64508069045236ac0144b678cda28ca5adc5a50ca61adc74495730c6a53fc9f64aed8da61b543358a2f1a3234dc686907b1a4d2a269fc870494d7011453542fd85fa0d4479c4a818d36522a4f3d4f9014d1ef64f38bd887e31ef41f84a798cd654aa535ccd3010602548d44a67827a150425d842f0a41290e061849c801f290c73b400d801e0032530ca610c8a191c5ca400f801e43d41fd90f2948719146fa4a419482290c70d4a61975619246e24a4b9376388a521c3bb078237b2520c3bd0782373218cd281063128ce34d92fe945f1b4c36a8d2894434f8c89c841e943b38644e88e5494330f0c7114a15a5c22f443248dea93cf191c73b49c5853e0aa432594ce936b0ef41e08b9493331aac9ff49979fb2431418a9086932b2cbc2438b0890c321849d0838c92fb11f496e492ba3f24b2a456c5431159240e48185cd0b9e436a481d0830b96423a454c2cd04c5228631a863700d608a2431d207238e0e323fecc0f0d791fd614494388f4b11c42c547978a7a306a3c4c4871be91d4e1638660822b045494346658f12090a302c60516cd198e33185390a562862331ca150a5a2e622dfc5bf0a7214ac52145bf9a1a14b452045019d2e380c2968a6689872a2c0968e5488d312d46ff83a10a410c6633186bc84d335441e18d5c820322a42594037806e33cc01b810119d505663d28cb88203056418c80370b721a64234810110da21bc41f88a10762130c8508b6d0a6a) (ReplayFast.packedGroup 6 0xd9c5b58ca2877302f48498f03002e38ba1dac34b0e2243143828709247e492434085650d9a328c6e8836080f30d5c080871100f219347258fb70d023c2c96e87050ac20d3c68283a3819e32442a08a15076a51a48be41fd9ad624d4373862680f30d5c08083b90b7e18ec1b18a150696073403c86ff03fa45f4a348c9083fb15041d141b983721b54557407986c652cc1b2854106961c44abf92dd02760b3c345868d0d021a2428d8fb70c5610b40fe8d05027e01e407b91668c770d8c1a7835718d24c8435d886d0f5a1f0497d80e30a820d2c0e6817d02564cd469a45bf86ae04041dc8711218a1c4438286890e1207347e8811b0a820d2c490817d245e539431d43b98a821b641a58711111e1564785957f0e1204ec345868d0d020b3c1b28557183603dc47a425f9b86097c99285bf158a0ee43e88b148b7f4c94a34425f8bc64c94637825f1b8636ac55c8abb156647a455a43a38d4612d4a9483a31c290ed6067932506964c846de8b05076a12cc0958ee12326038c85688911c7e34720dcc75d037113fe99192dc89671aec35e886d267e34ba1dacc2d2886312a1abc7110d7216e4a1b8de50d6e194c2d281f30e0a37ec31a86e728d50ae67f388c3178e194c10482f72a063572080c10105720d5c5048d19076a12cc27f855b8daa2b9a259cd19158228241a4871106c627ec2598ad30da213fe56686bc8967346450486ab0d7621b427f86ab13aa505425980e30da61b441d88b2489ff282434c945316290ed65048abd14162b3c9d2941516261b543688ae300822cca1abc10105720d5c1da82092242528c27f8d1f20d513fe08082b906ae0ed41049392876b2fbc08082b906ae156c1da8bfd118613fa2adc3b502020ae41ab83490e22505c32588c327161a6435d886d0ab638c4a2691b30d79156e34c938b10da2934422938b18560f0c25943b58e2204041a4836313f63f9c15c835728d2040415c871106920d8c4fd8c6f0da24e2c7f38e3286af4e341ab83b51fce36f42ad43b5869231a41ab91c5271a1c44325944d145e0ed42add3210d790ed61a487110c9631a41ab91c5289a2e7c5e394e7098651dc71e435786921c441b189fb1fce4e346758ae51ce50ae608083571a320ed4560855b115a30ec15c9229159a1aec35e886d10d616fc952859723e24e0215cc69920c650544148cf315920ae456548ad9a320ed42ad83490e22192c4569063159a1ae468188ed0ab255fc305455b95820d243888363295e34fc4fd8a370c9e2c9c56a8b09163a2cec2cb94a8876b346455e9373159e28cc355947515c50d5e2ad8357076a23e435d886d04121eb48db8bc728d10ed62ad88c306ae0ed45fe8c6f130248a4a0b89c10d7929367f18bf29303436c4c086ab17be31045f0498191861af21dac6b90ab6230c1da835702020d24388864b115a194c86d860b282e23b2461c64518650ed60808357282e156c1da8fe717fa31bc9c083b10d7a436c4e092c701090ed630f834f06921c4432588ad269a471c46186b7076a1694a6b8f0b2271230e86d94170d7621ac3db86b90c16230c476c6bd1a063a047e048c39aa62f1a30fd46f093228da1abc55b02020d2438886b906c6488c69f89fb05ca230c7f3864f0c3e0824476860b288e19841c190610df611f41c391f506ae0ba406a83cd20f523b61b194af1301187e4e08c6f0b2e313c62d90df0956187c47694068ab704046348a3326421aec43687ad25f6038c2ad88ad1fce36f452686bc8ab71eb434c855b1f123f8c8fe4a3786921c44384855d0abe4b9c9034a3386921c441b19223295e34fc461864f13f637ac6758e3d1caa39cca54859b1ce226069d989811b7527ee12d8f6f24c9230e1b194af0e223584a378709195215749734663a8fa2aa20dcc8c3157d040651b81b9142a198ca348a0928fa2a8c54a8a9b0d56275442286bb1542038c0808a9c8cc72b049c58b530a27081c5b3425f969e2d1c4228b48837328dc12f8a15037227ec2898a330d460374a3e8663077128ce831947d07732a5c1dc8a9493f7285412f89fb155e2ab455989fd0daa34f24fdc1b90d6e285412f8a370e222d4c10389fb0d46037462d8bcb17fe30cc516806f025a3c848638ef893f728945b341b9942a097c51b81b9146651f454b8aa5153627ec36a8539240928ce0dc8513942a51a451b41b9942a097c28992b1155e2acc4fe86d50371144e35c860b04be28dc5198b53040e076c8fa8ef909d2409c28990c71fe23d2c0a88a2c946728545128b430cd61aac5194ac585ea0bdc5624b438d7a2d9c36a820716852a86a3e86bd0da62a8212fd22306c6492491f94af04be0b1ca66425f84be45e258dcb670d7a081c3698b4c946f2c6c51b4b239a2a48545714a37a6422cd46348a15146e2f4258dcc6916464c948bc8dbd246649c458d8dbd264a497469a52718ab629d435180dca4bb50545a08384a4674bdc8ff93730d7945e61a183631a7e45e4911923f028a008c00b802527e64f82914c55923e9488e1b183430e22481e0ed838c96472854591920715c64dcc90ac6d516371af43548b1a9c5738ac6754b23942a0d8c69f8a75241e4bdc90381bd1645483e329946ea40f31a48ffcceb1c562f4212fc36306861c4438487050d1a411c7f4825f03b60dec060838ca3fb291471d8d1c8eff165c31f877ea3e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc23b925908f618dc873936f051602cc3288f6b10aa00bc79542378c2a116487682bd009e43aca6a818d227211b49b790e713de1944059874a81c30d5c080807902d20d8c0dc836706961c44070825f24a503861ab810100f23a640b48363037207ec8fc823701c24ecc7f38dc304820d7e3558acd282e4c84722826e84830d5c08080791d3205a41b181b903f647e411b93b31b8603847f38d02846f06e40b4836306ae040403c80e10bc63f9c1b387110d72182c16782411b2a097c0fec23703f9097e2a3837f1ec603e4788807d1c5e20bc851802509da0f44a25424182d20d5c0808079037203847f38e9906c607ec8fc82411b86303c6814241a3ce1574093948c83f70d2c0e8917100f61bb4a2b81778306035c71740e186963a64388864b22e20aa48fc807d02ee11dc319868f0d221a0c114915f02e603820bbc07d0c964d341a58e990e224b74a6a868b0d1a1a04215915f02e600a4070c17102ee0e3c08880e0837305a41b1836506ce01e41ab810106961c4435c854102da37e408481b905ce489c0fd88bd0ac247e4033875483f7489c1be826d029a182c16784991f9a40dc7719061211a43b47ed92e71f6e0af40c48459051a0a648528f6b00c200bc055924283730d5c080854102d20d8c1b2807906961c4474c81b90d6e22f42b091f922e2318403d86e706ba27120dcc357020201e435c8e9902d20d8c1a7860b059e303c0dc84b503f647e49a5812b04821aec43687c115ce4cd45604241846e049c7bc41fb80f63d8a0dcc169059e1ae41ab810100f23a641b3836506c606e40b68fe70a8207ec8fc856125ba1a2c28d930708da10a4120855b0b1a5032120c60b046e049ca118a43001907ee1a5871103a252fc08d838e837305b42a081d5111e3c2c8df85590d16124c28d89e70aae10cc9f882e7004e1fb20b6c5410c9645c48af92950d0254520b4c07906ae040438886b9218a0b9c17281b9048207ec12f816906be178c7f38357279505a635c8357020201e438890c505ce0b940dc824104be07ec32794af02d21adca7d865d1a1e159409a94ad1e22366c12280e311f21aec436880d109e28745c18df082d31ae41ab810100f21c4486282e705ca06e4120825f03f6193c7f3834b0c164c643309447070611e423f8681262249940959147048a0a2c1468de11bc6392c8af90ad02d205b441183e71b220824aac425f8e22097c19594fb0cba158c6a080ff1fa10cae330944708f211fc15cc68b1935097e2a087110a2e04f47da9347209e52b20fdc711218a0b944478d4709e613a40fd80d50c260f346a091f708fa41ea120c1b91fce01e41ab81010e22431417287050d4a090412f832b0bc63a5c1ab810100f21c4486282e504be09040dc82b906bf520c14c8f6285730d5c15c432b86ae040403c8711218a0b9412f82410e0a1a9434681b9208e0a347258dc30d7621b440f8ec506ae1c443828101218a06e403c82e504be1a34823828d0482392c15ccdc31fce50344cc94690aa9097e38887050d161c242a085630ac245646a04241911e28da0dcc07906ae040438890c505ca0b9c16a835f0c96392c0dc86530932376c60781fb0d7621cc3c5825f1b862bb49d18d19057233ac1208e7084bf2f0c345951483f73a3c2af853a8373192c38890c505ca0b9c1a5861f0e0a1c2434486330c6a539491b828b02f2046c1c5407986ae040450a80790372097c3268e4b03f60d9c1b1870127a6328c1dc91dc83f7193472583570e22431493f82c7247e47dc17680bb03f6033c3ae8acd0d99097e0dc807906ae040435c86590ca6196c12f85bf1a0a0ed40e8836306ce0d2c5b5811b024e015c0618f63030605e49d0800d0dda3c5401283d684bf01e4329865b03720d5c0808711218a49fc91f91f705da02ec7b181fb04be4ac435d886d15522cd47e38ac084bf370c50a825f28d247fa12fca1518d22fac58d41fb869645ec8d1911a837301e41ab81010e221b642a081b90c9a392c7db8685292e07ec1a783650e02146c23c80a704be0e8a0fdc7110c9a3edca4b86810d0e392c36c834b06ae43149a78af5058e47dc17680bb1a1e34344908c9101c642b450a92b5133106e61ab81010a821b6403c87110d721964329865b03f60d3c1b194b30e02341412f84b3142a4ac40dc8ac50d76278443680e30f823b84554812b1f8e0cac57144b38c1642dc1be862684bf0d2c7cd8761023e23d20fdc65b0cb21b6438890c524fe533203cc357020201e40fd864d1c9618ac1b1863b1b8612cc2a4825f16461d763268e4b1b86178c50a83570d9a1aac137925d13311b366e18a151a0512ce03c8357020207ec326863b0c561c4496e88bd096518ee1ab810100f207ec32685bf0c570d2c38890c50e0a48fc924868106c23d7a1daca150d72182c3138ee503fb2c0495886bc83f71ae41ab810100f20ed431586ff0b7e0d8c1b283670e221594924932d08ee11ec31d81fb03f918ee38881cd06960e3c1b1860b16d6046c0938f63274200342c7841e8c570d5c0808079076a16fc388957f25ba12ce34586a50965189e167860b235608da259c6b90c160d8c1a78a1506ae04041a584b30c4e2c0455081b88c4f0d5c080834b069e0d8c25986270412418409390708c4f0d5c50a9123163512ce50a8c69145e1af42598b630256508470a45bf86c6) (ReplayFast.packedGroup 6 0x23ec17dd3931a3d083e3558db500110376107860101ba2c22107c20f001207fc9c9800903fe347c47d420f9866037606e820f14e60bec004420f801207fc06e820f05f614e429584d723b50bee0ff86450ce1083e32288fb0bfe03548fd8699151a33bc29c932f08d21ec43da89bb10861b742498673180103768858645001207fc5b385392716037451241e585ee320a099c5110bf10376351800903fe47ec5b38a2b01ba2702004c0091bd600240f28301041e0c240048133217a3992107c31b0602002417d81e5271a04cc10791c5256a27b40718875216a20dc27680d519ea399217dc00d001200dc0f2938d0266293c6b38c0b1ae242f44f693a50da61b5495a886d1abe35b467f80e30ff214fc25a804109a640f45bd84ed076235dc79a41e582660024006820f0a720c6c0f282fb219a0c263698e5485f71c3c01b86b90ab255fca1b41e5841e00240998539061250543698e550266083c29c831b05f6038c28181e4863700246344309801233aa180c0091c7907960048db682670c2400680370c92190418d83550266002499081e506021afc43688770f5a1f043ee8ceb07ae233469a835125a6289a180d321145229fc51c8a6f148a27b47bf8f3d25fa0d44435887703661edc3ee92f906e6474c12641e580124c8435d886b10ee1edc3ee81e519d62e7c1808bc683cb4c845148a7f147229149c98f7f1e7a0d4497c81b303ca1cbc11a886886ab0c6c0068309006e04cc0048543001a1ae41eb8ceb178e13a46508a590986036c3df918d035a32aa18dc0090db636da184c00d001235ea17dc00923064db41d6420f80122a2a101c3c30999066634c87d50fae381c41c413380822852072c885234a3f7a042c0e9062616f4928400980120394a51808518650396072808500121804006803702661aac35d886d10ee1eb43ee94670406083ca798fdf01760b5492a819906e5083e3008b47076a144a101c69907ae2932099cbdf1a3e51a2072c0850012003464486ab0c02300c7c69466810b0024322946901ca436c9c589c10d46037425a83b9010a249498540e58c8a002430084b3077a0f0c1d88b6728d2003401b86b90642035409986ab282a1aec772860b01ca10ac0f1d14b18bd04ce006803716822f840208bdb0daa38ca004c0091611004e98d8ada8013003401b80090be6463c8858b3911d2194c6f2889503e6480a004c1e30012418c50485390a5627fc50386ab165900260f1864505f623ec101820f28fa003435c8321006e12cc1d683b107860ef41db85b501c60c241aa80130d56505435d86d30daa39fc004886b0f6e0c6c09983e3207a555459043e395ba2c445878a9d0e1e14f43258f848027038c107947d001a00dc56580d5152a40f4aaa80411b66004c5684355940a27fc81e94150da6281a17dc00d03c600dc563800d140214e4322947d282a11a454c86d515d2010456c41e383c614e44fe41e38c8a12cc1d883c3077a2ab406a8ab5282a1b4c9638ab883330d3c6b041338d561aec43b87dd10da1eb43b682fb241a1e348ca87290e4a0d541a9872b0eb604cc8ef878481cb1b4c8be92c718b5004e071820328fa003401b86a7116a4814436887310ee1b4c36a876d10961f741f78517036203943c6919503c6175c2ea805108d61ca400987cf0fd606648cf83e28a2f28c481e8a3487df1b543698b5d197601041f744d78d46037453d44b38d3254ac336866b2521124e272955521aa038caaf8e5688d314e432292a0810b14ac29c864501aa0ef47de8a5f010a29da22cc3690e1110ae437869922de310a0dec1bd1851088e1118868883f40e461643ef9a4e40f468d43e78c8a327c1de8a78863303a418c43d7918631a21e8c3c10e8d0ee6617853914550ed63238645168d0eb64e3866b0cee27821d1cc3f224a4b0a1c1c70f25550dfe2fb951c86bf150c97142bd8a7e11a212fc5ab175d072638b81c884831a3c1d642378a8a325a0fec6d32ae107ee34d91ba83bb1adc9e44093812607720ddc52d09ad06e634e85fc82db0d347654169911e351a09fc69f17190406826813e81c316941f74079936a3ef2006c357020201e40b4836301c20034173922702da19741c1416d8e220d5c080834b00f205a41b1800d244e1ae4070816d06fe0df4173870106ce12646ed8761057905b61be82e70e021bf41b3834b029a0dbc27d87cb070647dc9e484590c1643ac81b90e7031a15a42a981ba801b05a407086fd06c601e41ab810106961c4474c800d0cba47e452d81d100f6434c0fd400d86ae040403c86b91d3205a407087010dfa0d8c1b3860b263200340fd94411bb611cc7f385e323ba07f40b480e10e020d5c08086fd00f21ae474c8363001a07eca20847323ba0d9c6ed85e31fce097c6e18c0f27450036305870106ca05b4330847908e611f464d8fa3097607341a58711071e049ca11841f001903861ab8101069601e40b4836303720384913871106fe08dc0fd8367117a09041c193b31fce370c1af8d0287070d9c1a591f900ce0194a2b924c8483192c7c3945d25cd08de388835702020d2c03c816906c606e4070922706fe0df41b28367029a1ae430582cf0932418484690371dc64b9c120823705790dfe2a39483053205dc0bf42bd9fce0d5c35c860b1dca4f2a120cca3053244ea11bc45921da0af413686150c96)) (q (ReplayFast.packedGroup 6 0x3fd20a5c47b29ca0694a659084815304748444077815e530c0394075889624b40154007a11210348414001a112000406190870152001c841805108ba02dc7a680772102112c0a5907f00ea1074846848d10061f9c90987011205052e05f9029018241e402e84610186421c05482b103161d0a03bc41300eb118406a400788c2103406a40018186421c84580010ad2001a000d08b0002420c05b8f4d000e017402880c3210e118489e82710186421c22f8461018241e415882ad20fe41cc03a880310021f9c3f9873900ee42141cc843d04ce36c421284dd1fea13ec7e48335029501de06190870152025c31882b31e2e410c0f6885b29b209b419a827900ed0ace225927d07424202138d08f073e017402880c3210e1184159913d000d0006845800104e242141d380c120f20acc156908f24fa41ca13cc1511fe909c6061908708be09c440087f30e7209e41cfc0c120f109e6061908705620ab483f9073016e3d3413c839f210109e6811802b09f614140a694111fe909c623080c3210e02a4245843d1e9a02ec24890788003000405b8f4c80eb11840618491210d00060008007817e40a2000c05d0186421c845845f08c2025c38d87df07c2000400380c120f21c8c842843d00ea109c136827904e21854821885b20e51c8e02b90448e371184061908701521ffc245844b087a420484284072089118684480c3210e02643a08461211a0ff438d44618e820fd43ae87410132423c230871b8e364202247c1570e4639a2230c7752116030c8438461015202dc05f8f4d2052112c3f88569091d1dd6061908708c21d041fa80a91e764114840908500c610ec09180c1016e044c81490791e9a3f243f882b3009a06248f0474187ea030c84380a92106030405b80bf00a211741fb83fb20f23d348149081211a01743ba87390e82423c159922d0312201e0898fc88eeb00fc3f8843d0ee91fc6794811d1f411d0601f87410eeb1dd484247418186421c22e8051016e3d340619087087a017405f9029018241e405488fb20863c5c39b87410fe2201c83f8701211615a48a648fb8c2613bc1e948ed8e1a1acc99c909d0e0923a609e83368a2f192c1a682a91f3201f428b48ada39a413caa44749a56e31ca1cdc2530cc1079e17a86d30d3e3eb436e887d231644b41cd87b522fe0c3428581e70066375a39ec6e30dc20d3403d9489297d19561978f6f217513f62558c3086230c4498b87b30b8a054e4098152888b152c2938865065220940d68c4c88871a7c7f142d789fa1952140cad515822c9c58b8a0f095635e2123ca3f01d2330a100c4f1171102d630980b4836b1cf4221844508ca018c05583df0e9206d4100824705ae0a022f2c69b0bc9224667b813319d521a610a8eb310ab2b0c42a8c6b27522d5242acb3718d62f4a427cf191ed920be36e93550d79195e18f84f50cad208e9e882db1b2d021640687ad1f2214dc04244598986475a1e2c63b1af5071e2a1870f0ab212d486a83c519423e6c2c38fa3137e0e840e380a7261e376c22c47ed968a2ac4605820516f50b0637886ed054e0aa416090548e8b541c3a247d18a8e42d40c991e3097229aa3e7c133006d1efe72c8cdb04422ca20f7c3450e220d8c0f789fa8f133f0c34894dc8f0b36741f5477f81f224fc0e783aa8ec303e471242a3812e0a8a3aec5dd246912361fb848c8eb30ccc8e544bf897e45523aac19d033e4bd2046c08d0eb11d2e12a82a68e8f4ddc6b447459d5a53fc99c4729814a4912218c90f08611b6606193668d9b0b1475646a7859e4c64756466d8e8a48d4381465188e64ce231dcb3505b62f4205cc0b91fd518ae83a8ce1248d189e2a18d448a2b14542b2461f8b364a322fec2d11d5917b634f8abc8bcb1a7434f8c3c8bc72a440748e208ab72c742ad8b3a8baf0824a4745d584124c022e9c2db16a5171e2e391c91551171e103820d158116fe2a380fd28be512a2dec0fd17a916ae73785311be916361e08c248ab7129449d45579cde1e246df45538ac2029a29dc6d31851145e12c81008a27095ca2743cb8c964f7ca94933b07961a3c6f4911489af01f466944cd80ce01a40329457054d12be9808c6e892701a45f3440b99ae44c21d1c545039e497a1abc7ad0f82124a080c5410276040217dc5ef0816179a099c35702650a56345855681e304e4078428f88f611f438442898ac2197445e41ef982a4d22099c0dd001a11a48ae871103de0a2409986a30a8e392c14d82951e710a26388834b06c6431414494a524ca0cf434681a5027a364a099c6c110da1eb400681ff026620fc17d8f9e82671b04436883f001a07fc3bf81ef0e2211a406e834b118631bc2668b0321f2192c12c828f07460864099957f1ad6011c37494e5030107be388800d01ba0d2c2a281d5008608640f781ed294a365406e8469001a15141a581d5008608640f781ed294a135a0b4c4af05ca05a226bc1ff0d821dfc436883f0f5a13342f691b701c62f1c88d85c70526342425784f301a913364618c6f0b8e43e432594872249130e01392c0895f0754447948d1b4e0f1481f8c128927480460f9334876f0edc7d3446b9e063d148d44469842a0032215d48703e6516a1f7c245290d0f8e2ca85d2877316549a143b784c24f821dac6530b4a17921aac4af14750c6e2118b3a861300940a2430183fe) (ReplayFast.packedGroup 6 0x146c3449339019a073c0ba80250262559c21941439e161a2c46d870f014e048c4df40cd83b6033406191be819b1564066870f0a7a44ca066c0cd0ab234fc387853d014a026405181db237e11b4238847304ce093a066c5591a7e1c3c29e8399052a0e7c28d80cd014611b42168479028646fc3848023002e3e941c08e5d22ba0a7a066c53d0ab21c3c69f8399052a0e7c28d88db06920724abc86810e0e03347859515249e18c417391bf017a222214ac3990e1e0d242ac8d3f11b605a48ee8137072a0d9414a88f525ce047c8f342958a7a0a5499641c98a7a15643878d3f07320e7c28d8349086600940a18175012a07245de892a873f1a2c25e8cb90e0d0e662ac870f0a7a4e9c28f84ff0d0a12ec23c837f08650e563878da708e24b9a1c8c56108f23e8a195d4fb06561c221bfc3492af10be623d897c800b001424e80a3265a11c215fc71112c10ace1bf90ef13850ac62a193e4848f091c5f842ad92064f5a155ca13042606c43f642a58a6e38ea13cc72d0b5e1322138c6cb02fd099e1fc846b0d16279a132cbef04422b02121c1b326a2314a0e3c1c7188631a462789ed10da2034a708c32838f071c06e8c68838f31a46278c33038e0ec41de8466838f071c63189ed10da21bc3548c330d32090c13295311841099649495290796390a121cc6f0b724e020e3c24318b624a427481c6848723e435f886f18d230cc34c88c325c9081e2e98ac083ef088400041b780fa0a920dac64b1755065e34f94e2831b15044744187a1f2211c3da830d0cee41aa0abcab7040e2d2a098c1570262061c5e88b351c5631a20c3c1570262171c0c38b5327262d920c3c13102ae061c2e3818d181a174c0cb94170d75065e439878b04850636098815728f9062e2a28008830f198c560415782624ba410a8895224e0c849ad81570c8e4cc4300820d01ba1ed45848ea90dba14d473188c1162d055e17583c51f162cd2098c2eb07d2085442a832120a504be83584ae81df3b644f640ed8cee272a066c5591e160b4c85840a984621adc0fb407f8e224682028d097221e174487e4039a132173c87f402b812e0b1c9254007866a3972000c001031640a2000c007000200aa003c00707ea00e48408413211100e601c90850732014400090870ad202cc232843b0916200c06687e72ac90006000807f015203349159082819b0ab402840a98832422203fc2790072421489b908100a206d47a6890701523e840658039210a11941fa840900fe420a045c4410aa10146844908b00a20334015c02b01150336845805100024d82015c0a91f42055c015408b920e3d32028c41309e61064077841d210200e48429087087602cc1fa9083211a01447fa81a5091a200c40087e70fe6484c811890309f651c2028c94900724214843843b016602a47d080350732118c028806300023adc75d80cd029e00ac7a680ed20b221fc0979079211e410c163874d1ff616ec83f87e31226022c38c861520e60784145826481db053c0c380cd087602cc01a839900a2018c4018801100a1f9c3a887e50e42470c3bd8267242603b41e382f90b3204c425586ad0b6e06dc2b59128825f00e4842843b0002416443f9079211e0b1c90440ef881a11ec1f5801b0002016201cc0391e9a062c81480a91f42055c097802a8073062c814812f210e02cc01c847701dd00e68448197031a062c84480a91d72286c5b5834d007215ec2ba94ed2af21464a36403996d609b450d814d007204bc843845d00a206340c59029016602a47d094e51fea53b402f80cd030e15042b291eb035641fc04590730c62496c8479079057e1ea20c6c18b205204bc84380b301df422c0c6856901de06dc0a68a1a81df42240778197a9a6420a077c0ef21021de43f3908b055a53420c5c1232111052e1fb845d00ff065c26e875f0fd601fa077d08901523e840778f4d025e00ac0ab8123205104be158908881df0e848448045105613b41ea4077819a053c3b28fca80e7376c64c402b81523e8401580cb1f9203340c5402ba11200ac1d89087015e02a47d08ebb007e104c091902902263f2403b908308ba03bc84283a100e600b479f91bc80e701ac84380af0ace15a4845847729ca3fd40398105890e0352039c04d01523e84016800100e6216409782ab1d8e41fa077c45d03120134057802d00ba10f41cc80730aa23c7439d87370ad61d448e787210fbe03b473482f9084e136c26f85a3101101de01581232052044c7e48189210e02a47d08f3b21160acc2b49085087a3c72015d08701523e840168eb71d764204015873b0e6e1d448e787df00ee0fd41fb83fd2106422484683910eba411407780ed211e421426384c5072a187430b8123022640a47e4810518aa39a203bd087210200ac39b87df089602a47d0802d00da422403b9083081a09c48228d9f210a048c8118d8714a6152c0bc814b21150e460548fa10196201a03bc45d08960fdc03b42b3880641120dac18901523e84065804d02ae02ac016806300023adc75d8e69091e1d5c8e785e10ace1ce43a787791e5203bc07684410982420401f8411079e45141c8908b036a1c92158c46d0002106424d42ad89ba09e6403908884e30004a58908902464224814840d208a201c8409087210a10ec22d80b30ace02a47d081891e3a3d3450d814d2a123e543be418ba28e))) (q (q (ReplayFast.packedGroup 6 0xbd40c9869f22c208046438565069e1c0423b888106ea18f43ea881f10be44442c986190c662cea100c29709b213543788cca8327089c13d8b3f03264ee45934193819a2cbc113827b167e2b9c58e854b1cc62c2436a8ac10d3e13bc0c980d5090e34644334193844e346459a90b5164e03347318b0915ce1b54560869f11c20e1442e85c70ff60a045078411069a064c8f18d8d08161a3c1d8806d04020c6c22a42819a3203347318ae70daa2b0434f8b2f10fa45fc8ba8b1c84f72b9c0668e630daa2b0456a8d19279d089e0668b17221a089c59f8ad5222e21b45848b351a320f0c1404227844e2c5c27b89d9166a17c43038b390b2a2c247838b1c849f2b045078b1701d22c740668b2f20a220543da8ac1119a2b52113c22715de2c7458b80cd01aa0c7c4d185f1161226541dd92b310221fbc2004227962e2c7425280cd165e03548868ac108762c9c1e38a0f044e06b44bc8ae70daa2c2468c93d4844f03345978ac1162e443406a8b1d078e283c21d8b270d421c34113827b069e4bd4127854915ce26ac4b991b684f7033459789950fa5089e58b80d508762c9c0668b2f1582443458e83c7141e09ec11387d484f72b040668b2f06ea0d3c1bb86a1221a2c5c34f870d25ea093c2a48ae713561b5441b88650c7a09ec4a3834d15510f1e0d880e9078e414440a87dd0ee61ed41bb83752592377c189443b819a2cbc06a8b1d162e152c8cc8b08884f475446643c78a6633d41dd89a6819b033459f80db078d06de1a681b6884b192c3a54411869a135a078c34701e1080e29a820282f7028c0bd40938e2e024a0c7c18f2831100e2a3876087c30d34266435f981e33c21a0c1c718e50cb60d1875885bb01a472942818d3a19d2100c64b1bd107ee3448b8083b30d2c4304115823604520e4c64b170d05ee052932c82071ac40814093812a024a066cb1d0d662b040bd8ae709ea1c4c0128b2715aa23840ec812b03f62c5c2a18a59171215740e484f511c2150c5c4854915aa1ac40128b2709560bd434f80db141e14b436980cd0f621eac3da878f22fe1cb49da842104022cd42cb8b3b03c624d45548245247a2c22100c025164e12ac3698b390cfe2cd20fdcad51582036c507933d01d247520ecc025164e12ac560817b15ce036c507852d15aa23840ec8b1705024cf43d587b322fe1dc42878f6d08822c220ecc4ab0d6613d4389854314b22e2431585490aba142c41091770393233407191072a7a4ebc34981d9014e22b41b4834082f713d406d8a0f004a2c9c2968ad5019a2bbc470812d06a2289c3e1917715824af458b8b1d0a8612ac53e8549171104a607484a7025a2e142d094c681b705ec2a2870f039e07ec0e48b1706be13942af859101b603e409441c982f607ec0e48b3f158223e40e78025164e1b4c38785450a524c2431e84f30746162c76e8d15069a15fa0fdc0d503f62cfc47c8201162e1afc4368b1d044f20349598b08840303340fd8b3f11f21a640128b270e1e1afc43782010c7a393a100d483026107ee0bd832c839313c443c417b839e05ec40f8ad511c203341908b1d0d62009459384ab0d661c3c2a281c909e226b41008e931672152459a8b090d36165494f949516763ba457341c9839205ec3d68ad5158223340718907075507260bd87ad15aa0d345548ac126622cd20bdcad5019a0c8458e86b1004a2c9c25586b30d421c3c40b8ac103220bd487185f10a9215740bd8d950e8a2c5c29481c9069a07ec06a878513262ce4a7e822683f7009459386d3135a2c2468a81fa83930094593817b15ce2b540668aef06a20c84871854915822c74255870f1b2a2c5c2948a7d0256073c2a2817d01c636b458483c3166905ee06683210d6606442f88ad515820bd458e86b1004a2c9c25586a10da615141a3817b0c7a07243499525162e0b744d68b0903f72ce459a8595078607ea16ec025164e03340e486932a4a2c5c294854506420d1c871855d0a921acc0c885f11716073c40b8b1d01aa09c44c983331672483c113c55b166907261a380cd0642438c2ae855f0a9213d45c581cf1582009459388e1163a12ac35986a10e1e2b542a282dd18ee029c11b80d5161202f407180f701f214ac4668b17044e07241dd8f70819b0f8456080cd162e0fe62a293330ec10f861e783d5863e0cb21e7cb3f078f002456081ff24dd033658e84a5019a283c074853715aa4b3c99e40cd819a195c59f40cd963a346406688b916110e9e1dd80d4873f511456a40cd8da6033459343998d3220ba1cac3031dad0e068ae8144856f319467242959f8a34c2133c653290e452c12a88ec849f0d1c10d82b7027a012c4bf833c83931ecc40987ab22fe01b4285871f0256110428381788337519c73b41759f521b1c7dc414384120b6c7e38664818f0ef4322860304122774a3340af8f5a519a012c5590e1e0094a7d8c070cbe55fc9d988db0f2e068c05380c30ab21c3c01294fb2766301c46d8eb5237d009601291bf0a7a02bc2ac870f018644ca057c5590a7a11b42398bdc80eb02bc03a4025819a236c2ac870f0a7a009497a90b10e121a2c28d93a7228e066c0ec8ddb2652031ca1b81430c1643220a1c03719ed031e97a8320804b076446d85590e1e14f401280c70246161a012c19d019a3c2c34593a72286050c05283691e161a2c9d3853d0ab2) (ReplayFast.packedGroup 6 0x2bf2081c2230bfe040a111c01301a9040e88683e681df4434009813301de358c09981011a760cfc6a64101976a2112077c013026644346a882691c22350c32285ff2585004e0998013020244341378c8d0a7a4fec436826301de2dc40818b7281df207c3e780dd02661a6413c8d4b19121294077822319f252542da85b1070a300a111c18d0446353a13cc81f0f9e03740998645020609e467d818d0446356a13cc4431809098e080826f002604cc6a881031c21040609980131aae04cc00987cf01ba14f40808b7912d60f2a080c0dd0a8e09bc00987cf026614f413c834704c604045bb947727ce3142080c10101b9088ea3b8223222109e632280dd04de004c09990bd2a5231d2137c13300261f3c06e853d16ea35344b283cb1aca3564575884484c70d1c81982dc82030d1c81983cb0f9d004e06e80130f9e0404121c13303331ae40984101869a40cc1e54013802618040808aff01ba14f45d0910d0f9e066412d818d1b9627b4436880d22d216dc2dd86710a7627b4436880d22d216dc252886b0d5214f45d0869904f20bcc984916318522ea4631419993da21b44068601221a1a640cc88390b6e45a457e41998daa345a080c6010be6443434c86450202066408189ed10da098c41c4199961a0404322910d078619bc36a8d2482031f3c06e853d0202040c0cc8a9f0da606348a58e2883330f0c322910d0cdd040e3548faf29c10406322910d0f9e037429e8101064a37f2080c6d3176206348a58e04802744343e780dd0a7a004c32284b316ce06641e181ff0b6a384417f86d30cd619dc35d886b10ea1edc41b8101060209bc1d680e304862d6447788f1174a2e9c0818979035a0e948cf857306ee0d4c2a784892369090e335824284df09bc5a443018f9e037493185d704df063461c41018c8a12cc1e1810128d209ba17fd10d281909be36a8adc837b145c12a807b0ac6154a080d41728ea2fd2009c7cf0c2a14f4360886d10d621d443b87b7106e1f740de82ff0c96004c6319417184a2f7c5f981011e7a0fbc6174013837a004c360886d101a44346528ca704de45a422182f716dd004e3e786c110da21ac3db8875106e21dc3ee81bd05fe192c06e834d0f821eb4997946703fe004a17fc7ad0f9e185429e8b9b16ae2e545b48b470d563cf408092f928ce1e0a0dec6c110ee1f7443687ad221a14f40de8b57168e519c54d41bd8f9e037435c818d22960d7c17f83d703790bfe3e780dd0602090e12d864b068e3f7ca7980e505fe0b5405d807d060a1cbc039834f188d088e09584210f1104063e0835125f242cc889824304460dca021c34d0a82145c0218100867f17fc1e842dd8b7a299c09e82dd28060cfa2a8c5bf280514f609985378d7209b40984337866e318a289c4d70431141600a850486134f84184833c8a0f48c415444d7804e135a282c01f098d137e36e86bd0f6a4c7c997940e89af192c2d684d6897b01a425e41f18c9608640f884d784b212f2266c029280651ea263c6ed04320bfa260d23902fd12f631a8c710c7112be2e38bd0893b2bc450881b11661124628980ce891f07046dc403f89b200fc6c7419f833e4542246c1f3232e0a82245c20504122f42068c6d301a111ae46a933088cf14aca224465a0d241941fb906c88c708242fb934088c308241028b9c84cb099463642338c8a33aa0fac23303ea0b3caae43118a6a082432283c30621117e104812e873f16942ee91390c65055e1cf815718950e7e104839e88b7501407f444b855200f4a9c4441881607da21dc001044201da205c2cf232e0e22200d18724150f3e34d85ec878f1d341c643a183fe0e640e3439f840a2eda19bd2011a610c6e2ee829d26710a5e16386cc85030d34376937484f70bd443888cc849f1ad44d44227869a55e20f3c59528ce08242fb891e82a703a4104831329ee054c3d941938c8a14c4a86416181f6263c037415b81f609f403740fb967e2b54066cac126ba00ca03bc07700de2b0401980e315aa1fa459f827d049d01be68c80cd165e2b0403b8a0f0a6600cc071806f250a2b9a037c0cd165e01dc507803301c62b04299806f16761b441cf406f958201dc507803301c603345978aef036214cc9db816100da056c095806f15520d1412d8fc329e60cf417981ff1c2501be03b8a0f00de2c2203bcd1915aa2b0401980e3119a1ecc4099177019a2cbc03b870d0d66064c57383471cc62c2434f88e1288a4b943688b271676150409e934701f63ba458e856120a2029c8c98b1680ef01dc59f4193819a398c01980e315820bdc36a8d19231501de560803301c60334597935301f22c5a019c033044e09ec03b8c09167d01de0198ad5158255b40064033963a03345978227032609ec577828100ee2c9c29386d315822b5417a814d06461a7c46f88dd0d6212ac2a5803303ce20e43dc810280ef0d1c2a384b511623ed409e83a128b20cdca304033844e09ec0c9863d021600cc3868b3e80672b040668b2f15aa089c0c9832309823144a3b92fd0fd200cc03b428195820334597819304f60d1c11385470d3e40f459386d3163a3464222427b879e09ec13e822684f7283c0668b2f0a66089c57781b109de42d45938b1d0a9609ec97a834f06ea1f6c41b856e84f7089c5078ac1019a2cbc56a8aef09de42d45938b1d12f612ac35886d30362)) (q (ReplayFast.packedGroup 6 0x3cbc350916b27f207e4a7a8f7d28c6023406c8f7505d63c7c26e8f610e8e2342003c6a100c6017403081650096001c07b81671eb23cbc97a933924da38bc196802301be18bc1354167a83a03dc02581650d42059c0d086b325ea0cb42184167800e012c334933901ef001c025816500be017403080f7034a06ac7978f250cd23ab207bc04b000e059418e86b30d423cbc8d491cb06ba008c34a856500ba018c0308f59014a11fc23d85a901ee27ba003c16500ba018c0b380611eb2095c12d8f2f000e04d40258c8682cf012c0e9825b278a4ef4886804b02cd074e02581650342086c0e993c5277a44340b3c1671335086e196941d0d421acc21841d3a9e6358447f845881ef0e741168f4e809705941a6805b00be0174030854103a604f4025818d1e5e05fc792825704a637e465880f70852456a0e9c34d0d42074c886870d042e251a0e9c54102ca0d3425a86a10d661c3460e957915ee0684aab94e5247505961a686a100be018c03081650e1a074c10d8541128e55e41488217124e400c88690c3283a0af480292ad1ffe038c223826912a9086e0e9870d02ca0d34350805f00c6018410d82dd0a8e520cabc8291283e400a16ed10d00be018418082dd1312256c443891c85bb017c03186d305ba1d9a180c05f00c2260c4ab888712290b7634d882505ba4efc48842dd904e1f24412869b25264efc4aa421b83a61c3402f806312ba275c4e689231d0e4a4c10b87c7290620943b389ae83a7016c35081650e1a086c1a6807d00f60a0c02f806300c23f9c0e989d7139a27947438666843701ec03e834d0a824d1c10d942f0522158419e8369014d074e02d834d00fa01ec141870d0d42017c0318061283e400c14886f3290614940e942839f86096c182833d06d601ca0e9c69b00be018c0308fe7283e3a7443e928b22fe26cc3b389ce82d72544949890a82cb1c340b2416780be018c03089f313a61904333416582ca05ac0b8834d0d42089c379829102ce074c4158283289640f425b843683a7125c0318061205e429c10b856b13bd059e0b384eb0505059e148816703a60a0e886821683a7136485a93c482cf018c03090a8803b018c030801d069a33140b3829103a642a41a6828283a74eb416e4167a75a15140b381a12aae074caab93071eae1c4c02e806128da4f1421a8f551eb6161c1fb84f112e225ba16ec025283d059e1a681670507139c180416782ce01740318f7a82cf0d342a2805f00ba059c0bf82830afa3cc2141d3ad05ba54d414142dd886a4c3c25d8dfe85070d341804167869a4eb40b3813d28da10d4a9a830082cf4eb40b381d38a32438a0b3d2d525e246a200ec1031716059c00e81cf09e21c4c0e9841b023645220e9c6ef16d60eaa0b3c01d135a13c40b3841b13b1059e662834713de151438986a100be017403082c90b0e550c0e9817302ce3c94797904f1d123ccc79185d108ea3cb200ec01d124d036e5138908803b13d406d8cc5042e0a0c16e832513d60174030921f0f3a32748bb801d266224da00ec05d00c2487c3ce88410a5625dc00e88d2864b23ac64e852b11ed0a0e27a80db198a085c3898d95065e0c9494987c50f1e18f4030805d0506487c1e2432592ae14d44aa40db8e26017403083471b2a0cbc06d895712a60c9435a86c912ba17c41e087a2865f017c03188f111ce4a4c3e388250ece009447b4325868e254c4ac805f00ba27bc1f883dd1eee05bc80d40db80be018443d820501b5040e08183d513ed0c06662821705bb26dc29a899a84f34d8c3b342638ece20747b6410393be040c13189f684df50f422842699fae4a4a131c98f00b60c7c27b84ef04c624744de8977134a0efc4ad92930f86203c959898884c7263c27784f704d2016c18f898f09ee13bc11488270f924a4c1df826284d308a4410880f1232243448a84ab26ca248a131c2291042203c4ab8953094e4d944ae422980be018c3b391111341088e29985311145040e4ef89f7124e040c10b85311335040e35087111f6e22fc13e853300be0174111815f02061dba111c0e9136d040e4079177119a0c3c33e84cb127104064b3802512d1004e009810101aa17fc081853107cd040e00981330f9e088c05786a301ba151c113834d206603bc70a8fb1279a040c06a85ff020219141d88fbd0c964fbc69886bb10da21dc41f87c10fba537c0ff82291ae64c6c66f42298202004c3e78223015e1a8c06e8547044e0d3481980ef1c2a3ec49e6810301aa17fc9f786bb10da20fc36785930d6e2292111c53d179a0404009853101aa17fc1f341018a7a2e8406e80af0a8e1a8c00987cf069a089c81980ef1c2a4f347d8810302020352081c10310564de4a79410384b6192c19786f70c6d040606e87cf015e0d348198547020201f407e8411271210940c18cb1085a15847d1410181ba004c05781330f9e0d3481980ef1c2a3ec49e6864b1cea08a431986390c9e091408083e30206088c6898f3d195d088e3e7864b1ad5040e3298d54820335346858f3d194d03be34784b9096a12dc26b91d7082200a2057c013221a02bc70881031b0e0cfc6e740af802602bc080801301aa02bc077910d0f9e037429e85ff0e620f043608679094e4b0c43688770c7a20fc3e087dd0b8607fc6598ddd174206341a6931b1a2d02be0818ca5222e21b46528c25015e) (q (ReplayFast.packedGroup 6 0x2434982f30d220c3c0e48dae82071eb4437881f061a4cbc33e80f71336001c34c864525ca250207bc05f00c6264406d89cc803b007407b898282031b6c28740f7803a03dc031805f103e1d9c3e0876d011a01744c4891125263db44aa818d114503de4f5879b0032017403088eb243e148c462401d803a27aa06fc05d00c24caa00ec86f0ff2001c322801d015e001c34c802525ca269206dc52b0a1d0236003801900970dbc01b4041a22e252a00cc01912d90076031805d0c8a417200cc007026627aa003c10312da001c0208904800f001c081806e800f001c1028926800f0b6c02589f7000e017c02e806104fe1e743d091770ee21e3406d81ad011a3db40418313128a24e4071801d0a06006206dc78f0fb24882046c04b05b60174030827f0f421dc43c6879922fe27dc003805f00c606b46318713004a247406f876702be03dc48a408385ea017403082db040a1e7a020c00700c6020c06d808d020222bc459889311561a7c2a591110956208441391770f924a4c44d889711464cbc89781ff008222ea080c9f7011a036c04181030202042c4e489670f1a06c43b7876b0ee245dc8f687db2526256c4a088cd06ea038c1a784ef25ea321c4ec91610401042e081896d01b627dc4ef852d00be018c3c681b10ed61dc48bf87db26e21432080c05f00c6017448e890b18c624640d884ab0375023606d8083000e040c02f806300ba023448e890b1126318c48a84a7036206ea046c08d01b6020c0818101134a38444b18229103a1e32080c05f00ba3db4080876f128245dc99e410180be018c02e8262811b1a7c06d910d0106001c02f8063115e229c3698767104220948bb808d10c9037e48e852d1125036e06d8083000e4a5a06dc9f70e1a1acc04186a1000e016c02f806300ba085c06f854309ce3e146a4854901b6209c28688af123a256c94982690f8e038c3b8815d035a006206dc21701be27dc38686a10a863e1404180070206017c3b987c902d6040494980da8203017c02e889b02ba057c0d680f681bf017c03180df0ede1dac8bb917f0202020c00388af123a269407488cd1281037e00380df117d04063b3850f0956268206fc9b700be017406f40f781c6006206fcf6d124d020e04189f7000e040c0128893121605946314083810627dc003810300be017406f81010e1a042c0b38951068a03dc4b18f6d01d2206a0b3c0df021627dc0b2c78d03621dcc3b8883b0fb603661ba834f01b1042e4fb80250202037c02f805d02161ecc3b88f6d1c224eec4ed815e82170094466933d27763842080c025128a27dc38680df01061a842998217020214fc7c289308203037c081893312721e34074876f101e414449e40df810627dc003889b004a1c341a288b301ee037c44b40f7a89a088c10b40df800e009445989f70106226c34f806300ba229c8868217114622ac06f84f7113e4acc1dd848704dd037e00388a3020627dc386806301be099c1278fe7089e035206fc88d00c601844f781f5258a088445d825b20ed020e041804a811b225c99788ab094a30c42d988b6810727dc0468083004a318c9dd82688107023402f805d004a318c0418e10811b023402f805d0f1a4dfc3b591ed2526242206ccd6f25e9023627d89f7000e040c02f805d02022274299890b25261f1c3b88f6d02be4eec4b14083909e4a4a025c007117d007638989de8033150c9e084e92a7a491c2c491350b160d64797400793ee040c00e804b13a60064386800700be018c369808d0a4e085c08580df0d3e03644728937010624e206fc6d300be018c4718911122a192413c40d980321c34003808d0a4e085c08586d301b223c44c18649032e233a06cc69f0e1a023429386d300be018c3b38821104a45dc432890527a21924465408d80be018c47e894518c626342958217021638443b3882122ee4f4446b40838c924b62025c019027a001c0678a67068e1a8402d86b30e1a251c3148217221a12d42a88ede8033001c02d805f00c21acc3868019283a012c04192f52672023480382a324823f840d0805f00c2430c802856913bd0236318821c8107012c00c80070e1a1acc350808d01063ab406f806100be3ff40d086250c5a05cc13980d91fc1037e850945881b33fe41b8896c8107012c0038019011a020c38081ab283a1acc2b28541075e0904350869500c2017c804830729fe3fcc95d89ef08ea174480040838032001c025808d0e020904030805f2012068406c86350dde085c88685bf0546020a06cc05f00c216942d689ef08ea40042e88e011fe50236a0e870d0d661a8410e86311d5a06ac28a93f880970064a7292f524da068c1b640198e1a001c350804b01b200640b7817103461bcc10b910d21462e3a00cc0d9000e012c38686b30d42017c0318061200608748b593f90596006404693391dfa085c8868083096a4582046c06300be0184801800701b245ac0fc8e891fee36a4807901f13de1c3435986a100be018c04686c72032173c81040d9800e012c38686b30d42017c03180611d5a036480190151d12087445491191f663fdc0f6817304e63fbc7f2900b046a0dc446440d9a5ea001c025870d0d4205bc0b8835d0de6085c5c7910c80971c3435986a100c601740308f591e5e087402592f51d5a0d7488c8fb32511012e38686b300ba018c0308f59043a) (ReplayFast.packedGroup 6 0x44347f387fc842f15041a7813300ba47e40e894bf01c6531c69a408f8b7200249c6808f03fe04969c9864319d1045e099805d1b7a00946318c2d0a62107c2dc8bb31895031602e81331b7a009434c871103920d2c2a0806102564c943268afb257e443438386dd069e1f240478dc717d1023e6de86990dba1f242dc9415266a31fa030c5410a3a13fc28f84bb08f210ca02ec13300ba071c0478b3480bb0d0c1b1948502664c8406293eb0ac615842a487110e0a085c01292e7218a25344fd81ad03ae049408b819f0b72017485a82d102ce443484d84a100c1085e0628af484071ab47b242018f5a1b548db9356807300e42e685cb212107e624e8e79056e088464a81b1147d07de35c835f0d7621ac3db886d0f5a46dc0fb8c111c822b7c8c48c7883ef31ec57091891a55043e0fb854b021d07de7208bf7156e54b45f141efa7a244fc91041db8da61f320e9c347076d072610a800883770e64335867723b1001e00387268343001c38e4091800e02420cdc0070e3106462c1829b212505ce2ae88ac82e30f0c1048645062219ec33e85c5254e080a0b7d153091905ae94783e082cf182c054860c82cb2be40afc3bd0b190576323906a828b068c0d292f482831acc3aa855f05d21b1c0c8410f97ca315c55c952d17f1042e8fb9030818f031c72a410982a601da063cc5b00de336459380c71bb901be0378c5b1cbe035408489ad09e2395c72a8595164e082466c82f529ce272a084ce551c9a316c0848571021613ac4ec85f1021e2c9a085c1091cb618fc2b88c5b221a13dc4ec85f108be2c9a084ce4d18b6042c72b8595021213ac4ec85f1164e0824076810f83263772076c6d701d9042e3868607076904267168e570b2a382427b89d90be23c1c6ee4103a4320afa037c06f02663952037cc5b29ce3954a34806e8203316c5e2947d1ca903f604b809918b103de34694a528e61adc1b187110cc21c2474d8f5e81eb13cc0b4400b86c6002c32a40db868a27ea054c4f7131d02362839544810f1a7c35b86b31cf21a9434486810d1a1a2c03b8cf71c92088417a8087064207dc16781f3232e454c0549319045e5574ab390b9014202943848023004e552c69c8e7b278604241f98317201a427c2cd8fd321821ee426d8326810f1acc67b82f50d6e39e403b82210d4a021c1a783170f721eb40cd408786921acc35b8e7919ee01dc724805b1cbe1b4c255813f1ced016e02f87110d02009404380c5011a036c02d837f0caa14fc35983410d66388c54986b301d203d471b9345066d03d63598e4901d2261c8288c852572205202dc05f024e016c2b0871108e203dc29f808701b61acc062805f004a048408d8e6f06824adc7dd405b810e017c35b805b0e2203d207bc08700be1adc02d87110d16037c07ac0e502420e32072c71105ca0b9c33080a70ac61c2206fc56129321c2206dc6b700b61c44340868b218a15045e182e52af24b9c2b0832a818b00340ff80c4819b1a6433884df0daa2fea062c6b3068204cc97e8cea810f021c00681ff0d660d0401292fd16c232cca328670811f33ac9358bd0811b1acc38886810d1614948868a650de632dc70a8d8b2189021e35b86b31cf231cc5ec80fb19ee4f443d88843233a39da041c29518c5017e02f87110d6e102c1c586b30c1650dc04690c880bf1c441c581cd00be009438886b7081600041c4838b0d66021c73c82b719da2b5c5f88cd10bee0824041944d0c1650b48304087804a03140d687110d6e04cc0308cc9159e339c5f48a392706467c2fd82a50a9232f4384904907220b1c880405f8e220e2c0ed87110d6e102c02f8ce30876399a030ce611656088466e405f8d6e1acc388840b0002017c03081330a921c241c58389018a06b402d81c51bb616e43058087011b043c8744087a86e182c8648cd518a23322030ce790f7e0adc2a5806081072fc46618063039a091a031c61b0625017e388838b0d6e102c02f406199a207dc58f405f8e221adc030813300c6017c71c406380c204cc38880630d6e017c728406380c204cc0d687110d6e314402f8e6080c31acc35b87111cf2017e35986b7286e182c02f90eb051e453a02fc6b30d6e50dc30590eb0df60ab202ec7111afe0a24053405ba95e1262020c3630e1247dc15f401da7ee4dec93d4019828e051400b830880170d8c1a5871103de096c9328d6100f60cf40d28dda800f002c4638007019a002e0468019000e00744368c5d13de002c8a581c7120a020c4a5400b92be249c03080191296444c3e19177000e1cd400e886d0d561aec3dc92f90472021c005808f008222d499887808083018400380191296007443686ab0d761cd43dc92f90472236200ec01d0082001a00ec9270f824a4c4af801d103e1eb43cd805f00c6017403080e50206016c0ff8313061a038c33e903d01b6037c14281011311036e02f806311d6036c47b405b82060394003801d10de207c3d6879b0d32017403080090a8e4bac02d80f7243e23acab588f680b70d1c046805b207a04f453380fd01ea500ca64802882070394003886f0ff21e6c34c806300ba01841d889eb243e23ac32292e508aa23dc298802511f9039604687ad003a001c1a2864b00b603940c6944d001207fc9c4830d05e63f0c44281410dee3262072c019000e007443b87dd0f5a023408181ff01ca))))) (q (q (q (ReplayFast.packedGroup 6 0x2e6207fc6bf10da20344378a1501fe20a43698dd91c4e01ba07fc6bf10da203407f85bb0fed03fe1068b9325862e5c5cc8b570b6a1294369862281fb19c497e8158803b020c07b86b3230200944c580791cee286400e40f7800a00da03cc083004a1acc35b80791cf237dc6228cc31c36016c58c40a38a8a089a03cc0830e1e00943598e0b0d4a1a0400280370d7e21b443787ad00f232f461e8e031b8a4cbc07b92e480f3001435286bf10da00dc041870f004a1adc34080dd0146151411380d514c217fc03c8fc71f06057c259407980f22eb2051c0830e1e001401b80dd0a8a1a041138a610d66009470586a507ea028c03786bb0da621b443786bd0f5a4b947c184a902b103de0ff8a610316089c00440a38d6e1acc52540838106028c0578e188147020c0e38083015e03dc04186a50d7e21ac3db886d0f5a443496880eb0d6602bc05186b71c7a39542708e7119d61e549978d3517923cf4101844304224be207bc0051af5028e25386a50d7e21b4406881f099239940e386d30d4a4c2471e8deb087e444204fc051057d017e344868d00bd024e028919081071acc029834080bf221437e878680a7014c3598e7680a7014c3598b3f0d661adc73c805b00be12940f386451b99017e3598e4880b704fc36b81e680a71acc67b405180a20484a05405186c601441a1805a80a30d8c1a181d7039a0144090805e80a30d8ca5783430e224fac3829275033d0126091898e80871b4c4fa40399cf2155c24b861100720142020c65904be2a240da40058e22024c00281c106ce04cc990848f01460284020804308d2012400681170d7e21b440f804700a653ec2a4955a80a71c441a5838b056a198407b8c19013d011e261803d03e1001623480930696010c3888047000a192c029836501061a2495f86fd0c6614149f191d108da4b9c00d807b2a7245c2041c00500a60d8c1b2864b008e024c021817b09ae4a540e692e7014e003408b858500f60762002c5b9008e120c020809300860734006811703fe03fc1a783631c5e3c44002910d0d4a1adc35d808310d645b40fb87b7021d0016049804701fe0d8c0e6800d01fa040c376800481ff1c440e6847101fe36e2081c36502f6470461a91f8800b024c3888117008646a4023804118c20012023c093039a011c02980930696010c38880fd1b720e2c97381250092003408b87f502050496383847f0e09040e34689f1013f046c0bc40538126010c388864b00a603f46dc92e70cb2097c38281fb0e11014e0e68092808f024c0e68363069e010409980930696010c38880fd00a6011c04f93210d7e21b440f81c706ae34c41248d32813f02641138ddb0d021a0c09240478126011c03e80fd00a6010c376809f022e040a092c70308ee06d204fc0930a8e1ba409980fd00a6011c03e8043001a130c10c8437024a4c8435f809f10d9049637e84be813f07fc7f385b90126151c3748525026601041b18043264212fc04186ff038e120422183d91a5234cc6888f8f013e348a081c4d702c50126149800c808f024c07e805306c60d94099834b0086040c2a3812502f2045c0b4837d001a130c0ff8047009207c42dc84371a0e32b49c98c2c82d31bb49c282a90a0e4704023816384be00a2092c04306c638bc08bd15d0019040e1a58177282503f61a58067003e005403284c702fd014e04992e723f201ec049834b0e220e3c08d8053001a54e40c1404181260d2c0218711111e07542348103008247742ae92e7057e2e441c64041812611a4081816903aa223c02187110af2010407e81170e0e05eca2041178126223c23481690af2040c021871103aa0104480807d0a8a1a040c8800c820707542a2809501460e0c07a849a8127024c08b80430012085426b80550431024e00485b9012607fc099816a812711a4388834306c627ec02181250d6e36ec0498d930206069419e87f500110496388834306c627ec02181d0822f058c0218117024a0d24388836313f607460e8868d1fd2529400487f502060e020e8c71124ea4a6a0b5c6c110da1eb407281c682c7010c0998a75022e1ae42fa800903fe28bc062940c824b04cc06a86b911222f440e382f51c7a469c03b41178d6e4fd43888117117a1c142d391b10011045e021813314ea045a049d3b31afe0d8c6dd94af0126385a08bc0430ca604cc2aa85b91fce0e84004405da5ce0b9c2af94408087010c02e802502664c8400481ff271a1a6435f80c510da19c41008bfa81cb46dc97e8c7e8087010c2b18561039a039423480ff82d64b9a072c711008607342a0834b0ac201746dc838f01fe47e4234811b297d037e8fc870480c353940be80e325f6071a021c06101be039408b846903a202543e5834b0c964b9c03d85070085045e07287cb0e2247e4a2087090d162f0c6ed40e5885a0ae488e40df8e220184abf800900ba07fc0128133271a4bdc066c0cd018b0f5c97e808f846632b2030c133004a045c047812b2092018488685b9001207fc9c98ce9147232f43218318811f045c02e80c5026636f42dc8025011e1a2c34086a50d6e1aec43680df00124e340ff81250d79037e3e080250e2215043e5806119363edc31e8d35266a110c1a7910d01be039495681631b71023e08b805d018a04cc01287110e0e4b741a7808f04361f2c10b421b9b7a16e401282890722) (ReplayFast.packedGroup 6 0x1a400f8065128649fa006c0270062087c02085f10d061b9c0f990130c6a01bc006809505aa1a8435186971c920d044488e231cf6082435882f5094a1b442cb823d0f161f8204ac6a11cee003601891af001a0102037c6a101f500c6018804102ce009a018c041004e1a0c34086eb0062030420781dd0bdd00c603786e90d0231dc013840f012a0614020837d0062009c088841b083a046c003ce911d463bfc75f8ee71de63a3418a80b30576117400340958d46014c05d86a1012a39da05dc04106fa009c34086df0bba1c1204ac0410d061a0435085ef012a21541738e8a812b01041be80270be21a04351910d0dbe1a84a7e81252302033473e812e80df1a0436f80fc8083010416186a10dd61b9c09892672739010682a82c70d021a0c01386a10c16103c2f740318d021b7c0189217014a1002018c387004e00ae20e8edc804f0304015802701fe037c04a86830d021b7c37380c50062039406c80408063031434186e700624b9c0c2836f0d021b7c8fc94790e0e3bac11881a503520322013c0ff01be02541fa86830d021bac36f802b018a3bdc136806f25ce02ec0e285c90bd6218c0f9802703c23b248fc87070ac63bac0d284391d3e3bec125839707c901be06f80c505ca025403782310cba4aa2037c0df018a0b9404a8ef70dd21a0c34086df0d4217ac7618e790ba2343c0928c7725363c3c38082b702f63a92015c0950d4250dc954865d0d4250dc34080ff01be00ac89386a31c460fd434386eb0dbe4b9c0e2932723f24e7c383856300de34e40d281290202046ca2440958dce02543508103085650da081c40d1e11037e3518052812b1a8c0298103012a1a0417c40958206025401582e507ea1ba434086870dd61b7c35086a3014e071405d80df224e388c9939441273e06942b18d3900de04a4080811b02f904063508a9281bf029c0c2836f0d021b7c8fc94410e0a3bac0d481a5044a032674a8e9f1d860b8c15d835a81771a0436f875301bd00ae34186810d4248fc92482ed018a00aca1b40958d42025404c80c901760b9c06688551d5e3a0c9838101087a3aaa081c0c101fd04063508df481ff1ca490d86810dbe029c07ec2c517d9039634186e72761036634186810d0e1a1421685e8819b4a3c9738214818b1a8443440af85d2331ca9b408f8b921102042cc4918c501e6325826680c7387c03180d5078231bc88680790c0628342678ad280f30f04547810918dd018e02980791cda387c0298c6f0bc6391c59e806280f302a470f807900a639ea03cca8f18de01e406a83c1099e33ca03ccfdd00f2014c8c080790dae31bc78688191cd602140d887d51066036203ccc6f0d36443403c87b10f6a45dc42186dd1b0a19cc1e185c104122c1a03ccc6f00f203a41aa407998de2334189820915a5017e9c9808f0375014e02f8053221a03746db407386065322029c00500a60664033c34701ee011e325818d04b6018402382a680c30d1c032807b00fa0a0c09c813500e5014e041834d00be02bc99080f70c960314030813b0a82413402f80af000a007435f886d0f5a014c2178067290e039406681ff054e01e403d807d1bb600a45e19211125d0336057910d01990396325813b0e1618d4450868f036e2f0c8f240678c9604ec2a0863104aa09643858b6d06da068c0ce8da080a703dc3258541209a001428f8c9b026e1a3c91d86330c72376c122805301ca03f497d406180be02bc0628541221a152499086bf10da21d43d68837020215bc0d68083069a018408780ff0dea03142a080f700ce040a087c0f70c96020a081d1050de5019e02f80af018a150400293210d7e21b43d68875106e44342a481010ade06b4033824500a64bec07194bf010503fe00e805f015e03142a0800526421afc43687ad10ea20dc8868549020215bc0d680670546025c07b80ff0e0a091437086e500a6018407292fb1dfa03f60ff80e30e79019e02f80af018a001499086bf10ea20dc886854910da04042b781ad0ac2158c2a080f701fa03fc6ed806700ca01ac8ac9457296903f603480fd014d04066318d31173e110a07fc05f015e031499086bf10ea20dc43687ad0a92150407b910d0ade06b4041834d0c96018431b40fd815e4c8435f886d221a091412a8053142a110c69a40c580be02bc07b910d145e03f42f880c52746295c97b40c580be02bc0028d7b00be02bc062886d222e33aa062c0fd0be2020c02f80f70c9603143eb886f222e295c98f40c5815e031207ec08300be02bc517800501ee192c17f86c110da21dc3ee8d7b018b023c3e0834d018a07fc98d8d3480f30d347cc81bd29b5017e002801d00be01e41a6928301fe1c3c2a280f7044e078c35c80fd0c1246e207ec0fd01ed03fe07b800503c61ae42fa80fd8c9615140128c77014a196c12a8bce80f301e407e8025020103f6012951100dd01e636980790a5203f40e38a1525e6333c9d58bba81fb4c8450a93a280f337f43548e19004a01e424a81c70c0a4eac5d840798d321aec03c886c810700140cc4079907e298403c88390da619cc701806f287e370203ccf8316be3f1c553405f81ba00942808db680a7302c5f48f3d17f50076359834100a60074041870f0d4a1a0403c805f0146037400481ff1e264a6203cc05300f2020c01286b31c161a9450a80fd01fe2d7c29a8529041a)) (q (ReplayFast.packedGroup 6 0x1394004930d0a25017e0ff805e811b241c815808c8167020c07b864b0026007c2d2800500a61adc329842b22962d6ca7e82fb080a43541cf40ab896a12dc347864b097a03ba009c0130c8a014c0e3946902b5012e81e80c68027004c0998d5680270374121804b0c960d340268012812f4a3c12e40898a36031a03ad049018d01c632290f0805f195c1fc80f5005e01be0158194805f03d41fc83cd0e2e195c0ea856704da0d2c0a6836f21f6184c81d80890eee1ce4483911b1ee602ac038802f022a419a034c4ed19ea0352022c3632959008e0118c268067193402640318d3e21f2016c4a70a5e1422010c06129e5006627a8021003210544ec402180320f342a1801910f21c4c1f6401b96a603a45d8401980de27642f88879131e025c01286b30e26159c00c840f120e046caa981210eba19b48228ead26724ecc18d8069008a008400d836900620cb41ff9273177e3c6c5098f9d202e284c05a90571e863fb4812904b005a0b7a00cc8790242276400c841b01861c4ca1285770ca2126a00cc06f0066006423280d4806721e404b82c90a8615141748549004a01d45b580c7142a046c78d812b0166544c01940b38bca12c40fe401985921bc42a282e9004a01d42ae809716d621e40a086b30236015c78d88ad0166006203ac0971426025c5b5806f0ace119403a40b5942e02d47a34075942601d205aca13142e37b452e8a031492050c5114075a0ca3d24834906d08ba01d204bc09700df13d443c89d9004a1acc090803d1f9e0b242a1806f0431025e04b80c1012e0a5c27a898f05dd025e3598493012e0a7c05a80b7017613d46a440bb804a157c0b940b7812e02d438984f50db1025e04b85451435025e27a849313b22e242af855d016e025c50d80bb0c1a106c5c540bb935a126c5c540b78ec6029c05e82c8816b1bb470740b3835600940a3836906f5028e01280c6800f001c05140b1800e3bd204ac007044d0246003846e80df001c25f4069800e1e12033c0072af101760038510809b001c1b04045800e5402020c0070de500de9e880768063001c822829d0752176c19889348057014c00f80dd01f2007c00980dd000a00dc2a284e92a4a1dfc0e78403127e4a0c60b891b0d1e20ac0228d8102fa18e467e82e904c20d7200fc0051af633ac00280370c2a035400686ab029a007c01583510d7e3cf417e8f7f10da21ac43b804d03121f043db87dd278e4be41b980d3055e07a412680b10f221e4c8f991cf0eb6063c083809107b63cda015c01f000a003469a806717a1007e0028536802b137486b4011803a502a006c007006e0034a1d85f100a61adc329945b28f2004437086ed0c9655fc3828009190211ec1b591ad03d63a149cd80e1230a0cc426c83792a01004600685f1006e10aca1d400d841e071a003c6a10022001c00690fb1e110036a498007800e004400686830d021bac35086e7002a103c1a0860b02c217bcaa38eb103e6081410482a117a1005600886a11e1250dc003800d1d9e3c2434186810bce551c758823b02c1004600a8011000e4aa43508127286e3b8a00ac41d292500460088007001a1a0c37586a10d461b9c2068f691e76411406a8633024e226401b8a411da5004600386df0d021c0a003c01100ba04440938041000e106c20784151de600ac7488eff1dde3c14065814a800f001c00881271e11001e008800700ba049caa380df0be2007c2048014803f17c400880070242551c02e86830d021a8401894370bd611f400f8041001a1b9c00382150dd600f410c850700d2286a020c01102360484020805c80d3001c01e8011043207b437381210dd6085408d86e902fa003428380b722ba4a3c34386850a3601a405382d313e101a600886eb02361ba434086df1b321c1a00fc011000e048437386eb042a00f410c811b0dd200342838a1b02fa0174aa386810d0617ac2038685024e02dc261930729ca288469682d6800f0044093801f01be01bc13b80e300ba004400686eb0d421b9c7588f090836103c20a8eff1de63bbc42a82a9054202dc0908111059a3a8c74881890196052c782874d000e177c7df401f81be003437586a10dce17c40348eb1002a007c42a406980ba037c20386a100d23ac2037c02b002101a677785bb1ced005675f8f090d061a043508ef30bd60052015c1270055017600686eb0dce52442568011024e3ac406f86a110a9010602b80110222049c00686eb0dbe1a8461b949b078d00ae08d8e8c802300440158edd081a3b8c0068ecd0d061a04350943700ee17ac11d95471d4d004600886a10d4613e476e40118d46010476d801101aa01741fe83fb1da6222c76a405d80221a848b94011802200ac7714011801a3b340208edb0ace1a8402e840d08263b5476980110002551c75385bb01be39da02ec00d1d9a01044a486e90dbe1a842c88587017e067c1688001047203ea020c04108323b72020c6a1016900c637486df24bd009e1a0848b00ed007e0f982a0802b173c73c400d804e00348f7800d0d061a0400a803127b2006c8a040158082005400686810d4248d43078ef7003e47dc239849f2436017491f4041801a1a84020860f0bea3c240938ee2808300c400686830d02179c95480c100b2006c87b4031801a524a013c00d0d4243ea00fc0d50d463c041fb83cd1de100360068015802a) (q (ReplayFast.packedGroup 6 0x1dc019c1e702b60422013c10121f6009a017c01d068e00cc098815b032900a60148261114218e423c9562804f184c24b8027042a41ba006c01d068e0134067802f027a05a403980410072011c0c2805100d600346588da080a30d1c9b49520808f05a409e83470316062437c9358807305ac0bd8188805f007407e801d068e0134017910d0da600e2022c01d026100e6002801f0682040c9c3400d83a600a437c800c806f0074009402f803a004c00e80fd003e0d1c026801d019e00bc1a0869f016a076c8bb80368063165434f86d310fa007c06880d8805f0d1c8198547027a00240c480730b7e05ec6d1402b824a043200ec045005e3c44015801d0a92001402385970c7e1b441a0869b025604f405e8039018600c42118bc0805f0114015801d005e011c1a0800500ca01440b94065868e40cc1b4836b017e029a022c02f005600742a4836b06d20014023863f0da21a6c1a380a5027a05a40b9803b02fe06b4658898501bd00ee0329454805700bc00e836b06d20014023863f0da20d041a3855d00564a0c053803b0a8a0474a5f403b8a8a1be492b859080571574051857d038608dc07080e501c6119a00ec03b0e1e00740e782b0803b00ec387801d0e06193c2a283472506352405880a3005e0da400280470b2e18540e78e8f2a3e03bc078806f079a11cc0d3815f005604ac199811f0416024486590d11faa1374061403b808e0d1c02280a5027a05a4063818b001a05ac035803b09990296002910d0da21a6c31f8865102603fc7cb8052808b001402385970c7e0d0434d8045022d01462cb863f0d36011606c8039817a1b442558039084620a48968c310a9602ca01cc0c90d623eb2017c0470c2a0d1c0528711005e124404f805110c600e49f59265003a0a3472540398e22024c04f8051008e18540178491243a00e49738135008a046c6cd4039824a11fc23d868b0d6e007401c854701e5029690e8005008e18fc1a380a5048a094c0c0828d051601340cd81290a9206a40ce812b027a20b40ac80cc833b0d1c0528181051a013490e824504a60a2c0cd81290352443400280470b2e18fc34d81a3033a40720d1c169034506a60238341000a0d1c2a381b5027a068e0b984c083370294122825303020a341a3804d243a0014023863f0c2a0d0434686b70676042409e81a3033504a638381290e1506060528253048a48740238341000a0d1c0d4819b027a05a419d869305e61a3406381890e0a05cc0bb84210dc2029c3b4807b10a20aa40c091770615066e122800503361c2438781b4833700140cd8245036a1c3c2af855d0386189c60b41b5817a06ae2cb863f0da21a6c414928b084606d20cdc5970c7e1b4434d801d033603bc385870f0a9202f4414912f036906a60528245000a011c2cb863f0da20d04327862110a206a4095813d036a06ac10541b5819213f406141a982520014023863f0b2e0294122864f0c4221448bb8253243a0d041a3833b05e61a3409281a902d2010414892ec835318fc2cb82450d364a3429280bd0082070c148945682530014023863f0b2e0294122864f0d360d1c371870f0dea06a419d86930252031a0d4c70f000a011c31f85970d3604f4094c0bd2519029600280470b2e18fc1a3833d067204ac09a813d0d261a3405281a90dc204a20d4c7070e0a04942a4864f16fa20b40669525021902961a383390d1a0cf409e812b000a011c2cb80a50dc21c1c38285490c9e06a2052c347009a0ce4346833d027a04d482a80a5058e04343854047868e011c05b41ab895603620d4cb7d0181068e32780bd0d3e187c05b418b827a05a40c5419f870a02720cec42301810656002800f00ee04240ca84630681066e00e87048333066c39b4195832a06641ea810e8333038c88d802f16d50656071953d226e3be20c8c0b522220362044c1670111063e004816709a502f6293852b017904fe09f8da481ab180c06a414789f6051a0c6c4fb2351031e28e80c68317147c06341898a42031a0c2c42d018d04de09b80c682f710bc06341778ac6031a0b9c561018d04f609e80c682d712ec06341698a82031a0b3c53f018d057e377815e82c71abc8c440038006116a0b0c6d30889057e376827080bb01742fc415b8ca61adc03f41598a5631f20a5c0c10a7202ea0a1c1b103dd050606a83bd08d504fe1de80d48277084c3f68881142504e651c8a0b04422a1a099c5f7056504a61a28394822f45940634005800a39da08ac00503f100e60028038810f00140434111800a16aa087c0050e9104260028e78820f00145554103800a2d42080c0050aad03fe0028a1881fb00143de400f800a003a07dc00507d103de002954a81eb001495740ef800a0eca072c005133d0386002894e81bf00144f140dd800a27e206cc0051c91034e0028d82819b00146e640c9800a32d2062c0051745030e0028dd4818300146fa40bd800a379a05dc005152502de0028e7a816b001473740b3800a339204ec0051a71020e0028b0a80bf001451f4053800a388a015c5450e1e0d1c015836b06d2308a015d2650e1253ec1cd4025800a460200fc00519ed004e0028bd8801b04ec0634009896a031a002c0830012014c00280f7069a02741e5802a8013007c002800d038e02cc03b801319ce4e0c00485fb00bd007e02981c901ee004c0128543003e) (ReplayFast.packedGroup 6 0x29b42528019221a005c65f937d22d2018c408880b108626c450f805d147a0ee45464027803e29c2012c003003e009400c8a82804b000c00b8019001600446988e11221a03a495e87b31026132c2528e34803f073400f4023879a2bcc867401f8006004c1a58715071e40ac001834b0e2a0e3c00f82e700260e2c4c7811d120e016400e818302da0cd4140401f80061c541a5838b071e0b148d5401d920e333200bc0030152000c1ea8c63063e002c1e680171892125c8674017801605947ae40138152000a007c97518dd002e13e80028013000c4ec800310f2002420a800a801b416c001400b800600240068a15131e1b8c12781670da6151c2928a1b00aa046c09084d5122e002c0508231028a003c78d8a12801f08542f88155004a41ac516400b80061b0c004800d0dc6093c2f8898f0006151c0b384b927fa1a4c3478a1505d61b4c2a185250de21b8c353800f1e4e002ca04834f00260aac09d87ed0d3e0f3c2e98ea0802708540aa812f0049003e91d802b244a0432006c0030012151c37886ed131e286c02b844b052e0bba004c0030012151c37886ed131e286c04682c0801300242a18e65001a151c0078543092e2f440018077020a263c17582db217d003e03b8a63186632cc0a18ba0801b000c2a18497131e35d46ab8003131e0bac08283c5217d002600185f102ce1b4c2a385430a4a263c10a849700122d140068b7918c635440a08c8e801b000c4c7906d020a355a004c497142a085434d800d0012284c835808520d9003650a8c63042641aa004c00311020d3c97a85491069001e00c8002800b443429480a28007002400180c10682014c17b8007016e01dc13a8004800f03640048053094a0d0400186d5001e001c7d580ba800f003c00380091c160364001800d0e220d04009809502d2014c36a80c10a9600b2009c0070ace00ca004c0d9001a1c440098f63002e03e40258547069607340be813700124cec7258eed05e243141b2801d000e159c013401d801200ec41581730111005e009854701f200341a581cd02fa52e47b18e4b0e22001c0018323002e01f414c90c51b32428c0c6933b0045005e2a380f9069607340be812b0ace1f44276804c8027004c25580070a96000c1a0869f001e500405d401380060d040a5800d0e220c8c0b3800900260d240338017001a1c441a4800500ce02dc2cb800305ee1a7c36a800f10522a14104808321f604fa00bc00902ce13b40c784d1079200dc02340138026000c36a814b001e0d0434f8017105245dc6c48106802f0d0434f80030296001c36a800f105245dc00b80c51b12020a00bc14b24d21fec2b3928501c6063c02584ed0762040422b400d800e159c00186d5001e03041a081110d3e20a4407800d00a60364a708004801b003400385670682000c088800f0daa0bdc8c580e30d3e063c00b854909da04044334017801a001c2b383410006044400786d506461a7c43e91ed00ea04ac07b9334801b001c2b383410006044400786d505ee462c071869f10fa45fc06080d9032245d421180bb016e00e401980f502c1001e06c80c1016a028c29583410d3e000c36a800f22ae001c00983410006362403b4007816a028c255870f00060d0417b869f01821b540068007016e00142118597002e48043d887ab109a45fc3968bb9253e1a942294017816a003400b80c0801b02d405184ab018214ac00183410d3e037400780bb025a4a14071810f09d2491c2a1868b1a921524021400b896e445401486ef00e5000e001809d018201dc017800b001e0d0400686d30da2028c01980b6801b004c34f8205050e052c0cb805e80170b5404f80fa8007002c04e80b706820074006809f05ca000c043931280070d0400e8093013e0b9c1b1800302961adc020807f1d1606940bb94ad048a06ac002400d816e003400e834102961b440078044801b003405b80e3003a0d040a5869f0da2003c4328825106e030400f80bb016a034c034818f0846064200fc0e3003a052c0518423000a4a2c122854309d2491c52c86932639003605b800f003a0d04368801e8017002c04e864b001a0d048a581090296003c01880048017028c325809d001a0d148a5825b02de50dc305800b0642000408a903710ae02e2005c64b252a002a026c1011061011e0c49459018d007e0a5801f021e5112022d445003d00de06b81491be64382012c2eb078a04e482040178146038c0e785450a56005c05b8025008e108c49f877f2a4a100c0be806d09460ec409584551106143a00bc0e3039e1514017801700a624fc3bf9525080613a40be80ab06ba36040574017805e14ac0e78545008a129c028806500d6005c3728037025601341d183a724f501360e780e302f201b424181b9000900de253852b0a1615242c584f3006d005e07181cf0a8a060c0be812b0a16152402686e1107a162c84984f3002e026c0c6406b869a192c026405180a2019631e80fd069a0132028c69d008a44aa023c02f018202dc012805301c614d434e8045013a21f4060917f109250d4095954f0026176400240458da6028a019c131022203f40098077040a00140cf8033003d010638887030cba510201cc54700a615142a381690182382c01c80b50da600b201cc54502d202d42a580d8806f0e9c88f402f808a00dc1a0802f003a033c0028647003e)))) (q (q (ReplayFast.packedGroup 5 0x1760938000806f00dc00040338066000200fc01f00010166090800080af05a404a40558ce6013a01dc001002e002420a90d8801b015400640399fce025450a4019820a00ba000c0190076000401c80770032005c708910d18c6338c73280591c69000603b80570072006400b910d092e00040828dd3196637ac0428dcb00b332fc429946680af00ec00c40398072006202ad513095d014ea198fb10012136408d801880070a5c001400b8016025a028c10b0005013e0768002809b000c0058078809725ec00140498016486a023c6a70005011663380028087276400140419d5a000a01dc4f7000500e627a8002806f1b1400140358e1a000a019c6c3000500c60058d62805f002c6ab402d80162942015c00b1af500a60058d7c804f181c00140258016324a011c00b05d5007e3638002803b002c5bf401b801635d200ac00b1a010006001935f002a000404c92608003000c00d8001009e005400c84ef07a6130c10a90cf07d609b486b8393022604744838123007a3f647d48f67206a0864065803507be07840cc401b800600540f5822b238e17f200ad05f0036000c005801909ea13bc089811d120e048c7ec8fa9206a032c155801d2a16008c0ab801f29ca411400a90e4803f433c7b390dd1a0e022c23091028037417c00c826d003642bc4838f67015a0a7c08e81231f5240d47a0873f03e61cac00082af05c1006e00d89071ecd006e136800b0032044c08e812320aa48447ec8fa9206a0b144cb8580803321e4001401789de000a009c00b181900466608c430016000c17a80070022358c70881b11f2617c470c807703de1e9c10480630f5e0d3c1a892f51a423dbc5d840118016001c7088d630362330403b8e190016000c6b18c4303de2ec417a820901aa1ebc479834f06a2018c97a8f6f1a41002e001831f0006263c08e8003003e08540098011004e268c00c817520be005c00580e92546006a008c025020a005c013800b1b9603a40088d17004a261c6e9401f804a00a40098105003d00a64ce800300320d24359871515ea0d9c01480491966295403b92e7011e507417c817309c637ba014c02b002e002c00881e5005244244e8402b8016372a014c017004e002c0748dca803f00ac01480030d660d240058017004e03a44dc8af506ce330400c8011003e1c5452a807725ce023ca0e82f9206a3874271814f02e6051c808402b800600641a48027001600444d1801f0e2a00ac52a838b06ce05d481a90e1202205440408f668057000c00c898f02323ea200cc0031346006420b898e8053012400140278006268c2f8800b0022007c0138a470daa004c54580030016) (ReplayFast.packedGroup 4 0x1a7c01c8169084e129c07580e700120b641b881630f721eec406885f106e3e5c2ce859f089206842a6856c80133f9c7a9826d1bd6088400b801f03be41f469a804900a2096c0308009089a3d4201ec001006a005c019801f221a172434f8ceb05ea1abc1108047233640b41a781bf039601043838ddb0a923f9c194403b80023862008c001006a005c2f8814d002200340748077006e004c67586af04424cf413d87b1069e0d4442580410c9e121473980db1a6900de03b8013001a005c2f8803700760884411802a8077004c675403797a2004e006801300ee000410485f7000e443469b81868027000403b85f7002616540028017003e0034104804f0075004e00680770b2a17dc104805f00b6088410485f705ea131411f400d801a01da007c60d002d0036634800f004608540098207001a005a007c001000e443400b800f004e011c02180370be225d4637864b04ca2fbc63683d7150204cc36986d51d7a193c02b8bff0b1e383412d803d1141010e87980011885003e00081650002005c30685f1000e0134886800e807f009c00b403b9a3e543200dc02f0c8a00aa00bc05d00850006000804a80133e0484a82512155000600f80090076000400b8c8b09b1006600c801a802f005c0048001007e014c26c405fa9d64cba000c11b0001)) (q (ReplayFast.packedGroup 3 0x460008e1e801700045d840098006002400b8027005100260008035005600c40068cbf0012005c00d802f0be2007c03b80590a6a08240a9817117ae01c401680e3002a211c2a28025068e1ed42c887a52662060c24d807b0039002600083cd005600c465f80170032125c0224003802600ac003801100262a2c0098e65006a01dc01b80130b92005c00f80030da61b5436880571a6633a40fa82211d81000e0008035002e00cc00f80370016004c70c910d0022003403b85c90d3e00f46758221008e00249c386dd1b9207fc3998d3502c600841a78371056a000c83e4009800200d46f586af05ea27a40d981af221a) (q (ReplayFast.packedGroup 2 0x4e00b8077001a17c4a86804d142900460038005002e007c00984971cca37ac1d3810521e90026007801700ee007c0068009001629a4026863b00463b42005c6730412013a002c00f001a00ec00b85f1003e01dc1048055000e00542ea820902ba0044026800a80030004002401580024432009c0010799) (ReplayFast.packedGroup 1 0x803f000600347388007002e17c400f80770016399c0c98dee8003003c00b80770be200140068001001200440098fe72a19)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31908 : (runProg 6 (evenMask 217) (s31908,get4 s31908 0) p31908).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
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
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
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
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6487 := (m.poolC false [20, 51] [60] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6595 := (m.poolC false [30, 51] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6667 := (m.poolC false [36, 51] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6711 := (m.poolC false [51, 54] [60] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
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
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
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
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h56 h64 h68 h76 h84 h90 h91 h102 h107 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s31908 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,Z7336,(R u1 Z3 1)⟩,⟨Z869,(R Z4908 u84 84),Z869,Z869⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5340 u90 90),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨Z2681,Z5761,Z2681,Z2681⟩⟩,⟨⟨(R Z295 u102 102),Z3875,(R Z7589 u28 28),(R Z295 u102 102)⟩,⟨(R Z1098 u30 30),Z5038,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R Z5427 u91 91),Z2024,Z2024⟩,⟨(R u121 Z2949 121),Z5947,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z509,(R Z4232 u114 114),(R Z7828 u44 44),Z509⟩,⟨(R u57 Z1251 57),(R (R Z5140 u84 84) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2302,(R (R Z5518 u56 56) u120 120),Z2302,Z2302⟩,⟨(R u127 Z3257 127),Z6682,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z703,(R (R Z4504 u56 56) u120 120),Z703,Z703⟩,⟨Z1640,(R Z5247 u102 102),Z1640,Z1640⟩,⟨Z2489,Z5648,Z2489,Z2489⟩,⟨Z3498,(R Z7027 u44 44),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,Z7386,(R u65 Z30 65)⟩,⟨Z926,(R Z4939 u90 90),Z926,Z926⟩,⟨Z1871,(R (R (R Z5360 u56 56) u90 90) u120 120),Z1871,Z1871⟩,⟨Z2741,Z5784,Z2741,Z2741⟩⟩,⟨⟨(R u71 Z330 71),Z4076,(R Z7646 u28 28),(R u71 Z330 71)⟩,⟨Z1124,(R Z5065 u84 84),Z1124,Z1124⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5450 u91 91),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6305,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u76 (R u68 Z589 68) 76),(R Z4288 u90 90),(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z5165 u84 84),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨(R Z2346 u125 125),(R (R Z5548 u56 56) u120 120),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,Z6918,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z742 71),(R Z4555 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R (R (R Z5265 u56 56) u102 102) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2524 57),(R Z5681 u114 114),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3533,(R Z7097 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3778,Z7490,(R u65 Z66 65)⟩,⟨(R (R Z995 u4 4) u28 28),(R Z4968 u102 102),(R (R Z995 u4 4) u28 28),(R (R Z995 u4 4) u28 28)⟩,⟨Z1931,(R Z5378 u90 90),Z1931,Z1931⟩,⟨(R u62 Z2780 62),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4112 u56 56) u120 120),(R Z7734 u28 28),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2136,(R (R (R Z5470 u56 56) u91 91) u120 120),Z2136,Z2136⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z6435 u44 44),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z644,(R Z4339 u91 91),Z644,Z644⟩,⟨(R Z1499 u125 125),(R (R Z5193 u90 90) u91 91),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2384 126),Z5590,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3380,Z6950,Z3380,Z3380⟩⟩,⟨⟨Z787,(R Z4596 u107 107),Z787,Z787⟩,⟨Z1726,(R Z5286 u114 114),Z1726,Z1726⟩,⟨Z2582,(R Z5709 u102 102),Z2582,Z2582⟩,⟨Z3591,Z7182,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R Z7529 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z5008 u102 102),Z1067,Z1067⟩,⟨(R u7 Z1987 7),(R Z5399 u90 90),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2874 u120 120),(R Z5838 u114 114),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨Z436,(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7756 u28 28),Z436⟩,⟨(R Z1205 u56 56),(R Z5107 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2210 u44 44),(R Z5490 u91 91),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u126 Z3201 126),(R Z6559 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4412 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1582,(R Z5217 u91 91),Z1582,Z1582⟩,⟨(R u127 Z2441 127),Z5613,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3441,Z6986,Z3441,Z3441⟩⟩,⟨⟨Z811,(R (R Z4664 u56 56) u120 120),Z811,Z811⟩,⟨Z1777,(R (R Z5317 u90 90) u91 91),Z1777,Z1777⟩,⟨Z2647,(R (R Z5732 u102 102) u114 114),Z2647,Z2647⟩,⟨Z3627,Z7295,Z3627,Z3627⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3703,Z7342,(R u1 Z12 1)⟩,⟨Z879,(R Z4914 u84 84),Z879,Z879⟩,⟨(R u68 Z1851 68),(R Z5344 u90 90),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R (R Z2713 u114 114) u120 120),(R (R Z5765 u56 56) u120 120),(R (R Z2713 u114 114) u120 120),(R (R Z2713 u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z304 7),Z3879,(R (R Z7593 u28 28) u44 44),(R u7 Z304 7)⟩,⟨Z1103,(R Z5043 u114 114),Z1103,Z1103⟩,⟨Z2045,(R (R Z5432 u91 91) u102 102),Z2045,Z2045⟩,⟨(R u121 Z2955 121),Z6079,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),(R (R Z4255 u90 90) u91 91),(R Z7838 u44 44),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,⟨Z1296,(R (R (R (R Z5145 u56 56) u84 84) u102 102) u120 120),Z1296,Z1296⟩,⟨Z2316,(R Z5532 u102 102),Z2316,Z2316⟩,⟨(R u127 (R Z3261 u125 125) 127),(R Z6694 u44 44),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4523 u102 102),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1654,Z5251,Z1654,Z1654⟩,⟨Z2502,(R (R Z5657 u102 102) u114 114),Z2502,Z2502⟩,⟨Z3509,Z7055,Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3742,(R Z7413 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z943,(R (R Z4946 u90 90) u114 114),Z943,Z943⟩,⟨Z1908,(R (R Z5365 u90 90) u102 102),Z1908,Z1908⟩,⟨Z2751,(R Z5791 u107 107),Z2751,Z2751⟩⟩,⟨⟨Z334,Z4084,(R Z7674 u44 44),Z334⟩,⟨Z1128,(R (R (R Z5070 u56 56) u84 84) u120 120),Z1128,Z1128⟩,⟨(R u57 Z2091 57),(R (R Z5456 u91 91) u102 102),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3021 57),(R Z6363 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z4304 u56 56) u90 90) u120 120),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R Z1469 u30 30),(R Z5170 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u62 Z2354 62),(R Z5560 u114 114),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3325,(R Z6922 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u71 Z749 71),Z4563,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),Z5270,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z5688,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3550,(R Z7132 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,Z7503,(R u65 Z70 65)⟩,⟨Z1032,(R Z4980 u102 102),Z1032,Z1032⟩,⟨Z1936,(R (R Z5383 u90 90) u107 107),Z1936,Z1936⟩,⟨(R u62 Z2792 62),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4139 u84 84),(R Z7739 u28 28),(R u71 Z370 71)⟩,⟨(R u71 Z1167 71),(R (R (R Z5091 u84 84) u91 91) u102 102),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2157 u44 44),(R (R (R Z5475 u91 91) u107 107) u114 114),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3118,Z6486,Z3118,Z3118⟩⟩,⟨⟨Z650,(R Z4356 u91 91),Z650,Z650⟩,⟨(R u126 Z1541 126),(R Z5198 u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2401,(R (R Z5595 u56 56) u120 120),Z2401,Z2401⟩,⟨Z3386,(R Z6955 u44 44),Z3386,Z3386⟩⟩,⟨⟨Z794,Z4623,Z794,Z794⟩,⟨Z1740,(R Z5292 u114 114),Z1740,Z1740⟩,⟨Z2613,(R Z5713 u102 102),Z2613,Z2613⟩,⟨Z3596,(R Z7217 u28 28),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3854,(R Z7548 u44 44),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,Z5016,Z1074,Z1074⟩,⟨(R u7 Z1995 7),(R (R (R (R Z5405 u56 56) u90 90) u114 114) u120 120),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2936 57),Z5845,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z459,Z4208,(R (R Z7764 u28 28) u44 44),Z459⟩,⟨(R Z1229 u84 84),(R Z5117 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2281 76),(R (R Z5495 u91 91) u114 114),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z3205 126),(R Z6587 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z682,Z4443,Z682,Z682⟩,⟨(R u127 Z1594 127),(R Z5224 u102 102),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2463,(R (R (R Z5622 u56 56) u107 107) u120 120),Z2463,Z2463⟩,⟨Z3447,(R Z6998 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z4681 u56 56) u114 114) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1797,(R (R (R Z5321 u90 90) u91 91) u114 114),Z1797,Z1797⟩,⟨Z2662,(R (R Z5739 u102 102) u114 114),Z2662,Z2662⟩,⟨Z3647,Z7308,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3712,(R Z7357 u28 28),(R u1 Z17 1)⟩,⟨Z887,(R Z4919 u84 84),Z887,Z887⟩,⟨(R u68 Z1857 68),(R (R Z5352 u90 90) u102 102),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R (R Z2717 u84 84) u120 120),(R (R Z5771 u56 56) u120 120),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z317 7),Z4056,Z7613,(R u7 Z317 7)⟩,⟨Z1112,Z5052,Z1112,Z1112⟩,⟨(R Z2055 u56 56),(R (R Z5437 u91 91) u114 114),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2962 121),(R Z6218 u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R (R Z4271 u90 90) u102 102),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,⟨(R Z1312 u28 28),(R Z5150 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2323,(R (R Z5536 u102 102) u114 114),Z2323,Z2323⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6711,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4531 u102 102) u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1659,(R (R Z5255 u56 56) u120 120),Z1659,Z1659⟩,⟨Z2506,(R Z5661 u102 102),Z2506,Z2506⟩,⟨Z3521,(R Z7064 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3758,Z7438,(R u1 Z42 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z4956 u91 91),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R Z1919 u102 102),(R (R Z5369 u90 90) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2761,(R (R Z5796 u107 107) u114 114),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z342 7),Z4092,(R Z7694 u28 28),(R u7 Z342 7)⟩,⟨(R u7 Z1137 7),(R (R Z5075 u84 84) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2102 57),(R (R Z5460 u91 91) u102 102),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3034 57),(R Z6386 u44 44),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z621,(R Z4315 u91 91),Z621,Z621⟩,⟨Z1484,(R Z5176 u84 84),Z1484,Z1484⟩,⟨(R u62 Z2362 62),(R (R Z5569 u56 56) u120 120),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3337,(R Z6928 u44 44),Z3337,Z3337⟩⟩,⟨⟨Z774,(R Z4568 u114 114),Z774,Z774⟩,⟨Z1712,(R (R Z5274 u56 56) u120 120),Z1712,Z1712⟩,⟨Z2566,(R Z5693 u114 114),Z2566,Z2566⟩,⟨Z3568,(R Z7159 u44 44),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3805,Z7509,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R (R Z4988 u56 56) u120 120),Z1049,Z1049⟩,⟨Z1946,(R (R Z5388 u90 90) u107 107),Z1946,Z1946⟩,⟨(R Z2851 u63 63),(R Z5823 u114 114),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4155 u84 84) u107 107),(R Z7745 u28 28),(R u1 Z396 1)⟩,⟨(R u71 Z1174 71),(R (R Z5097 u84 84) u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,(R (R Z5479 u91 91) u107 107),Z2183,Z2183⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6519 u44 44),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z654,Z4371,Z654,Z654⟩,⟨Z1554,(R Z5204 u90 90),Z1554,Z1554⟩,⟨Z2412,(R Z5601 u102 102),Z2412,Z2412⟩,⟨Z3415,(R Z6967 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z798,Z4636,Z798,Z798⟩,⟨(R (R Z1761 u102 102) u114 114),(R (R (R Z5300 u56 56) u114 114) u120 120),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2632,(R (R Z5721 u102 102) u107 107),Z2632,Z2632⟩,⟨Z3613,Z7242,Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z268,Z3861,(R Z7562 u44 44),Z268⟩,⟨Z1079,(R (R (R Z5026 u56 56) u107 107) u120 120),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5413 u90 90),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z2941 57),(R (R (R Z5854 u56 56) u114 114) u120 120),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z467 76),Z4215,(R Z7783 u44 44),(R u76 Z467 76)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5125 u84 84),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2285,(R Z5501 u91 91),Z2285,Z2285⟩,⟨(R u126 Z3209 126),Z6622,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z687,Z4475,Z687,Z687⟩,⟨Z1614,(R Z5236 u102 102),Z1614,Z1614⟩,⟨(R Z2478 u64 64),(R Z5632 u114 114),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3456,(R Z7012 u44 44),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4700 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z5325 u90 90) u91 91),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2666,(R (R (R Z5747 u56 56) u102 102) u120 120),Z2666,Z2666⟩,⟨Z3661,Z7318,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3719,Z7377,(R u65 Z22 65)⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4929,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1862 68),(R Z5356 u90 90),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2725,(R (R (R Z5776 u56 56) u114 114) u120 120),Z2725,Z2725⟩⟩,⟨⟨(R u71 Z322 71),(R Z4064 u91 91),Z7626,(R u71 Z322 71)⟩,⟨Z1118,(R Z5060 u84 84),Z1118,Z1118⟩,⟨(R Z2078 u102 102),(R (R Z5445 u91 91) u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6245,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4279 u90 90) u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R Z1364 u28 28),(R Z5155 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z5543,Z2336,Z2336⟩,⟨Z3317,Z6895,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z725 7),(R Z4540 u102 102),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1672 1),(R Z5260 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2516 57),(R (R Z5669 u56 56) u120 120),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3527,Z7076,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3763,Z7455,(R u68 (R u65 Z62 65) 68)⟩,⟨Z977,(R (R Z4960 u91 91) u114 114),Z977,Z977⟩,⟨Z1923,(R Z5374 u90 90),Z1923,Z1923⟩,⟨(R Z2770 u125 125),(R (R Z5802 u107 107) u114 114),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4100 u114 114),(R Z7719 u44 44),(R u71 Z362 71)⟩,⟨(R u7 Z1145 7),(R (R Z5080 u84 84) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2119 121),(R Z5465 u91 91),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3071,(R Z6410 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z631,(R Z4331 u91 91),Z631,Z631⟩,⟨(R Z1495 u125 125),(R (R (R Z5184 u56 56) u84 84) u120 120),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2368 62),(R (R Z5584 u56 56) u120 120),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3373,Z6937,Z3373,Z3373⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z4580 u56 56) u120 120),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1720,(R Z5281 u107 107),Z1720,Z1720⟩,⟨Z2573,(R (R Z5699 u56 56) u120 120),Z2573,Z2573⟩,⟨Z3574,(R Z7163 u44 44),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z3824,Z7517,(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1056,(R (R Z4999 u56 56) u120 120),Z1056,Z1056⟩,⟨Z1977,(R Z5393 u90 90),Z1977,Z1977⟩,⟨(R u127 Z2865 127),Z5830,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4167 u84 84) u114 114),(R Z7752 u28 28),(R u65 Z424 65)⟩,⟨Z1187,(R Z5102 u84 84),Z1187,Z1187⟩,⟨Z2188,(R (R (R Z5485 u56 56) u91 91) u120 120),Z2188,Z2188⟩,⟨(R u62 Z3182 62),(R Z6546 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z665,(R Z4387 u107 107),Z665,Z665⟩,⟨(R Z1577 u63 63),(R Z5212 u91 91),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R u127 Z2430 127),(R Z5608 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3425,Z6976,Z3425,Z3425⟩⟩,⟨⟨(R u76 Z802 76),(R Z4652 u114 114),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1765,(R (R Z5310 u56 56) u120 120),Z1765,Z1765⟩,⟨Z2640,(R (R Z5726 u102 102) u114 114),Z2640,Z2640⟩,⟨Z3617,(R Z7252 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z284,Z3866,(R Z7578 u28 28),Z284⟩,⟨Z1088,Z5032,Z1088,Z1088⟩,⟨(R u71 Z2019 71),(R (R Z5422 u91 91) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z2945 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4224,(R Z7819 u44 44),(R u76 Z479 76)⟩,⟨(R u57 Z1244 57),(R (R Z5132 u84 84) u114 114),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2289 u107 107),(R Z5510 u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨(R u127 Z3247 127),Z6647,(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z699,Z4488,Z699,Z699⟩,⟨Z1633,Z5240,Z1633,Z1633⟩,⟨Z2485,(R Z5639 u114 114),Z2485,Z2485⟩,⟨Z3471,Z7022,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4724 u56 56) u120 120),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1821,(R Z5332 u90 90),Z1821,Z1821⟩,⟨Z2674,(R Z5754 u107 107),Z2674,Z2674⟩,⟨Z3672,Z7332,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,Z7337,(R u1 Z5 1)⟩,⟨Z873,(R (R Z4910 u84 84) u102 102),Z873,Z873⟩,⟨Z1846,(R (R Z5341 u90 90) u102 102),Z1846,Z1846⟩,⟨Z2682,(R Z5762 u114 114),Z2682,Z2682⟩⟩,⟨⟨(R Z296 u102 102),Z3876,(R Z7590 u28 28),(R Z296 u102 102)⟩,⟨(R Z1100 u30 30),(R (R Z5039 u56 56) u120 120),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R (R (R Z5428 u56 56) u91 91) u120 120),Z2030,Z2030⟩,⟨(R u121 Z2951 121),Z6046,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z512,Z4240,(R Z7833 u44 44),Z512⟩,⟨(R u121 Z1279 121),(R (R Z5141 u84 84) u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2306,(R Z5521 u102 102),Z2306,Z2306⟩,⟨(R u127 (R Z3258 u125 125) 127),Z6683,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨Z704,(R Z4515 u102 102),Z704,Z704⟩,⟨Z1641,Z5248,Z1641,Z1641⟩,⟨Z2497,(R (R Z5650 u56 56) u120 120),Z2497,Z2497⟩,⟨Z3500,Z7037,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,Z7399,(R u65 Z31 65)⟩,⟨Z932,(R (R Z4941 u90 90) u102 102),Z932,Z932⟩,⟨Z1879,(R Z5361 u90 90),Z1879,Z1879⟩,⟨Z2744,(R (R Z5786 u56 56) u120 120),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z331 71),(R Z4079 u102 102),(R Z7649 u28 28),(R u71 Z331 71)⟩,⟨Z1125,(R Z5066 u84 84),Z1125,Z1125⟩,⟨Z2083,(R (R (R Z5451 u56 56) u91 91) u120 120),Z2083,Z2083⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6334 u44 44),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u76 (R u68 Z590 68) 76),(R (R Z4291 u90 90) u114 114),(R u76 (R u68 Z590 68) 76),(R u76 (R u68 Z590 68) 76)⟩,⟨Z1447,(R (R Z5166 u84 84) u114 114),Z1447,Z1447⟩,⟨(R Z2347 u125 125),(R (R Z5553 u107 107) u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3322,Z6919,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z745 71),(R Z4556 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R Z5266 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2525 57),Z5683,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3534,Z7101,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3780,(R Z7491 u28 28),(R u65 Z67 65)⟩,⟨(R (R Z996 u4 4) u28 28),Z4971,(R (R Z996 u4 4) u28 28),(R (R Z996 u4 4) u28 28)⟩,⟨Z1933,(R (R (R Z5379 u56 56) u90 90) u120 120),Z1933,Z1933⟩,⟨(R u62 Z2781 62),(R Z5809 u107 107),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),Z4116,(R Z7735 u28 28),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2141,(R Z5471 u91 91),Z2141,Z2141⟩,⟨Z3106,Z6442,Z3106,Z3106⟩⟩,⟨⟨Z646,(R Z4340 u91 91),Z646,Z646⟩,⟨(R u126 Z1530 126),(R Z5194 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2386 126),Z5591,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3382,Z6951,Z3382,Z3382⟩⟩,⟨⟨Z788,(R (R Z4600 u107 107) u114 114),Z788,Z788⟩,⟨Z1729,Z5288,Z1729,Z1729⟩,⟨Z2584,(R Z5710 u102 102),Z2584,Z2584⟩,⟨Z3593,Z7196,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3839,Z7537,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R (R Z5009 u56 56) u102 102) u120 120),Z1070,Z1070⟩,⟨(R u7 Z1990 7),(R (R (R Z5400 u56 56) u90 90) u120 120),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2933 57),(R Z5839 u114 114),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z440,(R Z4191 u90 90),(R Z7757 u28 28),Z440⟩,⟨(R Z1206 u56 56),(R (R Z5109 u84 84) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2212 u44 44),(R (R (R Z5491 u56 56) u91 91) u120 120),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3202 126),(R Z6562 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z679,Z4431,Z679,Z679⟩,⟨(R u127 Z1583 127),(R Z5218 u91 91),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u127 Z2443 127),(R (R Z5614 u56 56) u120 120),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3443,(R Z6993 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z814 1),Z4668,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1787,(R (R (R Z5318 u90 90) u91 91) u107 107),Z1787,Z1787⟩,⟨Z2658,(R Z5734 u102 102),Z2658,Z2658⟩,⟨Z3632,Z7298,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3707,Z7347,(R u1 Z13 1)⟩,⟨Z881,(R (R Z4915 u84 84) u114 114),Z881,Z881⟩,⟨Z1852,(R (R Z5346 u90 90) u114 114),Z1852,Z1852⟩,⟨(R (R (R Z2714 u84 84) u114 114) u120 120),Z5766,(R (R (R Z2714 u84 84) u114 114) u120 120),(R (R (R Z2714 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z305 7),Z3881,(R Z7594 u28 28),(R u7 Z305 7)⟩,⟨Z1105,(R (R (R Z5044 u56 56) u114 114) u120 120),Z1105,Z1105⟩,⟨Z2052,(R Z5433 u91 91),Z2052,Z2052⟩,⟨(R u121 Z2956 121),Z6095,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z4263 u90 90),(R Z7839 u44 44),(R u76 (R u68 Z574 68) 76)⟩,⟨(R (R Z1309 u28 28) u30 30),(R (R Z5146 u84 84) u102 102),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2318,(R (R Z5533 u102 102) u107 107),Z2318,Z2318⟩,⟨(R u127 (R Z3263 u125 125) 127),(R Z6695 u44 44),(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4524 u102 102),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1655,(R Z5252 u114 114),Z1655,Z1655⟩,⟨Z2503,(R Z5658 u102 102),Z2503,Z2503⟩,⟨Z3512,Z7056,Z3512,Z3512⟩⟩⟩,⟨⟨⟨Z35,Z3750,Z7417,Z35⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z4947 u90 90),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨Z1909,(R (R Z5366 u90 90) u102 102),Z1909,Z1909⟩,⟨Z2755,(R Z5792 u107 107),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z336 7),(R Z4087 u107 107),(R Z7678 u44 44),(R u7 Z336 7)⟩,⟨Z1129,(R Z5071 u84 84),Z1129,Z1129⟩,⟨(R u57 Z2095 57),(R (R Z5457 u91 91) u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3022 57),Z6378,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z599,(R Z4305 u90 90),Z599,Z599⟩,⟨(R Z1470 u30 30),(R (R Z5172 u84 84) u114 114),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u62 Z2356 62),Z5561,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,Z6923,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z751 71),Z4564,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),(R Z5271 u114 114),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z5689,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3563,Z7139,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3789,Z7504,(R u65 Z71 65)⟩,⟨Z1044,Z4983,Z1044,Z1044⟩,⟨Z1937,(R (R (R Z5384 u90 90) u107 107) u114 114),Z1937,Z1937⟩,⟨(R u126 Z2807 126),Z5819,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4147 u84 84) u102 102),(R Z7741 u28 28),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R (R Z5092 u84 84) u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2159 u44 44),(R (R Z5476 u91 91) u107 107),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3119,Z6487,Z3119,Z3119⟩⟩,⟨⟨Z651,(R (R (R Z4359 u56 56) u91 91) u120 120),Z651,Z651⟩,⟨(R u126 Z1542 126),(R (R Z5199 u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2402,(R Z5598 u102 102),Z2402,Z2402⟩,⟨Z3388,Z6957,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z795 76),(R Z4625 u114 114),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1753,Z5294,Z1753,Z1753⟩,⟨Z2619,(R (R (R Z5714 u56 56) u102 102) u120 120),Z2619,Z2619⟩,⟨Z3608,Z7221,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z3858,Z7555,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,Z5017,Z1075,Z1075⟩,⟨(R u7 Z1996 7),(R (R Z5406 u90 90) u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2938 57),(R (R Z5847 u56 56) u120 120),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z460,(R Z4211 u102 102),(R Z7766 u28 28),Z460⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5118 u84 84) u107 107),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2282,(R (R (R (R Z5496 u56 56) u91 91) u114 114) u120 120),Z2282,Z2282⟩,⟨(R u126 Z3206 126),Z6594,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,Z4444,Z683,Z683⟩,⟨(R u127 Z1595 127),(R Z5229 u114 114),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2469,(R Z5623 u107 107),Z2469,Z2469⟩,⟨Z3451,(R Z6999 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4683 u56 56) u114 114) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5322 u90 90) u91 91),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2663,(R (R (R (R Z5740 u56 56) u102 102) u114 114) u120 120),Z2663,Z2663⟩,⟨Z3651,Z7309,Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3713,(R Z7359 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4921 u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u68 Z1859 68),(R Z5353 u90 90),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2718 u84 84) u114 114) u120 120),Z5772,(R (R (R Z2718 u84 84) u114 114) u120 120),(R (R (R Z2718 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4059 u90 90),(R Z7619 u44 44),(R u71 Z318 71)⟩,⟨Z1114,(R (R Z5054 u56 56) u120 120),Z1114,Z1114⟩,⟨Z2061,(R (R (R Z5440 u56 56) u91 91) u120 120),Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z6219 u44 44),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 (R u68 Z581 68) 76),(R (R Z4272 u90 90) u102 102),(R u76 (R u68 Z581 68) 76),(R u76 (R u68 Z581 68) 76)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5151 u84 84) u114 114),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2325,(R Z5537 u102 102),Z2325,Z2325⟩,⟨(R u126 Z3302 126),Z6887,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4532 u102 102) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2507,(R Z5663 u107 107),Z2507,Z2507⟩,⟨Z3522,Z7068,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R Z7447 u28 28),(R u1 Z43 1)⟩,⟨(R (R Z969 u67 67) u91 91),(R (R Z4957 u91 91) u107 107),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R Z1920 u102 102),(R (R (R (R Z5370 u56 56) u90 90) u102 102) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2766 u125 125),(R Z5798 u107 107),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z4095,(R Z7695 u28 28),(R u7 Z343 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5077 u84 84) u90 90) u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2105,(R (R (R (R Z5461 u56 56) u91 91) u102 102) u120 120),Z2105,Z2105⟩,⟨(R u127 (R u121 Z3045 121) 127),Z6394,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z625,(R Z4319 u91 91),Z625,Z625⟩,⟨Z1485,(R (R Z5179 u84 84) u114 114),Z1485,Z1485⟩,⟨(R u62 Z2364 62),(R Z5573 u114 114),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3339,Z6931,Z3339,Z3339⟩⟩,⟨⟨Z778,Z4575,Z778,Z778⟩,⟨Z1713,Z5275,Z1713,Z1713⟩,⟨Z2567,(R Z5694 u114 114),Z2567,Z2567⟩,⟨Z3569,Z7160,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z178 68) 76),Z3806,(R Z7512 u28 28),(R u76 (R u68 Z178 68) 76)⟩,⟨Z1051,(R Z4991 u102 102),Z1051,Z1051⟩,⟨Z1948,(R Z5390 u90 90),Z1948,Z1948⟩,⟨(R u127 Z2862 127),(R Z5824 u114 114),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4159 u84 84),(R Z7746 u28 28),(R u1 Z398 1)⟩,⟨(R u71 Z1175 71),(R (R Z5098 u84 84) u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,(R Z5481 u91 91),Z2185,Z2185⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6538 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z656,Z4375,Z656,Z656⟩,⟨Z1558,(R (R (R Z5205 u56 56) u90 90) u120 120),Z1558,Z1558⟩,⟨(R Z2425 u63 63),(R (R Z5602 u102 102) u114 114),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3417,(R Z6972 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z799,(R (R Z4639 u56 56) u120 120),Z799,Z799⟩,⟨(R Z1762 u114 114),(R Z5301 u114 114),(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨Z2634,(R (R (R (R Z5722 u56 56) u102 102) u107 107) u120 120),Z2634,Z2634⟩,⟨Z3614,(R Z7248 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z269,Z3862,(R Z7568 u28 28),Z269⟩,⟨Z1082,(R Z5027 u107 107),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z2942 57),(R (R (R Z5857 u56 56) u114 114) u120 120),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u76 Z470 76),Z4216,(R Z7799 u44 44),(R u76 Z470 76)⟩,⟨Z1235,(R (R Z5127 u84 84) u102 102),Z1235,Z1235⟩,⟨(R u76 Z2286 76),(R (R (R Z5503 u56 56) u91 91) u120 120),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 (R Z3210 u125 125) 126),(R Z6638 u44 44),(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨Z692,Z4476,Z692,Z692⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5237,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z5633,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3458,Z7014,Z3458,Z3458⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4711 u56 56) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z5329 u90 90) u102 102),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2668,(R Z5748 u102 102),Z2668,Z2668⟩,⟨Z3663,Z7320,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3722,(R Z7379 u44 44),(R u65 Z23 65)⟩,⟨(R (R Z915 u90 90) u114 114),(R Z4931 u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u68 Z1863 68),(R (R Z5357 u90 90) u114 114),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2726,(R Z5777 u114 114),Z2726,Z2726⟩⟩,⟨⟨(R u71 Z324 71),Z4067,(R Z7628 u44 44),(R u71 Z324 71)⟩,⟨Z1119,(R (R Z5062 u84 84) u102 102),Z1119,Z1119⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5446 u91 91),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6269,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u76 (R u68 Z586 68) 76),(R Z4281 u90 90),(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,⟨(R Z1365 u28 28),(R (R (R Z5159 u84 84) u107 107) u114 114),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2342 u125 125),Z5544,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3318,(R Z6897 u44 44),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4543 u56 56) u102 102) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1678 1),(R Z5261 u102 102),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),Z5670,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3528,(R Z7078 u44 44),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3764,Z7466,(R u68 (R u65 Z63 65) 68)⟩,⟨Z983,(R Z4962 u91 91),Z983,Z983⟩,⟨Z1925,(R Z5375 u90 90),Z1925,Z1925⟩,⟨(R Z2771 u125 125),(R (R Z5803 u107 107) u114 114),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),Z4107,Z7720,(R u71 Z363 71)⟩,⟨(R u7 Z1146 7),(R (R Z5081 u84 84) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2126 121),(R Z5466 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z6411 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩⟩,⟨⟨Z632,(R Z4332 u91 91),Z632,Z632⟩,⟨(R Z1496 u125 125),(R (R (R Z5187 u56 56) u84 84) u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2370,(R Z5587 u102 102),Z2370,Z2370⟩,⟨Z3375,Z6940,Z3375,Z3375⟩⟩,⟨⟨Z782,Z4584,Z782,Z782⟩,⟨Z1723,(R (R (R Z5282 u56 56) u107 107) u120 120),Z1723,Z1723⟩,⟨Z2576,(R (R Z5702 u56 56) u120 120),Z2576,Z2576⟩,⟨Z3578,(R Z7167 u44 44),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z194,Z3830,(R Z7518 u44 44),Z194⟩,⟨Z1058,Z5000,Z1058,Z1058⟩,⟨(R u7 Z1981 7),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 Z2866 127),(R (R Z5832 u56 56) u120 120),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4176 u84 84),(R Z7753 u28 28),(R u65 Z428 65)⟩,⟨Z1193,(R (R Z5104 u84 84) u102 102),Z1193,Z1193⟩,⟨Z2204,(R Z5486 u91 91),Z2204,Z2204⟩,⟨(R u62 Z3191 62),(R Z6550 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z675 u30 30),Z4391,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1578 u63 63),(R (R Z5213 u91 91) u107 107),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2431,Z5609,Z2431,Z2431⟩,⟨Z3427,Z6977,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z803 76),Z4659,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1770,(R (R Z5313 u90 90) u91 91),Z1770,Z1770⟩,⟨Z2642,(R Z5728 u102 102),Z2642,Z2642⟩,⟨Z3618,(R Z7255 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z287,Z3868,Z7582,Z287⟩,⟨Z1089,(R (R Z5033 u56 56) u120 120),Z1089,Z1089⟩,⟨(R u71 Z2021 71),(R Z5423 u91 91),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z2946 57),(R (R Z5869 u56 56) u120 120),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z481 76),Z4225,(R Z7823 u44 44),(R u76 Z481 76)⟩,⟨(R u57 Z1245 57),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z5511,Z2295,Z2295⟩,⟨(R u127 Z3254 127),Z6666,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z700,(R Z4489 u114 114),Z700,Z700⟩,⟨Z1634,(R Z5241 u114 114),Z1634,Z1634⟩,⟨Z2486,(R (R (R Z5640 u56 56) u114 114) u120 120),Z2486,Z2486⟩,⟨Z3472,(R Z7023 u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u65 Z856 65),(R Z4904 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1824,(R (R Z5334 u90 90) u114 114),Z1824,Z1824⟩,⟨Z2675,(R Z5757 u107 107),Z2675,Z2675⟩,⟨Z3675,(R Z7333 u28 28),Z3675,Z3675⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,Z7338,(R u1 Z6 1)⟩,⟨Z875,(R Z4911 u84 84),Z875,Z875⟩,⟨Z1847,(R Z5342 u90 90),Z1847,Z1847⟩,⟨Z2686,Z5763,Z2686,Z2686⟩⟩,⟨⟨(R Z298 u102 102),Z3877,(R Z7591 u28 28),(R Z298 u102 102)⟩,⟨(R Z1101 u30 30),Z5040,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2032,(R Z5429 u91 91),Z2032,Z2032⟩,⟨(R u121 Z2952 121),Z6047,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4243 u56 56) u120 120),Z7834,(R Z514 u12 12)⟩,⟨(R u121 Z1280 121),(R (R (R Z5142 u84 84) u102 102) u114 114),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2310,Z5525,Z2310,Z2310⟩,⟨(R u127 (R Z3259 u125 125) 127),(R Z6690 u44 44),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨Z705,(R Z4516 u102 102),Z705,Z705⟩,⟨Z1643,(R Z5249 u107 107),Z1643,Z1643⟩,⟨Z2500,(R Z5655 u102 102),Z2500,Z2500⟩,⟨Z3501,Z7047,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,Z7403,(R u65 Z32 65)⟩,⟨Z938,(R Z4942 u90 90),Z938,Z938⟩,⟨Z1893,(R (R Z5363 u90 90) u102 102),Z1893,Z1893⟩,⟨Z2748,(R Z5789 u107 107),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z332 71),(R Z4080 u102 102),(R Z7650 u28 28),(R u71 Z332 71)⟩,⟨Z1126,(R Z5068 u84 84),Z1126,Z1126⟩,⟨(R u57 Z2086 57),(R (R Z5454 u91 91) u102 102),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3018,Z6342,Z3018,Z3018⟩⟩,⟨⟨(R u76 Z591 76),(R Z4300 u90 90),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1461,(R Z5168 u84 84),Z1461,Z1461⟩,⟨Z2348,(R (R (R Z5556 u56 56) u107 107) u120 120),Z2348,Z2348⟩,⟨Z3323,Z6920,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z746 71),Z4559,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5268 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),(R (R Z5684 u56 56) u120 120),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3545,Z7122,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3782,Z7495,(R u65 Z68 65)⟩,⟨Z1023,(R Z4973 u114 114),Z1023,Z1023⟩,⟨Z1934,(R Z5380 u90 90),Z1934,Z1934⟩,⟨(R u62 Z2789 62),(R (R (R Z5811 u56 56) u107 107) u120 120),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4127 u84 84) u90 90),(R Z7736 u28 28),(R u71 Z368 71)⟩,⟨(R u71 Z1163 71),(R (R Z5088 u84 84) u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2145,(R (R Z5473 u91 91) u107 107),Z2145,Z2145⟩,⟨Z3115,Z6443,Z3115,Z3115⟩⟩,⟨⟨Z647,(R Z4343 u91 91),Z647,Z647⟩,⟨(R u126 Z1535 126),(R Z5195 u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2390 126),(R Z5592 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3384,Z6953,Z3384,Z3384⟩⟩,⟨⟨(R u76 Z790 76),(R Z4604 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1732,(R (R Z5289 u56 56) u120 120),Z1732,Z1732⟩,⟨Z2585,(R (R Z5711 u102 102) u114 114),Z2585,Z2585⟩,⟨Z3594,Z7203,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R Z7542 u44 44),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5010 u102 102),Z1072,Z1072⟩,⟨(R u7 Z1992 7),(R Z5401 u90 90),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2934 57),(R (R (R Z5840 u56 56) u114 114) u120 120),(R u57 Z2934 57),(R u57 Z2934 57)⟩⟩,⟨⟨Z446,(R Z4195 u91 91),(R Z7760 u28 28),Z446⟩,⟨Z1210,(R Z5111 u84 84),Z1210,Z1210⟩,⟨Z2279,(R Z5492 u91 91),Z2279,Z2279⟩,⟨(R u126 Z3203 126),(R Z6563 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z680,(R Z4436 u107 107),Z680,Z680⟩,⟨(R u127 Z1588 127),(R (R (R Z5219 u56 56) u91 91) u120 120),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2449 u107 107),(R Z5618 u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3445,(R Z6995 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z817 1),(R Z4679 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1788,(R (R Z5319 u90 90) u91 91),Z1788,Z1788⟩,⟨Z2660,(R (R (R Z5735 u56 56) u102 102) u120 120),Z2660,Z2660⟩,⟨Z3635,Z7301,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,(R Z7353 u28 28),(R u1 Z14 1)⟩,⟨Z882,(R Z4917 u84 84),Z882,Z882⟩,⟨(R u68 Z1853 68),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R (R (R Z2715 u84 84) u114 114) u120 120),(R Z5768 u114 114),(R (R (R Z2715 u84 84) u114 114) u120 120),(R (R (R Z2715 u84 84) u114 114) u120 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4051 u84 84),(R Z7595 u28 28),(R u7 Z306 7)⟩,⟨Z1106,(R (R Z5048 u56 56) u120 120),Z1106,Z1106⟩,⟨(R Z2053 u56 56),(R (R Z5434 u91 91) u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2957 121),(R Z6154 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z4267 u90 90),(R Z7844 u44 44),(R u76 (R u68 Z577 68) 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5148 u84 84) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2319,(R Z5534 u102 102),Z2319,Z2319⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6702,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4527 u102 102),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1656,Z5253,Z1656,Z1656⟩,⟨Z2504,(R Z5659 u102 102),Z2504,Z2504⟩,⟨Z3517,Z7059,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3756,(R Z7419 u44 44),(R u1 Z40 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R (R Z4949 u56 56) u90 90) u120 120),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1911,(R (R (R Z5367 u90 90) u102 102) u114 114),Z1911,Z1911⟩,⟨Z2757,(R (R (R Z5793 u56 56) u107 107) u120 120),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z337 7),(R Z4088 u107 107),(R Z7691 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2097 57),(R (R (R Z5458 u91 91) u102 102) u114 114),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3032 57),Z6379,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z609,(R Z4307 u90 90),Z609,Z609⟩,⟨(R Z1472 u30 30),(R Z5174 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u62 Z2358 62),Z5562,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,Z6925,Z3327,Z3327⟩⟩,⟨⟨Z758,(R Z4565 u114 114),Z758,Z758⟩,⟨(R u65 Z1703 65),Z5272,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),(R (R Z5690 u56 56) u120 120),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3564,Z7146,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3801,Z7506,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1046,Z4984,Z1046,Z1046⟩,⟨Z1940,(R (R Z5386 u90 90) u107 107),Z1940,Z1940⟩,⟨(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R Z5820 u56 56) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120),(R (R (R Z2821 u102 102) u114 114) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4148 u84 84) u102 102),(R Z7742 u28 28),(R u1 Z392 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2161,(R (R Z5477 u91 91) u107 107),Z2161,Z2161⟩,⟨Z3120,(R Z6494 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z652,(R (R (R Z4360 u56 56) u91 91) u120 120),Z652,Z652⟩,⟨(R u126 Z1546 126),(R Z5200 u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2403,(R (R Z5599 u102 102) u107 107),Z2403,Z2403⟩,⟨Z3412,(R Z6961 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u76 Z796 76),(R Z4627 u114 114),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R Z1759 u102 102) u114 114),(R (R Z5295 u56 56) u120 120),(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨Z2620,(R Z5715 u102 102),Z2620,Z2620⟩,⟨Z3610,Z7225,Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z247,Z3859,(R Z7557 u44 44),Z247⟩,⟨Z1076,(R (R Z5018 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R (R (R Z5409 u56 56) u90 90) u120 120),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2939 57),Z5848,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4212 u102 102),(R Z7768 u28 28),(R Z461 u12 12)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5121 u84 84) u114 114),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2283 76),(R (R Z5497 u91 91) u114 114),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z3207 126),Z6595,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z685,(R (R Z4459 u56 56) u120 120),Z685,Z685⟩,⟨(R Z1600 u91 91),Z5231,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z5626 u114 114),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3452,Z7003,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4684 u56 56) u114 114) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1814 u67 67),(R (R Z5323 u90 90) u91 91),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2664,(R (R Z5741 u102 102) u114 114),Z2664,Z2664⟩,⟨Z3653,Z7312,Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3715,Z7364,(R u65 Z20 65)⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z4926 u102 102),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1860 68),(R (R Z5354 u90 90) u107 107),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2719,(R Z5774 u114 114),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z320 71),(R Z4060 u90 90),(R Z7623 u44 44),(R u71 Z320 71)⟩,⟨Z1115,(R (R Z5058 u84 84) u91 91),Z1115,Z1115⟩,⟨Z2074,(R Z5441 u91 91),Z2074,Z2074⟩,⟨(R (R u121 Z2964 121) u125 125),Z6226,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z4275 u90 90),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,⟨Z1358,(R Z5153 u84 84),Z1358,Z1358⟩,⟨Z2332,(R Z5538 u102 102),Z2332,Z2332⟩,⟨(R u126 Z3303 126),Z6889,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4537 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1666 1),(R Z5258 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2509 57),(R Z5666 u114 114),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3524,Z7070,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R Z7448 u28 28),(R u1 Z44 1)⟩,⟨Z971,(R Z4958 u91 91),Z971,Z971⟩,⟨(R Z1921 u102 102),(R (R Z5371 u90 90) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z2767 u125 125),(R (R (R Z5799 u56 56) u107 107) u120 120),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z4096,Z7712,(R u7 Z344 7)⟩,⟨(R u7 Z1141 7),(R (R Z5078 u84 84) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2115 121),(R (R Z5462 u91 91) u102 102),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3046 121),Z6395,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z628,(R Z4321 u91 91),Z628,Z628⟩,⟨Z1487,(R (R (R (R Z5180 u56 56) u84 84) u114 114) u120 120),Z1487,Z1487⟩,⟨(R u62 Z2365 62),(R (R (R Z5574 u56 56) u114 114) u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3341,Z6932,Z3341,Z3341⟩⟩,⟨⟨(R Z779 u12 12),Z4576,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1717,(R Z5278 u107 107),Z1717,Z1717⟩,⟨Z2570,(R (R (R Z5695 u56 56) u114 114) u120 120),Z2570,Z2570⟩,⟨Z3570,Z7161,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z182 68) 76),Z3820,Z7513,(R u76 (R u68 Z182 68) 76)⟩,⟨Z1053,(R Z4993 u107 107),Z1053,Z1053⟩,⟨Z1949,(R (R Z5391 u90 90) u114 114),Z1949,Z1949⟩,⟨Z2863,(R (R (R Z5825 u56 56) u114 114) u120 120),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z415 65),(R Z4160 u84 84),(R Z7748 u28 28),(R u65 Z415 65)⟩,⟨Z1182,(R (R (R (R Z5099 u56 56) u84 84) u91 91) u120 120),Z1182,Z1182⟩,⟨Z2186,(R (R Z5482 u91 91) u114 114),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6542 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z657,(R Z4379 u102 102),Z657,Z657⟩,⟨Z1559,(R Z5206 u90 90),Z1559,Z1559⟩,⟨(R Z2427 u63 63),(R Z5603 u102 102),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3422,Z6974,Z3422,Z3422⟩⟩,⟨⟨Z800,(R (R Z4640 u56 56) u120 120),Z800,Z800⟩,⟨(R (R Z1763 u102 102) u114 114),(R (R Z5307 u56 56) u120 120),(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2635,(R (R Z5723 u102 102) u107 107),Z2635,Z2635⟩,⟨Z3615,(R Z7249 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨Z270,Z3863,Z7572,Z270⟩,⟨Z1083,(R Z5030 u114 114),Z1083,Z1083⟩,⟨(R u71 Z2016 71),(R (R Z5420 u91 91) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z2943 57),(R Z5858 u114 114),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z473,(R Z4220 u107 107),(R Z7808 u44 44),Z473⟩,⟨(R u57 Z1239 57),(R Z5128 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u76 Z2287 76),(R Z5504 u91 91),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨(R u127 Z3245 127),(R Z6639 u44 44),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z693,(R Z4480 u107 107),Z693,Z693⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5238 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2481,(R (R Z5635 u56 56) u120 120),Z2481,Z2481⟩,⟨Z3469,Z7016,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4712 u56 56) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R Z5330 u90 90),Z1818,Z1818⟩,⟨Z2669,(R (R (R Z5750 u56 56) u102 102) u120 120),Z2669,Z2669⟩,⟨Z3665,(R Z7322 u28 28),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,Z7383,(R u65 Z28 65)⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4933,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R u68 Z1864 68),(R Z5358 u90 90),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2731,(R (R Z5780 u56 56) u120 120),Z2731,Z2731⟩⟩,⟨⟨(R u71 Z325 71),Z4071,Z7637,(R u71 Z325 71)⟩,⟨Z1121,(R Z5063 u84 84),Z1121,Z1121⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5447 u91 91),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6271,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 (R u68 Z587 68) 76),(R Z4283 u90 90),(R u76 (R u68 Z587 68) 76),(R u76 (R u68 Z587 68) 76)⟩,⟨Z1367,(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),Z1367,Z1367⟩,⟨(R Z2344 u125 125),(R Z5545 u114 114),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3319,Z6901,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z4544 u56 56) u102 102) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1680,(R (R Z5262 u102 102) u114 114),Z1680,Z1680⟩,⟨(R u57 Z2521 57),(R Z5676 u107 107),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3530,(R Z7091 u44 44),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3775,(R Z7475 u44 44),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z992 u28 28),(R (R (R Z4963 u56 56) u91 91) u120 120),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1928,(R (R Z5376 u90 90) u114 114),Z1928,Z1928⟩,⟨Z2772,(R (R (R (R Z5804 u56 56) u107 107) u114 114) u120 120),Z2772,Z2772⟩⟩,⟨⟨(R u71 Z364 71),Z4108,Z7722,(R u71 Z364 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5082 u84 84) u90 90) u114 114),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2128 121),(R (R Z5467 u91 91) u114 114),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3093 u28 28) u64 64),Z6419,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z635,(R (R Z4335 u91 91) u107 107),Z635,Z635⟩,⟨(R Z1497 u125 125),(R Z5188 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2377 126),Z5588,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3376,(R Z6942 u44 44),Z3376,Z3376⟩⟩,⟨⟨(R Z784 u12 12),(R Z4591 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1724,(R Z5283 u107 107),Z1724,Z1724⟩,⟨Z2579,Z5703,Z2579,Z2579⟩,⟨Z3579,Z7173,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R Z7525 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1062,(R (R Z5006 u102 102) u114 114),Z1062,Z1062⟩,⟨(R u7 Z1984 7),(R Z5395 u90 90),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 Z2868 127),Z5833,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7754 u28 28),(R u65 Z430 65)⟩,⟨Z1196,(R Z5105 u84 84),Z1196,Z1196⟩,⟨Z2207,(R (R Z5488 u91 91) u114 114),Z2207,Z2207⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z6554 u28 28) u44 44),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R Z4399 u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R Z1579 u63 63),(R Z5215 u91 91),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u127 Z2435 127),Z5610,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3428,(R Z6982 u28 28),Z3428,Z3428⟩⟩,⟨⟨Z804,Z4660,Z804,Z804⟩,⟨Z1773,(R (R Z5315 u90 90) u91 91),Z1773,Z1773⟩,⟨Z2645,(R (R (R Z5729 u56 56) u102 102) u120 120),Z2645,Z2645⟩,⟨Z3619,Z7293,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z290,Z3873,(R Z7584 u44 44),Z290⟩,⟨Z1095,Z5034,Z1095,Z1095⟩,⟨(R u71 Z2022 71),(R Z5424 u91 91),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z2947 57),Z5899,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z484,Z4227,Z7825,Z484⟩,⟨(R u57 Z1248 57),(R (R Z5138 u84 84) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2297,Z5513,Z2297,Z2297⟩,⟨(R u127 Z3255 127),Z6667,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z701,(R Z4491 u114 114),Z701,Z701⟩,⟨Z1637,Z5243,Z1637,Z1637⟩,⟨Z2487,(R (R Z5644 u56 56) u120 120),Z2487,Z2487⟩,⟨Z3475,Z7024,Z3475,Z3475⟩⟩,⟨⟨Z859,(R (R Z4905 u84 84) u90 90),Z859,Z859⟩,⟨Z1830,(R Z5336 u90 90),Z1830,Z1830⟩,⟨Z2676,(R (R (R Z5758 u56 56) u107 107) u120 120),Z2676,Z2676⟩,⟨Z3677,Z7334,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3696,Z7340,(R u1 Z11 1)⟩,⟨Z877,(R Z4913 u84 84),Z877,Z877⟩,⟨(R u68 Z1848 68),(R (R Z5343 u90 90) u107 107),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2700,Z5764,Z2700,Z2700⟩⟩,⟨⟨(R u7 Z302 7),Z3878,(R Z7592 u28 28),(R u7 Z302 7)⟩,⟨(R Z1102 u30 30),(R Z5042 u114 114),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2041,(R Z5431 u91 91),Z2041,Z2041⟩,⟨(R u121 Z2953 121),Z6055,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4244 u56 56) u120 120),(R Z7837 u44 44),(R Z515 u12 12)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5144 u84 84) u102 102),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2313,(R (R Z5529 u56 56) u120 120),Z2313,Z2313⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z6691 u44 44),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4520 u102 102) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1649,Z5250,Z1649,Z1649⟩,⟨Z2501,(R Z5656 u102 102),Z2501,Z2501⟩,⟨Z3505,Z7054,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3741,Z7409,(R u65 Z33 65)⟩,⟨Z940,(R Z4945 u90 90),Z940,Z940⟩,⟨Z1894,(R (R (R Z5364 u90 90) u102 102) u107 107),Z1894,Z1894⟩,⟨Z2749,(R (R Z5790 u107 107) u114 114),Z2749,Z2749⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4083,Z7673,(R u71 (R Z333 u67 67) 71)⟩,⟨Z1127,(R Z5069 u84 84),Z1127,Z1127⟩,⟨(R u57 Z2089 57),(R (R (R Z5455 u91 91) u102 102) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z6362 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 (R u68 Z592 68) 76),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u76 (R u68 Z592 68) 76),(R u76 (R u68 Z592 68) 76)⟩,⟨Z1464,(R (R (R Z5169 u56 56) u84 84) u120 120),Z1464,Z1464⟩,⟨(R u62 Z2351 62),Z5559,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3324,Z6921,Z3324,Z3324⟩⟩,⟨⟨(R u71 Z748 71),Z4560,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),Z5269,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),(R Z5687 u114 114),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3546,(R Z7131 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3783,Z7499,(R u65 Z69 65)⟩,⟨Z1024,(R (R Z4976 u56 56) u120 120),Z1024,Z1024⟩,⟨Z1935,(R (R Z5382 u90 90) u107 107),Z1935,Z1935⟩,⟨(R u62 Z2790 62),(R Z5812 u107 107),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4131 u84 84) u91 91),(R Z7738 u28 28),(R u71 Z369 71)⟩,⟨(R u71 Z1165 71),(R (R Z5089 u84 84) u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2154,(R (R Z5474 u91 91) u107 107),Z2154,Z2154⟩,⟨Z3117,(R Z6455 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z649,(R (R Z4348 u91 91) u114 114),Z649,Z649⟩,⟨(R u126 Z1536 126),(R (R Z5197 u90 90) u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),Z5593,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3385,Z6954,Z3385,Z3385⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z4612 u56 56) u107 107) u120 120),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1735,Z5290,Z1735,Z1735⟩,⟨Z2586,(R Z5712 u102 102),Z2586,Z2586⟩,⟨Z3595,Z7213,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3841,Z7544,(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R Z5015 u114 114),Z1073,Z1073⟩,⟨(R u7 Z1993 7),(R (R Z5404 u90 90) u114 114),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2935 57),(R (R Z5844 u56 56) u120 120),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z450,Z4199,(R Z7761 u28 28),Z450⟩,⟨Z1222,(R (R (R Z5112 u56 56) u84 84) u120 120),Z1222,Z1222⟩,⟨Z2280,(R (R Z5494 u91 91) u114 114),Z2280,Z2280⟩,⟨(R u126 Z3204 126),(R Z6586 u44 44),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z681,Z4439,Z681,Z681⟩,⟨(R u127 Z1589 127),(R Z5220 u91 91),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2454,(R (R Z5619 u107 107) u114 114),Z2454,Z2454⟩,⟨Z3446,(R Z6996 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z821 1),(R Z4680 u114 114),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1790,(R (R Z5320 u90 90) u91 91),Z1790,Z1790⟩,⟨Z2661,(R Z5736 u102 102),Z2661,Z2661⟩,⟨Z3645,(R Z7303 u44 44),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3710,(R Z7356 u28 28),(R u1 Z16 1)⟩,⟨Z884,(R (R (R Z4918 u56 56) u84 84) u120 120),Z884,Z884⟩,⟨(R u68 Z1854 68),(R Z5350 u90 90),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R (R Z2716 u84 84) u114 114),Z5770,(R (R Z2716 u84 84) u114 114),(R (R Z2716 u84 84) u114 114)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4052 u84 84),(R Z7596 u28 28),(R u7 Z309 7)⟩,⟨Z1108,(R (R Z5051 u56 56) u120 120),Z1108,Z1108⟩,⟨(R Z2054 u56 56),(R Z5436 u91 91),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z2961 121),(R Z6195 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4268 u90 90),Z7848,(R u76 Z579 76)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5149 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2320,(R Z5535 u102 102),Z2320,Z2320⟩,⟨(R u127 (R u126 Z3293 126) 127),Z6710,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4528 u102 102),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1658,Z5254,Z1658,Z1658⟩,⟨Z2505,(R (R (R Z5660 u56 56) u102 102) u120 120),Z2505,Z2505⟩,⟨Z3519,Z7062,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3757,Z7428,(R u1 Z41 1)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z4955 u91 91) u102 102),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨Z1914,(R (R Z5368 u90 90) u102 102),Z1914,Z1914⟩,⟨Z2758,(R Z5794 u107 107),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z338 7),Z4091,(R Z7692 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1135 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2099 57),(R (R Z5459 u91 91) u102 102),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z3033 57),Z6382,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z620,(R Z4308 u90 90),Z620,Z620⟩,⟨Z1481,(R (R (R Z5175 u56 56) u84 84) u120 120),Z1481,Z1481⟩,⟨(R u62 Z2360 62),(R Z5566 u114 114),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3333,Z6926,Z3333,Z3333⟩⟩,⟨⟨Z768,(R Z4567 u114 114),Z768,Z768⟩,⟨(R u65 Z1704 65),Z5273,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2563,Z5691,Z2563,Z2563⟩,⟨Z3566,Z7158,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3803,Z7507,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1047,(R Z4985 u114 114),Z1047,Z1047⟩,⟨Z1945,(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),Z1945,Z1945⟩,⟨Z2825,Z5821,Z2825,Z2825⟩⟩,⟨⟨(R u1 Z395 1),(R Z4151 u84 84),(R Z7743 u28 28),(R u1 Z395 1)⟩,⟨(R u71 Z1172 71),(R (R (R Z5096 u84 84) u91 91) u114 114),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u44 44),(R (R (R (R Z5478 u56 56) u91 91) u107 107) u120 120),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3123,(R Z6518 u44 44),Z3123,Z3123⟩⟩,⟨⟨Z653,(R Z4364 u91 91),Z653,Z653⟩,⟨Z1553,(R Z5201 u90 90),Z1553,Z1553⟩,⟨Z2406,(R Z5600 u102 102),Z2406,Z2406⟩,⟨Z3413,Z6965,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z797 76),Z4635,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R Z1760 u102 102),(R Z5299 u114 114),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2623,(R (R Z5718 u102 102) u107 107),Z2623,Z2623⟩,⟨Z3611,Z7232,Z3611,Z3611⟩⟩⟩,⟨⟨⟨Z267,Z3860,Z7559,Z267⟩,⟨Z1077,(R (R Z5023 u107 107) u114 114),Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R (R (R Z5412 u56 56) u90 90) u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2940 57),(R (R Z5850 u56 56) u120 120),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z462 u12 12),Z4213,Z7782,(R Z462 u12 12)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R (R Z5124 u56 56) u84 84) u120 120),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2284 76),(R (R (R Z5500 u56 56) u91 91) u120 120),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R u126 Z3208 126),(R Z6614 u44 44),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z686,(R Z4471 u102 102),Z686,Z686⟩,⟨Z1606,Z5235,Z1606,Z1606⟩,⟨(R (R Z2477 u44 44) u64 64),Z5628,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3454,Z7011,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4699 u56 56) u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R (R (R Z5324 u56 56) u90 90) u91 91) u120 120),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2665,(R (R (R Z5744 u56 56) u102 102) u120 120),Z2665,Z2665⟩,⟨Z3656,Z7314,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3718,Z7371,(R u65 Z21 65)⟩,⟨(R (R Z913 u84 84) u114 114),Z4927,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1861,(R Z5355 u90 90),Z1861,Z1861⟩,⟨Z2722,(R Z5775 u114 114),Z2722,Z2722⟩⟩,⟨⟨(R u71 Z321 71),(R Z4063 u91 91),Z7625,(R u71 Z321 71)⟩,⟨Z1116,(R Z5059 u84 84),Z1116,Z1116⟩,⟨(R (R Z2077 u102 102) u120 120),(R (R Z5443 u91 91) u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2965,Z6227,Z2965,Z2965⟩⟩,⟨⟨(R u76 Z584 76),(R Z4276 u90 90),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R Z1363 u28 28),(R (R (R Z5154 u56 56) u84 84) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,(R (R (R Z5539 u56 56) u102 102) u120 120),Z2334,Z2334⟩,⟨(R u126 Z3306 126),Z6892,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4539 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),(R (R Z5259 u102 102) u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2512 57),Z5668,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3525,Z7073,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3762,(R Z7451 u28 28),(R u1 Z45 1)⟩,⟨Z974,(R Z4959 u91 91),Z974,Z974⟩,⟨(R Z1922 u102 102),(R (R Z5373 u90 90) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2769 u125 125),(R Z5800 u107 107),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R Z4099 u114 114),Z7718,(R u71 (R u68 Z361 68) 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2117 121),(R (R Z5464 u91 91) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z6409 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z629,(R (R Z4327 u91 91) u102 102),Z629,Z629⟩,⟨Z1490,(R (R Z5181 u84 84) u114 114),Z1490,Z1490⟩,⟨(R u62 Z2367 62),(R (R Z5578 u56 56) u120 120),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3372,Z6934,Z3372,Z3372⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z4579 u56 56) u120 120),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1718,(R (R Z5279 u107 107) u114 114),Z1718,Z1718⟩,⟨Z2572,(R Z5696 u114 114),Z2572,Z2572⟩,⟨Z3572,Z7162,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u76 (R u68 Z185 68) 76),Z3823,Z7514,(R u76 (R u68 Z185 68) 76)⟩,⟨Z1054,Z4997,Z1054,Z1054⟩,⟨Z1950,(R Z5392 u90 90),Z1950,Z1950⟩,⟨Z2864,(R (R Z5829 u56 56) u120 120),Z2864,Z2864⟩⟩,⟨⟨(R u65 Z418 65),(R Z4163 u84 84),(R Z7749 u28 28),(R u65 Z418 65)⟩,⟨Z1184,(R (R Z5100 u84 84) u91 91),Z1184,Z1184⟩,⟨Z2187,(R Z5484 u91 91),Z2187,Z2187⟩,⟨(R u62 Z3181 62),(R Z6543 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z663,Z4383,Z663,Z663⟩,⟨Z1574,(R (R Z5211 u91 91) u102 102),Z1574,Z1574⟩,⟨Z2429,(R (R (R Z5605 u56 56) u102 102) u120 120),Z2429,Z2429⟩,⟨Z3424,Z6975,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z801 76),(R Z4651 u114 114),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨(R (R Z1764 u102 102) u114 114),Z5308,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨Z2637,(R Z5725 u102 102),Z2637,Z2637⟩,⟨Z3616,(R Z7251 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z271,Z3864,(R Z7574 u44 44),Z271⟩,⟨Z1086,Z5031,Z1086,Z1086⟩,⟨(R u71 Z2018 71),(R Z5421 u91 91),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z2944 57),(R (R (R Z5860 u56 56) u114 114) u120 120),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4223,(R Z7813 u44 44),(R u76 Z477 76)⟩,⟨(R u57 Z1242 57),(R Z5131 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u76 Z2288 76),(R (R (R Z5506 u56 56) u91 91) u120 120),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨(R u127 Z3246 127),Z6646,(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z696,Z4483,Z696,Z696⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5239,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R Z5638 u114 114),Z2482,Z2482⟩,⟨Z3470,(R Z7018 u44 44),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4723 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1819,(R (R Z5331 u90 90) u107 107),Z1819,Z1819⟩,⟨Z2670,(R Z5753 u107 107),Z2670,Z2670⟩,⟨Z3670,Z7326,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7384 u44 44),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4934 u56 56) u120 120),Z917,Z917⟩,⟨Z1865,(R Z5359 u90 90),Z1865,Z1865⟩,⟨Z2740,(R (R Z5783 u56 56) u120 120),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z326 71),Z4075,(R Z7643 u28 28),(R u71 Z326 71)⟩,⟨Z1123,(R (R Z5064 u84 84) u107 107),Z1123,Z1123⟩,⟨(R Z2081 u120 120),(R (R Z5448 u91 91) u114 114),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6286,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u76 Z588 76),(R Z4284 u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),(R (R Z5163 u84 84) u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2345 u125 125),Z5547,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3320,Z6911,Z3320,Z3320⟩⟩,⟨⟨(R u71 Z740 71),(R Z4548 u102 102),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5264 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2522 57),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3531,Z7093,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3776,Z7489,(R u68 (R u65 Z65 65) 68)⟩,⟨(R (R Z994 u4 4) u28 28),(R Z4964 u91 91),(R (R Z994 u4 4) u28 28),(R (R Z994 u4 4) u28 28)⟩,⟨Z1930,(R Z5377 u90 90),Z1930,Z1930⟩,⟨(R u62 Z2777 62),(R (R Z5805 u107 107) u114 114),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4111 u56 56) u120 120),(R Z7723 u44 44),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5083 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2131 u107 107),(R Z5469 u91 91),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z6434 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z641,(R (R Z4336 u91 91) u107 107),Z641,Z641⟩,⟨(R Z1498 u125 125),(R (R (R Z5190 u56 56) u84 84) u120 120),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2380 126),(R Z5589 u107 107),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3378,Z6947,Z3378,Z3378⟩⟩,⟨⟨(R u76 Z785 76),(R Z4592 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1725,Z5285,Z1725,Z1725⟩,⟨Z2581,(R (R Z5705 u56 56) u120 120),Z2581,Z2581⟩,⟨Z3589,(R Z7178 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R Z7526 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z5007 u102 102),Z1064,Z1064⟩,⟨(R u7 Z1986 7),(R (R Z5397 u90 90) u114 114),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 Z2869 127),(R (R Z5835 u56 56) u120 120),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R Z7755 u28 28) u44 44),(R u65 Z431 65)⟩,⟨Z1199,(R (R Z5106 u84 84) u107 107),Z1199,Z1199⟩,⟨Z2209,(R Z5489 u91 91),Z2209,Z2209⟩,⟨(R u126 Z3200 126),(R (R Z6555 u28 28) u44 44),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z677 u30 30),(R (R Z4411 u56 56) u120 120),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1581,(R (R Z5216 u91 91) u114 114),Z1581,Z1581⟩,⟨(R u127 Z2437 127),(R Z5611 u114 114),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3430,Z6983,Z3430,Z3430⟩⟩,⟨⟨Z808,(R (R Z4663 u56 56) u120 120),Z808,Z808⟩,⟨Z1776,(R (R (R Z5316 u90 90) u91 91) u102 102),Z1776,Z1776⟩,⟨Z2646,(R Z5730 u102 102),Z2646,Z2646⟩,⟨Z3620,Z7294,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z294,Z3874,(R Z7588 u28 28),Z294⟩,⟨(R Z1097 u30 30),(R Z5036 u114 114),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2023 71),(R (R Z5425 u91 91) u114 114),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2948 57),(R Z5915 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z491 u90 90),Z4228,Z7826,(R Z491 u90 90)⟩,⟨(R u57 Z1250 57),(R (R (R Z5139 u84 84) u102 102) u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2300,(R Z5515 u114 114),Z2300,Z2300⟩,⟨(R u127 Z3256 127),(R Z6674 u44 44),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z702,(R (R Z4503 u56 56) u120 120),Z702,Z702⟩,⟨Z1638,(R (R Z5244 u56 56) u120 120),Z1638,Z1638⟩,⟨Z2488,(R (R Z5647 u56 56) u120 120),Z2488,Z2488⟩,⟨Z3491,Z7026,Z3491,Z3491⟩⟩,⟨⟨Z864,(R (R Z4906 u84 84) u91 91),Z864,Z864⟩,⟨(R Z1839 u44 44),(R (R (R Z5337 u56 56) u90 90) u120 120),(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨Z2680,(R Z5759 u107 107),Z2680,Z2680⟩,⟨Z3689,Z7335,Z3689,Z3689⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31908 ok31908)
