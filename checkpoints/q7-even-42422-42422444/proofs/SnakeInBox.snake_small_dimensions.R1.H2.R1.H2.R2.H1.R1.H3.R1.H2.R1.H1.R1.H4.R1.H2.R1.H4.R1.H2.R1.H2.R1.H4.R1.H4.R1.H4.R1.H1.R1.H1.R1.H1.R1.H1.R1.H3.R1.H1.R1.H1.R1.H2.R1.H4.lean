import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s33711 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309935) (lf 57349) (lf 57349)) (node (lf 1351717) (lf 8486457122796149047324) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1117002666804428872) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 855785093665898508) (lf 1941677) (lf 1941677))) (node (node (lf 79791760533807327459983364) (lf 109960223064104) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 97318390292621) (lf 1117009263874179112) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458639373) (lf 134702523662358) (lf 51132458639373) (lf 51132458639373)) (node (lf 17114783975) (lf 828752501456273430) (lf 17114783975) (lf 17114783975))) (node (node (lf 11879456909) (lf 1035937874518523976) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091751) (lf 12214681654) (lf 105015777091751) (lf 105015777091751)) (node (lf 47834326425623) (lf 7010438362724686807048) (lf 47834326425623) (lf 47834326425623)) (node (lf 3195157) (lf 828759099599880230) (lf 3195157) (lf 3195157))) (node (node (lf 102815008792731) (lf 109956263641112) (lf 102815008792731) (lf 102815008792731)) (node (lf 105015911309487) (lf 900819986133090358) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876069) (lf 7453340364479616499720) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 7969885260326791331908) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597573) (lf 3391869) (lf 1597573) (lf 1597573)) (node (lf 88858040197222780681601030) (lf 1026915279751708712) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259987013) (lf 1144030862041055308) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040960209) (lf 7969669061156398088212) (lf 16040960209) (lf 16040960209))) (node (node (lf 1400971) (lf 1026915282369413164) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 100067101294636) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14027448523) (lf 134705074077790) (lf 14027448523) (lf 14027448523)) (node (lf 1007725) (lf 972878684648833046) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 136348770959446) (lf 14161191059) (lf 14161191059)) (node (lf 136902151184567) (lf 12885606464) (lf 136902151184567) (lf 136902151184567)) (node (lf 66526426767385) (lf 7453178234893030866952) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 7969885243834116915238) (lf 3490077) (lf 3490077))) (node (node (lf 10537361557) (lf 136347495776280) (lf 10537361557) (lf 10537361557)) (node (lf 175926223028272) (lf 9371972910223507357750) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029942616103) (lf 7674755336560062316552) (lf 61029942616103) (lf 61029942616103)) (lf 3391821))) (node (node (node (lf 4630585349) (lf 196615) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 864791188308672552) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729796874249) (lf 1144039658134208598) (lf 57729796874249) (lf 57729796874249)) (node (lf 111830139851395718072385586) (lf 828755799856988180) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 647185) (lf 1138774) (lf 647185) (lf 647185)) (node (lf 11745452199) (lf 8486340038001930223660) (lf 11745452199) (lf 11745452199)) (node (lf 14027448521) (lf 6051162634893771505672) (lf 14027448521) (lf 14027448521)) (node (lf 140204243271870) (lf 972859989864153110) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 116558702747794) (lf 327704) (lf 116558702747794) (lf 116558702747794)) (node (lf 105015911276699) (lf 15301640268) (lf 105015911276699) (lf 105015911276699)) (node (lf 122059885199514) (lf 7010510420318724866056) (lf 122059885199514) (lf 122059885199514)) (node (lf 3244331) (lf 7969876242132420296752) (lf 3244331) (lf 3244331))) (node (node (lf 1302679) (lf 102265050841116) (lf 1302679) (lf 1302679)) (node (lf 13356277955) (lf 9150620990736868098106) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 7010429357724455305228) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424599))) (node (node (node (lf 13221798021) (lf 136348770959384) (lf 13221798021) (lf 13221798021)) (node (lf 90068884532267569981440010) (lf 109956263641128) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 972888033719779464) (lf 1103496267042521096) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2007269) (lf 7453367392674450538516) (lf 2007269) (lf 2007269))) (node (node (lf 1302663) (lf 1144014370239397942) (lf 1302663) (lf 1302663)) (node (lf 11879686289) (lf 1035922479141011500) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726248130400632900) (lf 6493920521460625080328) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 3227913) (lf 7010528450110397169700) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 622616) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356244535) (lf 126459138850916) (lf 35738356244535) (lf 35738356244535)) (node (lf 17114587295) (lf 828759097586614280) (lf 17114587295) (lf 17114587295)) (node (lf 3359035) (lf 936857586492899398) (lf 3359035) (lf 3359035))) (node (node (lf 1335331) (lf 7379562406379015110684) (lf 1335331) (lf 1335331)) (node (lf 97926681115941660810297348) (lf 954873077803089992) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282128667113555558440) (lf 7674521151578461880332) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3539301)))) (node (node (node (node (lf 548869) (lf 3391859) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 1026906483659030556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 69826438324303) (lf 936849886958714892) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 79174032212100) (lf 126452897726504) (lf 79174032212100) (lf 79174032212100)) (node (lf 130303739125901) (lf 136347495612456) (lf 130303739125901) (lf 130303739125901)) (node (lf 100344827939109294114897932) (lf 134702523777060) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13872496543863466164312) (lf 7010510428015306260502) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 14026940553) (lf 116557561364556) (lf 14026940553) (lf 14026940553)) (node (lf 135802102669463) (lf 109963645616186) (lf 135802102669463) (lf 135802102669463)) (node (lf 103367511432038939215151126) (lf 7674521149379438624776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 12550643867) (lf 1035937872303685656) (lf 12550643867) (lf 12550643867)) (node (lf 140200551866527) (lf 9150485880549023481910) (lf 140200551866527) (lf 140200551866527)) (node (lf 107598678076773038304280644) (lf 7305793433487435923464) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227975) (lf 8191291225207982391364) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1597575) (lf 3506557) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 12482723880) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 125351439925324) (lf 44535120453641) (lf 44535120453641)) (node (lf 15973843152) (lf 828752501322055700) (lf 15973843152) (lf 15973843152))) (node (node (lf 42333143965709) (lf 1144008872681259052) (lf 42333143965709) (lf 42333143965709)) (node (lf 4228259887) (lf 11543347244) (lf 4228259887) (lf 4228259887)) (node (lf 13893198023) (lf 1103496271069052996) (lf 13893198023) (lf 13893198023)) (node (lf 2007229) (lf 7969849206241004863510) (lf 2007229) (lf 2007229))) (node (node (lf 12013756563) (lf 1144039659006836836) (lf 12013756563) (lf 12013756563)) (node (lf 16644513974) (lf 136352327729216) (lf 16644513974) (lf 16644513974)) (node (lf 16711885013) (lf 6272631650169745866760) (lf 16711885013) (lf 16711885013)) (node (lf 3309861) (lf 828759099868315690) (lf 3309861) (lf 3309861))) (node (node (lf 10537312397) (lf 85767007567900) (lf 10537312397) (lf 10537312397)) (node (lf 106115691389105) (lf 9150449853951027707962) (lf 106115691389105) (lf 106115691389105)) (node (lf 65427854647335) (lf 8191291192222633558024) (lf 65427854647335) (lf 65427854647335)) (lf 3539277))) (node (node (node (lf 2483200005) (lf 102263909990424) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128457) (lf 1144014369366392872) (lf 57727649128457) (lf 57727649128457)) (node (lf 114912455614661) (lf 1144050653250650198) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 7010555462912068419604) (lf 2007219) (lf 2007219))) (node (node (lf 385055) (lf 15436177510) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 8486403088396713525292) (lf 16040452263) (lf 16040452263)) (node (lf 14027399313) (lf 828739306377019400) (lf 14027399313) (lf 14027399313)) (node (lf 3187075) (lf 101165405372442) (lf 3187075) (lf 3187075))) (node (node (lf 1237015) (lf 126450682626072) (lf 1237015) (lf 1237015)) (node (lf 855787295844221082) (lf 17046683724) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1826911) (lf 7674593206973476683784) (lf 1826911) (lf 1826911)) (node (lf 3391789) (lf 882809992917844030) (lf 3391789) (lf 3391789))) (node (node (lf 12819095707) (lf 116558702215196) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 7822320312737077985344) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7674512144379207122956) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3211615))) (node (node (node (lf 319495) (lf 774704907143184412) (lf 319495) (lf 319495)) (node (lf 837764100167843978) (lf 1035937872303685672) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 12175202411205714526218) (lf 1103463281961631756) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 8121147495) (lf 7969885233938512265236) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695903) (lf 102263910219834) (lf 1695903) (lf 1695903)) (node (lf 12550856883) (lf 9150611975841031946284) (lf 12550856883) (lf 12550856883)) (node (lf 119311307530437) (lf 7305577260705321746440) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178765) (lf 7010555471708161441828) (lf 3178765) (lf 3178765))) (node (node (lf 13745439023113) (lf 15435874328) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638576148527) (lf 15435907174) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777873) (lf 792708308187611144) (lf 1777873) (lf 1777873)) (node (lf 3211583) (lf 936859785516154954) (lf 3211583) (lf 3211583))) (node (node (lf 3422871587) (lf 7822320292945868685340) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182403) (lf 109958276939848) (lf 125908377182403) (lf 125908377182403)) (node (lf 109412288176133265261609034) (lf 828752500785184780) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3457383)))) (node (node (node (node (lf 286739) (lf 3424633) (lf 286739) (lf 286739)) (node (lf 125355869642914) (lf 9371972895929856196636) (lf 125355869642914) (lf 125355869642914)) (node (lf 927851487757353094) (lf 9371981927318366765128) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 110621361574202983892762670) (lf 936825695286984716) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 109960827576452) (lf 136348770959400) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 1117018059967332392) (lf 130304007577741) (lf 130304007577741)) (node (lf 6376005711) (lf 134702523826218) (lf 6376005711) (lf 6376005711)) (node (lf 136905775325369) (lf 7969741119849947774998) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1204243) (lf 139647305891916) (lf 1204243) (lf 1204243)) (node (lf 135802505322647) (lf 125356808634426) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882133) (lf 8781325793804024987656) (lf 66526426882133) (lf 66526426882133)) (node (lf 3490073) (lf 936849888703545382) (lf 3490073) (lf 3490073))) (node (node (lf 6862900449933387776138) (lf 116554004594712) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751548590) (lf 954863182332723254) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 125909316706469) (lf 8191237149027105013768) (lf 125909316706469) (lf 125909316706469)) (node (lf 3457353) (lf 8781560015069509140550) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 14227767336) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 1026937269984608340) (lf 48933703852101) (lf 48933703852101)) (node (lf 15839396016) (lf 7969732111551181389844) (lf 15839396016) (lf 15839396016))) (node (node (lf 81000833945388945089052676) (lf 12483387450) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 126455380754476) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1103500669249847366) (lf 16040714439) (lf 16040714439)) (node (lf 69826438225983) (lf 7674728322658879438870) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46731190542357) (lf 1144040758518464614) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576050203) (lf 13422477384) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967005387) (lf 7305649318299359805448) (lf 14967005387) (lf 14967005387)) (node (lf 3260711) (lf 1071957877793341482) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 1035913683047612444) (lf 1302559) (lf 1302559)) (node (lf 12953559225) (lf 9371846811632964010042) (lf 12953559225) (lf 12953559225)) (node (lf 131407143526599) (lf 999873891047030792) (lf 131407143526599) (lf 131407143526599)) (lf 3342673))) (node (node (node (lf 10000343173) (lf 116557292929048) (lf 10000343173) (lf 10000343173)) (node (lf 10920940892388331913224) (lf 1035930175722176552) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 114912455614601) (lf 1117018059967381604) (lf 114912455614601) (lf 114912455614601)) (node (lf 1859795) (lf 855785094202769428) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 16644137080) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 94563771973676) (lf 26941189365801) (lf 26941189365801)) (node (lf 5704933395) (lf 7453115184498247565320) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 6494001601647080685604) (lf 3260675) (lf 3260675))) (node (node (lf 47832447000599) (lf 94563100622872) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953559227) (lf 14227947604) (lf 12953559227) (lf 12953559227)) (node (lf 12913288357382309134366) (lf 8781397851398063046664) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 14966841503) (lf 10469851164) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 9371846814931498893376) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 8781316788803793485836) (lf 66527500755017) (lf 66527500755017)) (lf 3318163))) (node (node (node (lf 1368199) (lf 85771235803164) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 116553870311464) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1103490769752735756) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523800663) (lf 936830093333495828) (lf 8523800663) (lf 8523800663))) (node (node (lf 1140957193) (lf 1116994971498381370) (lf 1140957193) (lf 1140957193)) (node (lf 12550824083) (lf 1144008871808679980) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070630109380) (lf 8191020976244990836744) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3326221) (lf 792723701350400036) (lf 3326221) (lf 3326221))) (node (node (lf 1261056275853262868) (lf 954863182198259736) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 96114251527134608588390430) (lf 17046683754) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 7181475939) (lf 909828288926007304) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 118759604682840) (lf 3350935) (lf 3350935))) (node (node (lf 12013838499) (lf 9150485866255372320796) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 8412670170690432434248) (lf 125908377182341) (lf 125908377182341)) (node (lf 1941613) (lf 6494001588452941152268) (lf 1941613) (lf 1941613)) (lf 3359083)))) (node (node (node (node (lf 1106053) (lf 3539321) (lf 1106053) (lf 1106053)) (node (lf 125355869642884) (lf 837764092583575592) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035941177349128326) (lf 1026937269984591948) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17114718415) (lf 6493929535256949604372) (lf 17114718415) (lf 17114718415))) (node (node (lf 352267) (lf 837764098019508268) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 1144040757645852712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 7449731147) (lf 108864000188486) (lf 7449731147) (lf 7449731147)) (node (lf 136905573990584) (lf 7969786155846221561878) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 3422773267) (lf 126452897726550) (lf 3422773267) (lf 3422773267)) (node (lf 9076653869361651925142) (lf 139650460008506) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882073) (lf 828747002958528520) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277083) (lf 1071957877524906022) (lf 3277083) (lf 3277083))) (node (node (lf 1279072873654468628) (lf 125351037157400) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 9371806279240076607646) (lf 1026920777310191670) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 9003074083391570215076) (lf 7969885227341442498568) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244363) (lf 8191327255104513048646) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1089541) (lf 9060401163) (lf 1089541) (lf 1089541)) (node (lf 22542605918217) (lf 868392) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 8486529211176512684116) (lf 48933166948361) (lf 48933166948361)) (node (lf 974899) (lf 7010510426915794632724) (lf 974899) (lf 974899))) (node (node (lf 774698310208405636) (lf 14228185172) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702699) (lf 7379517379178834346028) (lf 11879702699) (lf 11879702699)) (node (lf 12396576851988690042896) (lf 134704670769240) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204310388959) (lf 7674755344256643710998) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 117108525670547) (lf 85767007469592) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957843482) (lf 136352864600136) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14899888330) (lf 738665112659066888) (lf 14899888330) (lf 14899888330)) (node (lf 3408169) (lf 855785096081817648) (lf 3408169) (lf 3408169))) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 8486457139288823463994) (lf 1597507) (lf 1597507)) (node (lf 135805726941351) (lf 6124985642184786214924) (lf 135805726941351) (lf 135805726941351)) (lf 3473749))) (node (node (node (lf 11074117765) (lf 126452897726488) (lf 11074117765) (lf 11074117765)) (node (lf 58827831894059) (lf 900825483422728232) (lf 58827831894059) (lf 58827831894059)) (node (lf 119310502109321) (lf 134702523547656) (lf 119310502109321) (lf 119310502109321)) (node (lf 991349) (lf 972878684514615316) (lf 991349) (lf 991349))) (node (node (lf 1695889) (lf 954863185889493046) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681310224) (lf 954857684774584364) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1728707) (lf 5534689829625983565832) (lf 1728707) (lf 1728707)) (node (lf 3547567) (lf 7969741127546529169444) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 12214255640) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12953559197) (lf 15435874390) (lf 12953559197) (lf 12953559197)) (node (lf 1826975) (lf 7231889363602151653384) (lf 1826975) (lf 1826975)) (node (lf 3359031) (lf 909834889216999492) (lf 3359031) (lf 3359031))) (node (node (lf 1286289) (lf 7822239228152575868956) (lf 1286289) (lf 1286289)) (node (lf 55531042054213) (lf 1116998268757917760) (lf 55531042054213) (lf 55531042054213)) (node (lf 66527500738601) (lf 6493929530858903093260) (lf 66527500738601) (lf 66527500738601)) (lf 3391845))) (node (node (node (lf 22541666230281) (lf 1138728) (lf 22541666230281) (lf 22541666230281)) (node (lf 11068532859376786292748) (lf 136347495530536) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 51132458688525) (lf 134699570495500) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986667575) (lf 8191048005539336503318) (lf 7986667575) (lf 7986667575))) (node (node (lf 5435957257) (lf 109960491532360) (lf 5435957257) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 116560447045686) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232775721031) (lf 6124994647185017716744) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260687) (lf 882795693897973796) (lf 3260687) (lf 3260687))) (node (node (lf 85231410240267290920763402) (lf 900825483422728216) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691372719) (lf 9150422830154240180278) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789603) (lf 101164197412872) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 7453367415764194721854) (lf 3522881) (lf 3522881))) (node (node (lf 15235080355) (lf 85769021128732) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 9371900862525073948744) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693645) (lf 7969759128750899150860) (lf 7315693645) (lf 7315693645)) (lf 3162479))))) (node (node (node (node (node (lf 90117) (lf 3342703) (lf 90117) (lf 90117)) (node (lf 55528088969251) (lf 954848890023739420) (lf 55528088969251) (lf 55528088969251)) (node (lf 98530627489893313900199942) (lf 1144024264971305032) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 882806691430170636) (lf 15906676909) (lf 15906676909))) (node (node (lf 79791760605864921497911300) (lf 109960491499560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 130304007577771) (lf 1144030862041055272) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947140) (lf 101165137092630) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114783927) (lf 7969732112650693017622) (lf 17114783927) (lf 17114783927))) (node (node (lf 14026940557) (lf 1117002667811340360) (lf 14026940557) (lf 14026940557)) (node (lf 105015777091735) (lf 136351656640566) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641372183) (lf 7231799291609604079624) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227925) (lf 7305703377987562766374) (lf 3227925) (lf 3227925))) (node (node (lf 10671595675) (lf 954873077803057176) (lf 10671595675) (lf 10671595675)) (node (lf 105015911309471) (lf 7822320307239519846454) (lf 105015911309471) (lf 105015911309471)) (node (lf 59930430971973) (lf 7969849198544423469064) (lf 59930430971973) (lf 59930430971973)) (node (lf 3342661) (lf 8191246189211708604484) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1138823) (lf 3416479) (lf 1138823) (lf 1138823)) (node (lf 88859811084653856798556166) (lf 1035922479140667432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 40136939708425) (lf 125351037157452) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960177) (lf 6125057704176870785044) (lf 16040960177) (lf 16040960177))) (node (node (lf 1663115) (lf 1035922481624170540) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 102266124582956) (lf 1433647) (lf 1433647)) (node (lf 14027448519) (lf 16443179112) (lf 14027448519) (lf 14027448519)) (node (lf 893021) (lf 101165136936982) (lf 893021) (lf 893021))) (node (node (lf 10403111059) (lf 139647305891926) (lf 10403111059) (lf 10403111059)) (node (lf 12886417590) (lf 125357211287616) (lf 12886417590) (lf 12886417590)) (node (lf 12691760790363645214744) (lf 7674539163777948139528) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3522845) (lf 891803992664358950) (lf 3522845) (lf 3522845))) (node (node (lf 10537361549) (lf 1144050653250650136) (lf 10537361549) (lf 10537361549)) (node (lf 21475369008) (lf 9372062982216054931510) (lf 21475369008) (lf 21475369008)) (node (lf 57731273252903) (lf 8191264170624869285896) (lf 57731273252903) (lf 57731273252903)) (lf 3440973))) (node (node (node (lf 1409392645) (lf 1105944) (lf 1409392645) (lf 1409392645)) (node (lf 26940786647049) (lf 900819985864507432) (lf 26940786647049) (lf 26940786647049)) (node (lf 57730333745161) (lf 126450951569494) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023669) (lf 7674611227969055965204) (lf 2023669) (lf 2023669))) (node (node (lf 253963) (lf 15301959780) (lf 253963) (lf 253963)) (node (lf 12819226795) (lf 900814488574951468) (lf 12819226795) (lf 12819226795)) (node (lf 1712335) (lf 6124949611188743929864) (lf 1712335) (lf 1712335)) (node (lf 140204243140798) (lf 6272631660065350516762) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 116558232961156) (lf 102258474024984) (lf 116558232961156) (lf 116558232961156)) (node (lf 105015911211163) (lf 15435874380) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820749) (lf 7231871349203642138632) (lf 6241820749) (lf 6241820749)) (node (lf 3260715) (lf 7674737344151785357360) (lf 3260715) (lf 3260715))) (node (node (lf 1564831) (lf 105563585773596) (lf 1564831) (lf 1564831)) (node (lf 13624713411) (lf 1116994970223198266) (lf 13624713411) (lf 13624713411)) (node (lf 1071983720075411622) (lf 7231790286609372577804) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490135))) (node (node (node (lf 1105927) (lf 139647037456408) (lf 1105927) (lf 1105927)) (node (lf 6862972516324592599178) (lf 954873077803057192) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 972891882211819656) (lf 1103500665089097736) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 2007253) (lf 7674728321559367811092) (lf 2007253) (lf 2007253))) (node (node (lf 1433735) (lf 900822189384204346) (lf 1433735) (lf 1433735)) (node (lf 12953460881) (lf 1116987273641639980) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400632852) (lf 828743704423596040) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 3260681) (lf 7453250307880231714852) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 14227767320) (lf 100065692762246) (lf 100065692762246)) (node (lf 69823350956091) (lf 15301689444) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967054545) (lf 7010555456314998652936) (lf 14967054545) (lf 14967054545)) (node (lf 3391803) (lf 972886383511928902) (lf 3391803) (lf 3391803))) (node (node (lf 2617548835) (lf 864776895462899740) (lf 2617548835) (lf 2617548835)) (node (lf 97926681115943860034904068) (lf 109956934762568) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108807751456828358694338600) (lf 7969669056758351577100) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3359079)))) (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 85769021210652) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 9371972920119112007752) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 101164465848332) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 900799099506311300) (lf 126453166161960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915728511141) (lf 139646433148968) (lf 103915728511141) (lf 103915728511141)) (node (lf 1695823) (lf 134702523793446) (lf 1695823) (lf 1695823)) (node (lf 1693419988264583272) (lf 7231871356900223533078) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 1450129) (lf 9060401228) (lf 1450129) (lf 1450129)) (node (lf 105015642841255) (lf 12482871354) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511405016791359471638) (lf 7969669054559328321544) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 10671579283) (lf 1117002666804314136) (lf 10671579283) (lf 10671579283)) (node (lf 140200551833775) (lf 9371846809433940754486) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304280612) (lf 7453367386077380771848) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260743) (lf 936856481612562500) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 12885426216) (lf 127005875364007) (lf 127005875364007)) (node (lf 57730333745223) (lf 1144039658134208588) (lf 57730333745223) (lf 57730333745223)) (node (lf 15973843120) (lf 7231862348601457147924) (lf 15973843120) (lf 15973843120))) (node (node (lf 42333143932933) (lf 12214919222) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 116559775957036) (lf 7449485359) (lf 7449485359)) (node (lf 14966972619) (lf 1103500669115629636) (lf 14966972619) (lf 14966972619)) (node (lf 1941693) (lf 8191210135125922136086) (lf 1941693) (lf 1941693))) (node (node (lf 14161240211) (lf 126452897759334) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 139650862661696) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762026697) (lf 6493992579054663139336) (lf 136903762026697) (lf 136903762026697)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407))) (node (node (lf 12684861589) (lf 954848888546983964) (lf 12684861589) (lf 12684861589)) (node (lf 12953575609) (lf 900822185156345914) (lf 12953575609) (lf 12953575609)) (node (lf 108203214782563847118798918) (lf 936823496263729160) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3178833))) (node (node (node (lf 4630683653) (lf 109960223064088) (lf 4630683653) (lf 4630683653)) (node (lf 10920940892388331929636) (lf 864793387331960872) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 119310502125765) (lf 1035953265735155812) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023651) (lf 7305703368091958116372) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 1106026) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 900814490588217388) (lf 16040583343) (lf 16040583343)) (node (lf 1712273) (lf 7010393326728413020168) (lf 1712273) (lf 1712273)) (node (lf 3195139) (lf 8191210137324945391642) (lf 3195139) (lf 3195139))) (node (node (lf 30238247673875) (lf 136347495235608) (lf 30238247673875) (lf 30238247673875)) (node (lf 855787295844155546) (lf 14227783764) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 69825364418639) (lf 7969741112153366380552) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457325) (lf 891817192172601406) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 10469687324) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 900825484362317888) (lf 14161600707) (lf 14161600707)) (node (lf 66527500755045) (lf 7969660049559096819724) (lf 66527500755045) (lf 66527500755045)) (lf 3244383))) (node (node (node (lf 581639) (lf 10470121500) (lf 581639) (lf 581639)) (node (lf 837765199679471754) (lf 109958276907048) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 99740291179273090748661770) (lf 666609718919331852) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121147479) (lf 8191246162823429537812) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695919) (lf 1026922978950807610) (lf 1695919) (lf 1695919)) (node (lf 12282388643) (lf 9371972904725949218860) (lf 12282388643) (lf 12282388643)) (node (lf 119311307530389) (lf 7453151213295266594824) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195149) (lf 7305703376888051138596) (lf 3195149) (lf 3195149))) (node (node (lf 48929945346069) (lf 868376) (lf 48929945346069) (lf 48929945346069)) (node (lf 69823216705591) (lf 136354877866086) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899937488) (lf 855785093397463048) (lf 14899937488) (lf 14899937488)) (node (lf 3244351) (lf 111063023288394) (lf 3244351) (lf 3244351))) (node (node (lf 6644097059) (lf 900805693153017884) (lf 6644097059) (lf 6644097059)) (node (lf 125908377215173) (lf 1117002666804346952) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288176133265261609002) (lf 7453223273088327909388) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3228009)))) (node (node (node (node (lf 548883) (lf 3449251) (lf 548883) (lf 548883)) (node (lf 1026915284114751620) (lf 9150620974244193681436) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 1117002666804592712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17114718439) (lf 6051207677487115059220) (lf 17114718439) (lf 17114718439))) (node (node (lf 1138699) (lf 139647037456424) (lf 1138699) (lf 1138699)) (node (lf 103915460010125) (lf 1144039658134208552) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449747535) (lf 134702926594110) (lf 7449747535) (lf 7449747535)) (node (lf 136905708437720) (lf 747680008495218710) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1543675923) (lf 116557561544788) (lf 1543675923) (lf 1543675923)) (node (lf 135801968320663) (lf 126456320278586) (lf 135801968320663) (lf 135801968320663)) (node (lf 48934106603545) (lf 6125012661583527231496) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162395) (lf 972878685722574886) (lf 3162395) (lf 3162395))) (node (node (lf 1286173) (lf 1026937269984591896) (lf 1286173) (lf 1286173)) (node (lf 9371810785588751548574) (lf 8412670160794827784246) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1099008066820260036) (lf 882780300735184904) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3490121) (lf 7969930297422576746566) (lf 3490121) (lf 3490121)))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 704552) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729796874309) (lf 116555346788436) (lf 57729796874309) (lf 57729796874309)) (node (lf 1007735) (lf 738671709728833556) (lf 1007735) (lf 1007735))) (node (node (lf 81000834017446539126980612) (lf 12886007872) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 11543593004) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 134703462809670) (lf 16040845519) (lf 16040845519)) (node (lf 14093884496544902529118) (lf 7674737329858134196246) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46730922074117) (lf 136348770959466) (lf 46730922074117) (lf 46730922074117)) (node (lf 32439015923739) (lf 125357748158536) (lf 32439015923739) (lf 32439015923739)) (node (lf 14967005339) (lf 7453223270889304653832) (lf 14967005339) (lf 14967005339)) (node (lf 3309863) (lf 7674701312056231444522) (lf 3309863) (lf 3309863))) (node (node (lf 2080595991) (lf 1116978477548240924) (lf 2080595991) (lf 2080595991)) (node (lf 12953559217) (lf 1026922976333365306) (lf 12953559217) (lf 12953559217)) (node (lf 131407143526567) (lf 5534689831825006821388) (lf 131407143526567) (lf 131407143526567)) (lf 3375445))) (node (node (node (lf 11074084997) (lf 116557561364504) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 102261695397928) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1144039658134257764) (lf 119310502125705) (lf 119310502125705)) (node (lf 1859763) (lf 882806691967041556) (lf 1859763) (lf 1859763))) (node (node (lf 1187975) (lf 17046790270) (lf 1187975) (lf 1187975)) (node (lf 35737416605737) (lf 1026915279751970860) (lf 35737416605737) (lf 35737416605737)) (node (lf 1745107) (lf 7674476113383164837896) (lf 1745107) (lf 1745107)) (node (lf 3318163) (lf 828753601907441700) (lf 3318163) (lf 3318163))) (node (node (lf 84022336846697872777953286) (lf 954857684640038936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685107373) (lf 136353669906516) (lf 12685107373) (lf 12685107373)) (node (lf 12913288357382309134366) (lf 6494019600652427411464) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3244337) (lf 104465953521726) (lf 3244337) (lf 3244337))) (node (node (lf 1302685) (lf 136349911810076) (lf 1302685) (lf 1302685)) (node (lf 1613893) (lf 954868679756578880) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 6051207673089068548108) (lf 66527500754985) (lf 66527500754985)) (lf 3342687))) (node (node (node (lf 1630343) (lf 85771235967004) (lf 1630343) (lf 1630343)) (node (lf 24741897609229) (lf 5771984936) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1103492968776024076) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523800631) (lf 972858890352525332) (lf 8523800631) (lf 8523800631))) (node (node (lf 3288473613) (lf 1144016569262653498) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 105565330604086) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 666607518621007880) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3162383) (lf 855785095276511268) (lf 3162383) (lf 3162383))) (node (node (lf 1261056275853262856) (lf 100061329932312) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 96114251522628260181950494) (lf 139654620758136) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 7181492323) (lf 936849886690279432) (lf 7181492323) (lf 7181492323)) (node (lf 3375425) (lf 122058139566174) (lf 3375425) (lf 3375425))) (node (node (lf 15235063971) (lf 9371846795140289593372) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696404162) (lf 8486457146985404858440) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7315742821) (lf 828753600296828940) (lf 7315742821) (lf 7315742821)) (lf 3391851)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 1368103) (lf 900814488306286632) (lf 1368103) (lf 1368103)) (node (lf 1646665) (lf 1035944469373550668) (lf 1646665) (lf 1646665)) (node (lf 17114718383) (lf 828744804740546580) (lf 17114718383) (lf 17114718383))) (node (node (lf 614411) (lf 900814492802809900) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 136347495776296) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989319) (lf 134703731900490) (lf 6375989319) (lf 6375989319)) (node (lf 1040507) (lf 855785094336987158) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 126453166162006) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 109964048269376) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426865737) (lf 7010456377123196321800) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293467) (lf 855775195645329446) (lf 3293467) (lf 3293467))) (node (node (lf 1279072873654468620) (lf 136347495612440) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1581121) (lf 1116992771199778870) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 8191246156226359771144) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3260747) (lf 972886378143219782) (lf 3260747) (lf 3260747)))) (node (node (node (lf 872488965) (lf 85771235328024) (lf 872488965) (lf 872488965)) (node (lf 57727112241189) (lf 16643981352) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729259970569) (lf 9371972926716181774420) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007715) (lf 7969741118750436147220) (lf 1007715) (lf 1007715))) (node (node (lf 774704907479523466) (lf 14228217940) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11879702695) (lf 8412535047308448284716) (lf 11879702695) (lf 11879702695)) (node (lf 12396576851988690042896) (lf 5460866824533992112136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140204310257855) (lf 7969903249436533407766) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 117108525670533) (lf 954848888546885656) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104749883086422042) (lf 139651399532616) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14899888282) (lf 6272640657369000624136) (lf 14899888282) (lf 14899888282)) (node (lf 3457321) (lf 101166881767472) (lf 3457321) (lf 3457321))) (node (node (lf 6375596055) (lf 774704902915325980) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 8486529196882861523002) (lf 4765294659) (lf 4765294659)) (node (lf 131407143297191) (lf 6272559594774731063308) (lf 131407143297191) (lf 131407143297191)) (lf 3490133))) (node (node (node (lf 13221601413) (lf 126453166161944) (lf 13221601413) (lf 13221601413)) (node (lf 58827831861283) (lf 1026926274868150312) (lf 58827831861283) (lf 58827831861283)) (node (lf 119311039013001) (lf 855758703843328008) (lf 119311039013001) (lf 119311039013001)) (node (lf 958565) (lf 101165002719252) (lf 958565) (lf 958565))) (node (node (lf 1302667) (lf 100064886964278) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 8412670155297269645356) (lf 11879702701) (lf 11879702701)) (node (lf 1728659) (lf 6051198663690790535176) (lf 1728659) (lf 1728659)) (node (lf 3383707) (lf 747687705076613156) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 12482723864) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12684992669) (lf 868438) (lf 12684992669) (lf 12684992669)) (node (lf 17114587343) (lf 7305676339897124077576) (lf 17114587343) (lf 17114587343)) (node (lf 3408183) (lf 936856486981271620) (lf 3408183) (lf 3408183))) (node (node (lf 1581213) (lf 8412535038512355262492) (lf 1581213) (lf 1581213)) (node (lf 55531042086981) (lf 8486529200181396406336) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731139051561) (lf 828744804203675660) (lf 57731139051561) (lf 57731139051561)) (lf 3424613))) (node (node (node (lf 40133852274697) (lf 100059182333963) (lf 40133852274697) (lf 40133852274697)) (node (lf 11068532859376786243596) (lf 139646433067048) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51132727140421) (lf 1103512759985618956) (lf 51132727140421) (lf 51132727140421)) (node (lf 17114800375) (lf 6125057705276382412822) (lf 17114800375) (lf 17114800375))) (node (node (lf 5436219409) (lf 954873081494143048) (lf 5436219409) (lf 5436219409)) (node (lf 11437512780695877238806) (lf 12214517814) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232775720983) (lf 6272568599774962565128) (lf 52232775720983) (lf 52232775720983)) (node (lf 3293455) (lf 891802893152731172) (lf 3293455) (lf 3293455))) (node (node (lf 10404098780955983101962) (lf 954868679756480536) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 140200686117047) (lf 7379562420672666271798) (lf 140200686117047) (lf 140200686117047)) (node (lf 15504007363) (lf 1071957875511640072) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 7674737351848366751806) (lf 3547567) (lf 3547567))) (node (node (lf 12013887651) (lf 1116978477548535836) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1026930672914841672) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7315693613) (lf 828759097855049740) (lf 7315693613) (lf 7315693613)) (lf 3244399))))) (node (node (node (node (node (lf 155653) (lf 3482023) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 9150539909450900865052) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217785703672605851654) (lf 8486529204579442917448) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 891813890684928012) (lf 1957999) (lf 1957999))) (node (node (lf 79791760605869319544422404) (lf 9060401192) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 103915460059301) (lf 125351037157416) (lf 103915460059301) (lf 103915460059301)) (node (lf 100344827939109294114947084) (lf 765696606900404250) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16577781943) (lf 6494001593950499291158) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187977) (lf 1117002668079775816) (lf 1187977) (lf 1187977)) (node (lf 101717107859607) (lf 139650191573046) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426780905495) (lf 7305586267904576503816) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162391) (lf 7969786164642314584102) (lf 3162391) (lf 3162391))) (node (node (lf 102814874558611) (lf 109956934729752) (lf 102814874558611) (lf 102814874558611)) (node (lf 140200551866551) (lf 900819986804178998) (lf 140200551866551) (lf 140200551866551)) (node (lf 59930430971941) (lf 8191210127429340741640) (lf 59930430971941) (lf 59930430971941)) (node (lf 3162439) (lf 891820485338775620) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1204359) (lf 3441021) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1116987273641295912) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933703852103) (lf 7114244172) (lf 48933703852103) (lf 48933703852103)) (node (lf 16040730801) (lf 6272631656766815633428) (lf 16040730801) (lf 16040730801))) (node (node (lf 1155085) (lf 94567328989228) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 105564659515436) (lf 3288719403) (lf 3288719403)) (node (lf 14966989007) (lf 134706147819630) (lf 14966989007) (lf 14966989007)) (node (lf 1711434936395595868) (lf 1071957876451164182) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013723795) (lf 1035953267949748324) (lf 12013723795) (lf 12013723795)) (node (lf 136352328261814) (lf 126456722931776) (lf 136352328261814) (lf 136352328261814)) (node (lf 103972048106303450790821912) (lf 8191047997842755108872) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3195173) (lf 8781559997477323096102) (lf 3195173) (lf 3195173))) (node (node (lf 12684861595) (lf 10469310492) (lf 12684861595) (lf 12684861595)) (node (lf 106115691421873) (lf 7379562422871689527354) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 909801898499457032) (lf 56631493189671) (lf 56631493189671)) (lf 3457357))) (node (node (node (lf 2483134469) (lf 1138712) (lf 2483134469) (lf 2483134469)) (node (lf 57727649128485) (lf 1026920777309929512) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485877828) (lf 1117019159478976598) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2007267) (lf 7969759133148945661972) (lf 2007267) (lf 2007267))) (node (node (lf 385035) (lf 15436144742) (lf 385035) (lf 385035)) (node (lf 16040452267) (lf 7822320301741961707564) (lf 16040452267) (lf 16040452267)) (node (lf 1712329) (lf 6272523563778688778248) (lf 1712329) (lf 1712329)) (node (lf 140203706269886) (lf 6493992588950267789338) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 954848892909928580) (lf 5771690008) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 102816351084699) (lf 868428) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820701) (lf 7305658325498614562824) (lf 6241820701) (lf 6241820701)) (node (lf 3309867) (lf 7969885249331675054128) (lf 3309867) (lf 3309867))) (node (node (lf 1826975) (lf 109961632350236) (lf 1826975) (lf 1826975)) (node (lf 14161584323) (lf 9372062984415078187066) (lf 14161584323) (lf 14161584323)) (node (lf 1108012517094375590) (lf 7305577262904345001996) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178841))) (node (node (node (lf 73735) (lf 139647305891864) (lf 73735) (lf 73735)) (node (lf 783720904639398026) (lf 109956934729768) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 972891882211803272) (lf 134699302060040) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 2023543) (lf 882786897804951572) (lf 2023543) (lf 2023543))) (node (node (lf 1695879) (lf 102263910137914) (lf 1695879) (lf 1695879)) (node (lf 864788446912544912) (lf 8486529189186280128556) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 102762974726246480931749908) (lf 7010429355525432049672) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 3293449) (lf 7969759141945038684196) (lf 3293449) (lf 3293449))) (node (node (lf 100066162565254) (lf 704536) (lf 100066162565254) (lf 100066162565254)) (node (lf 69823350956087) (lf 136354743648356) (lf 69823350956087) (lf 69823350956087)) (node (lf 1827033) (lf 7305703361494888349704) (lf 1827033) (lf 1827033)) (node (lf 3440955) (lf 108864000032838) (lf 3440955) (lf 3440955))) (node (node (lf 2885984291) (lf 7822284264148849655836) (lf 2885984291) (lf 2885984291)) (node (lf 117111478853827) (lf 1026930672914759752) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930564976683) (lf 6051225687487578062860) (lf 59930564976683) (lf 59930564976683)) (lf 3408231)))) (node (node (node (node (lf 286731) (lf 3375481) (lf 286731) (lf 286731)) (node (lf 125905692565637) (lf 1116978477548617756) (lf 125905692565637) (lf 125905692565637)) (node (lf 127007486189767) (lf 1035937872572366920) (lf 127007486189767) (lf 127007486189767)) (node (lf 13503584176538449985582) (lf 1071957875780075532) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 900799099506311300) (lf 9329000488) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390243469) (lf 1035953265466703912) (lf 97318390243469) (lf 97318390243469)) (node (lf 5436465227) (lf 1103490771497566246) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583256) (lf 7305658333195195957270) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1712273) (lf 9329000524) (lf 1712273) (lf 1712273)) (node (lf 105015642841239) (lf 116560715481146) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777753) (lf 8191029983444245594120) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 891813892429758502) (lf 3293463) (lf 3293463))) (node (node (lf 12550660251) (lf 116553870311448) (lf 12550660251) (lf 12550660251)) (node (lf 140200551833759) (lf 954863182198439990) (lf 140200551833759) (lf 140200551833759)) (node (lf 107598678076771388835266596) (lf 7674728314962298044424) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293511) (lf 972885278631592004) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 13422362664) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166964745) (lf 126450951569484) (lf 48933166964745) (lf 48933166964745)) (node (lf 130857723101360) (lf 7305649324896429572116) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 42334217805837) (lf 12214951990) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 11543429164) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 134703328591940) (lf 16040714443) (lf 16040714443)) (node (lf 16376496316) (lf 855766399552307222) (lf 16376496316) (lf 16376496316))) (node (node (lf 7748434236364146507923) (lf 126453166194790) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16644571321) (lf 13422395464) (lf 16644571321) (lf 16644571321)) (node (lf 16711885001) (lf 828752500516749320) (lf 16711885001) (lf 16711885001)) (node (lf 3211559) (lf 855785095679164458) (lf 3211559) (lf 3211559))) (node (node (lf 12684861581) (lf 85767678656540) (lf 12684861581) (lf 12684861581)) (node (lf 12953575601) (lf 7822320309438543102010) (lf 12953575601) (lf 12953575601)) (node (lf 108203214782563847118798886) (lf 8191327221019652587528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3211601))) (node (node (node (lf 4630814725) (lf 109960491499544) (lf 4630814725) (lf 4630814725)) (node (lf 10920940888539839889416) (lf 900822184887795752) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 110514274869385) (lf 9150621013826612281444) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 7969786154746709934100) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 1138794) (lf 647215) (lf 647215)) (node (lf 8781505959783715651750) (lf 9150485875051465343020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728595) (lf 7231754255613330292744) (lf 1728595) (lf 1728595)) (node (lf 3227907) (lf 7674737332057157451802) (lf 3227907) (lf 3227907))) (node (node (lf 30238650343447) (lf 139646432772120) (lf 30238650343447) (lf 30238650343447)) (node (lf 846779546229620890) (lf 125358553464916) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1576312102153994270) (lf 8191102041038283653128) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3522861) (lf 909831590682116158) (lf 3522861) (lf 3522861))) (node (node (lf 12819095703) (lf 125354795368476) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 8412616123096857378880) (lf 15235342531) (lf 15235342531)) (node (lf 57731273498697) (lf 8191020978444014092300) (lf 57731273498697) (lf 57731273498697)) (lf 3277151))) (node (node (node (lf 1122439) (lf 819740903416971292) (lf 1122439) (lf 1122439)) (node (lf 1417261) (lf 1117002666804314152) (lf 1417261) (lf 1417261)) (node (lf 12175328513094792527882) (lf 1103475376589717516) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 891794097059708948) (lf 8121147447) (lf 8121147447))) (node (node (lf 7600842271574581133446) (lf 1035930178205564986) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12282388627) (lf 9150620983040286703660) (lf 12282388627) (lf 12282388627)) (node (lf 117112149942421) (lf 7674512142180183867400) (lf 117112149942421) (lf 117112149942421)) (node (lf 3244301) (lf 7453277329477995986980) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 16643981336) (lf 48929945346057) (lf 48929945346057)) (node (lf 69823216705567) (lf 139653412798566) (lf 69823216705567) (lf 69823216705567)) (node (lf 1859683) (lf 882806691161735176) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 972891881070067792) (lf 3277119) (lf 3277119))) (node (node (lf 11208532131) (lf 8486403079600620503068) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 1144024264971223112) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261412394) (lf 7969732107153134878732) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3309929)))) (node (node (node (node (lf 548899) (lf 3473785) (lf 548899) (lf 548899)) (node (lf 125355399856260) (lf 11543085096) (lf 125355399856260) (lf 125355399856260)) (node (lf 1035937878814244998) (lf 9372062992111659581512) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911055) (lf 6124994653782087483412) (lf 16040911055) (lf 16040911055))) (node (node (lf 106507) (lf 139647305891880) (lf 106507) (lf 106507)) (node (lf 130303739076749) (lf 126450951569448) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302214727) (lf 134703329247300) (lf 5302214727) (lf 5302214727)) (node (lf 136905708437688) (lf 6494019608349008805910) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1812111379) (lf 1117009265149542484) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 12483117114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882121) (lf 6272586614173472079880) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 116555346771992) (lf 15944730714125) (lf 15944730714125)) (node (lf 9371810785588751483038) (lf 8486457137089800208438) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1099008066820260004) (lf 7453376393276635529224) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3162443) (lf 8191291226307494019142) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597603) (lf 3539327) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 15301640232) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535120437257) (lf 1117009263874195540) (lf 44535120437257) (lf 44535120437257)) (node (lf 974947) (lf 6494001592850987663380) (lf 974947) (lf 974947))) (node (node (lf 6346382602072256233604) (lf 12886040640) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449468967) (lf 136350985551916) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1103512763877933126) (lf 1712209) (lf 1712209)) (node (lf 14093884496544902529086) (lf 7969885235038023893014) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 83418980732527781374738436) (lf 139647305891946) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11585104751532957909034) (lf 126457259802696) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 14966939803) (lf 7969732104954111623176) (lf 14966939803) (lf 14966939803)) (node (lf 3326247) (lf 8781505956480817807402) (lf 3326247) (lf 3326247))) (node (node (lf 4228112411) (lf 1144000075715117084) (lf 4228112411) (lf 4228112411)) (node (lf 12953526449) (lf 1035930175722324026) (lf 12953526449) (lf 12953526449)) (node (lf 127008828350631) (lf 5682263784414951669772) (lf 127008828350631) (lf 127008828350631)) (lf 3391829))) (node (node (node (lf 13221568645) (lf 9060401176) (lf 13221568645) (lf 13221568645)) (node (lf 58826892337187) (lf 1116994970222805032) (lf 58826892337187) (lf 58826892337187)) (node (lf 119311039013061) (lf 9372063008604333998182) (lf 119311039013061) (lf 119311039013061)) (node (lf 1728691) (lf 891813891221798932) (lf 1728691) (lf 1728691))) (node (node (lf 1302673) (lf 837769595577647158) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 94565114150956) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14295916739) (lf 8190984947447971807240) (lf 14295916739) (lf 14295916739)) (node (lf 3350935) (lf 7010510435711887654948) (lf 3350935) (lf 3350935))) (node (node (lf 84023517438318590189256710) (lf 94563771711512) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685107357) (lf 139652204838996) (lf 12685107357) (lf 12685107357)) (node (lf 1827023) (lf 828755799051681800) (lf 1827023) (lf 1827023)) (node (lf 3309873) (lf 1071961177267748926) (lf 3309873) (lf 3309873))) (node (node (lf 1581215) (lf 139648446742556) (lf 1581215) (lf 1581215)) (node (lf 46734412161093) (lf 954868679890862144) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273269289) (lf 6124994649384040972300) (lf 57731273269289) (lf 57731273269289)) (lf 3514795))) (node (node (node (lf 1122313) (lf 94567328481320) (lf 1122313) (lf 1122313)) (node (lf 26941055082509) (lf 125351037075496) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132458688581) (lf 1103496267310956556) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986798679) (lf 999880488116797460) (lf 7986798679) (lf 7986798679))) (node (node (lf 5435957261) (lf 1026926277485690944) (lf 5435957261) (lf 5435957261)) (node (lf 34638307581975) (lf 109963377180726) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098995421161226388) (lf 5682272789415183171592) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3211535) (lf 101166076461092) (lf 3211535) (lf 3211535))) (node (node (lf 1261056275853246472) (lf 1116992771199516696) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 106115691405495) (lf 7379535399074901999670) (lf 106115691405495) (lf 106115691405495)) (node (lf 15504023779) (lf 972878683709308936) (lf 15504023779) (lf 15504023779)) (node (lf 3408193) (lf 1071978769453793374) (lf 3408193) (lf 3408193))) (node (node (lf 11476983971) (lf 954848888547278876) (lf 11476983971) (lf 11476983971)) (node (lf 954873085387358340) (lf 954873079279550536) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742797) (lf 747674510937079820) (lf 7315742797) (lf 7315742797)) (lf 3441003)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 94563100622888) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 116555346772044) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203773452495) (lf 7010438369321756573716) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1155211) (lf 954857688331354156) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 139646433312808) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731143) (lf 134704134553680) (lf 7449731143) (lf 7449731143)) (node (lf 1007723) (lf 891813891356016662) (lf 1007723) (lf 1007723))) (node (node (lf 10403094675) (lf 9329000534) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 12885524544) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48933972287513) (lf 7231817306008113594376) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326235) (lf 7453376409769309945894) (lf 3326235) (lf 3326235))) (node (node (lf 10478164980977407000588) (lf 1035953265466703896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 8486529194683838267446) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892455) (lf 891787499989942280) (lf 1892455) (lf 1892455)) (node (lf 3293515) (lf 999907975907491910) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409359877) (lf 9328459800) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663433) (lf 17046683688) (lf 26940786663433) (lf 26940786663433)) (node (lf 57730333810761) (lf 9372062998708729348180) (lf 57730333810761) (lf 57730333810761)) (node (lf 811091) (lf 747678908983590932) (lf 811091) (lf 811091))) (node (node (lf 774704907278172292) (lf 1106006) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819243183) (lf 7379535393577343860780) (lf 12819243183) (lf 12819243183)) (node (lf 1513254010252492816) (lf 5534653800828964536328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 140203773386943) (lf 7969930271034297679894) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 85771907383428) (lf 85767678558232) (lf 85771907383428) (lf 85771907383428)) (node (lf 105016045559979) (lf 14227767372) (lf 105016045559979) (lf 105016045559979)) (node (lf 14899822746) (lf 6494001586253917896712) (lf 14899822746) (lf 14899822746)) (node (lf 3162411) (lf 1071957878195994672) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 7822194192156302082076) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 1026922976736215098) (lf 5033730115) (lf 5033730115)) (node (lf 135805189808295) (lf 6493920523659648335884) (lf 135805189808295) (lf 135805189808295)) (lf 3359063))) (node (node (node (lf 11074183301) (lf 9329000472) (lf 11074183301) (lf 11074183301)) (node (lf 90067113590792198824411146) (lf 1035933474257109032) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 972891882211819716) (lf 1103489669972656136) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 958549) (lf 7969849205141493235732) (lf 958549) (lf 958549))) (node (node (lf 1433739) (lf 1035927979182309430) (lf 1433739) (lf 1433739)) (node (lf 12953460911) (lf 954857686116761644) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 6124985639985762959368) (lf 1744981) (lf 1744981)) (node (lf 3178761) (lf 6494019616045590200356) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 12885426200) (lf 100615985488019) (lf 100615985488019)) (node (lf 864795044787617948) (lf 16643981398) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 17114587295) (lf 7453250292487068925960) (lf 17114587295) (lf 17114587295)) (node (lf 3424567) (lf 972885284000301124) (lf 3424567) (lf 3424567))) (node (node (lf 1581201) (lf 9150404801462079504412) (lf 1581201) (lf 1581201)) (node (lf 97926090784102505085681668) (lf 9371972915721065496640) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 66527500509225) (lf 7231799293808627335180) (lf 66527500509225) (lf 66527500509225)) (lf 3457381))) (node (node (node (lf 40134926082057) (lf 102263909990440) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292645) (lf 1026937269984591912) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388872717) (lf 1103472078591655956) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 6272631657866327261206) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731940489) (lf 109960223178824) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957927) (lf 125356540198966) (lf 101717107957927) (lf 101717107957927)) (node (lf 48934106488855) (lf 6493929528659879837704) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326223) (lf 1071946878650482724) (lf 3326223) (lf 3326223))) (node (node (lf 10404224882845128286218) (lf 105558888153112) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 140200686117039) (lf 8412580088802280210486) (lf 140200686117039) (lf 140200686117039)) (node (lf 15504007331) (lf 7231979435594699227144) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 891817186803892286) (lf 3178821) (lf 3178821))) (node (node (lf 15235113123) (lf 1144000075715411996) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276696404100) (lf 1035937872303800392) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315497005) (lf 7969786150348663422988) (lf 7315497005) (lf 7315497005)) (lf 3260783))))) (node (node (node (node (node (lf 286725) (lf 3359091) (lf 286725) (lf 286725)) (node (lf 10773096719422698307588) (lf 9371900838335818137628) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 98531217821732469624815622) (lf 1026930673317609544) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 69826438324327) (lf 909828289194442764) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 79791760605869320014209030) (lf 125353654517800) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 130303739125925) (lf 126450683002920) (lf 130303739125925) (lf 130303739125925)) (node (lf 100344827939107644646129676) (lf 134702523695130) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 1144024265575612488) (lf 11879456905) (lf 11879456905)) (node (lf 135802102669479) (lf 105565599039546) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 7453160220494521352200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211543) (lf 792724800862027814) (lf 3211543) (lf 3211543))) (node (node (lf 10537361555) (lf 1026930672914726936) (lf 10537361555) (lf 10537361555)) (node (lf 140200551866543) (lf 8412616117599299239990) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731139018789) (lf 8781505937789120135176) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 7969930296323065118788) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1335431) (lf 3473789) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 12214255656) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874311) (lf 1035953265466703948) (lf 57729796874311) (lf 57729796874311)) (node (lf 15906513073) (lf 6493992585651732906004) (lf 15906513073) (lf 15906513073))) (node (node (lf 24740957921293) (lf 1116987274916986924) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719399) (lf 109962706092076) (lf 3288719399) (lf 3288719399)) (node (lf 16040730831) (lf 1103490773510832196) (lf 16040730831) (lf 16040730831)) (node (lf 2007277) (lf 7305766419586253045782) (lf 2007277) (lf 2007277))) (node (node (lf 14161207443) (lf 1117018061242564708) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 12885770304) (lf 136352328261814) (lf 136352328261814)) (node (lf 14564368585) (lf 6125057697579801018376) (lf 14564368585) (lf 14564368585)) (node (lf 3227941) (lf 972868785957175334) (lf 3227941) (lf 3227941))) (node (node (lf 103914386186389) (lf 900805692213231644) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575613) (lf 8412580091001303466042) (lf 12953575613) (lf 12953575613)) (node (lf 61029808136231) (lf 7969930263337716285448) (lf 61029808136231) (lf 61029808136231)) (lf 3490125))) (node (node (node (lf 4630618117) (lf 100064886702104) (lf 4630618117) (lf 4630618117)) (node (lf 57727112224777) (lf 1116992771199516712) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527523827993837576) (lf 1144040757645852758) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2007251) (lf 828759098391920660) (lf 2007251) (lf 2007251))) (node (node (lf 385031) (lf 15435874315) (lf 385031) (lf 385031)) (node (lf 12819226791) (lf 900814489246040108) (lf 12819226791) (lf 12819226791)) (node (lf 14027399313) (lf 6493884492663606050824) (lf 14027399313) (lf 14027399313)) (node (lf 1148553160883421374) (lf 828753601236353050) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 116558702747780) (lf 125351036780568) (lf 116558702747780) (lf 116558702747780)) (node (lf 855787295844221098) (lf 16643981388) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241755165) (lf 7453232278088559411208) (lf 6241755165) (lf 6241755165)) (node (lf 3326251) (lf 891809490222497840) (lf 3326251) (lf 3326251))) (node (node (lf 10671579287) (lf 10469605404) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 900825483691229248) (lf 15235326147) (lf 15235326147)) (node (lf 1108016365720617126) (lf 7453151215494289850380) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3277145))) (node (node (node (lf 188423) (lf 85771235426332) (lf 188423) (lf 188423)) (node (lf 837765199746654346) (lf 1026930672914726952) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1663051) (lf 666609718516678668) (lf 1663051) (lf 1663051)) (node (lf 8523817079) (lf 7674737328758622568468) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433759) (lf 954865384912748602) (lf 1433759) (lf 1433759)) (node (lf 3959873587) (lf 1026915280154820652) (lf 3959873587) (lf 3959873587)) (node (lf 102762974726248130400518164) (lf 7231790284410349322248) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 3326217) (lf 828759099465662500) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 15301640216) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956063) (lf 139653278580836) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827025) (lf 7969786148149640167432) (lf 1827025) (lf 1827025)) (node (lf 3473723) (lf 1071965575314260038) (lf 3473723) (lf 3473723))) (node (node (lf 2886000675) (lf 900805692481929244) (lf 2886000675) (lf 2886000675)) (node (lf 125907571876035) (lf 1035937872303718472) (lf 125907571876035) (lf 125907571876035)) (node (lf 61030076604459) (lf 6493992581253686394892) (lf 61030076604459) (lf 61030076604459)) (lf 3424615)))) (node (node (node (node (lf 548875) (lf 3408249) (lf 548875) (lf 548875)) (node (lf 94569074278532) (lf 8486529180390187106332) (lf 94569074278532) (lf 94569074278532)) (node (lf 127007486173379) (lf 9150620998433449492552) (lf 127007486173379) (lf 127007486173379)) (node (lf 13503584176538181550126) (lf 7231979437793722482700) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 109960827576454) (lf 136348502523944) (lf 109960827576454) (lf 109960827576454)) (node (lf 103915728511117) (lf 125351439925288) (lf 103915728511117) (lf 103915728511117)) (node (lf 5436465223) (lf 1103512761730449446) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988130267224) (lf 7674593214670058078230) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14027202705) (lf 136348770959436) (lf 14027202705) (lf 14027202705)) (node (lf 105015642742935) (lf 12482953274) (lf 105015642742935) (lf 105015642742935)) (node (lf 48934106603593) (lf 675614717875765256) (lf 48934106603593) (lf 48934106603593)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 12550627475) (lf 5771984920) (lf 12550627475) (lf 12550627475)) (node (lf 7084410014100092207262) (lf 1026920777310109750) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 107598678076773038304034852) (lf 7969876220142187741192) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3342663) (lf 909835983359918150) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 622632) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57729259986953) (lf 139646433312844) (lf 57729259986953) (lf 57729259986953)) (node (lf 15973613744) (lf 7674584206371291693076) (lf 15973613744) (lf 15973613744))) (node (node (lf 80999653353768227677749252) (lf 12483354682) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 125355869110316) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1103496271203270726) (lf 14966972615) (lf 14966972615)) (node (lf 2089087) (lf 7453367393773962166294) (lf 2089087) (lf 2089087))) (node (node (lf 1220629) (lf 1117019160754192486) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 116561655005256) (lf 1531963) (lf 1531963)) (node (lf 136354006204616) (lf 7010501413119470108680) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227943) (lf 101166479114282) (lf 3227943) (lf 3227943))) (node (node (lf 846763051944411276) (lf 1026906483658653724) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115557171377) (lf 8412616119798322495546) (lf 106115557171377) (lf 106115557171377)) (node (lf 108203214755541699262988326) (lf 972852293282758664) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3244369))) (node (node (node (lf 9463472261) (lf 9060319256) (lf 9463472261) (lf 9463472261)) (node (lf 10920940892388331929608) (lf 1026922976333217832) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 119311039013063) (lf 9371981942711529554020) (lf 119311039013063) (lf 119311039013063)) (node (lf 2023603) (lf 792714905257377812) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 16644104312) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 954857684640301100) (lf 1450033) (lf 1450033)) (node (lf 5839167571) (lf 7305541231908302716936) (lf 5839167571) (lf 5839167571)) (node (lf 3252619) (lf 6272640672762163413028) (lf 3252619) (lf 3252619))) (node (node (lf 47830836387863) (lf 11543085080) (lf 47830836387863) (lf 47830836387863)) (node (lf 855786745484361882) (lf 126458065109076) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1576329145188204574) (lf 747672311913824264) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801))) (node (node (lf 14966579351) (lf 126454307012636) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 9150485886046581620800) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 666609717644263436) (lf 57731273498665) (lf 57731273498665)) (lf 3293535))) (node (node (node (lf 1237127) (lf 837755301926486044) (lf 1237127) (lf 1237127)) (node (lf 26941055131685) (lf 1144024264971190312) (lf 26941055131685) (lf 26941055131685)) (node (lf 113263322349706) (lf 134702523580428) (lf 113263322349706) (lf 113263322349706)) (node (lf 8523800679) (lf 7674755343157132083220) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187857) (lf 102263910383674) (lf 1187857) (lf 1187857)) (node (lf 12550824099) (lf 1116987273641803820) (lf 12550824099) (lf 12550824099)) (node (lf 119311307415701) (lf 7969660047360073564168) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260685) (lf 7969786163542802956324) (lf 3260685) (lf 3260685))) (node (node (lf 48929945329673) (lf 17046683672) (lf 48929945329673) (lf 48929945329673)) (node (lf 96111964126363120197550110) (lf 16643981418) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 891813890416492552) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 114361558171728) (lf 3309887) (lf 3309887))) (node (node (lf 11476967587) (lf 900805694495195164) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 954873077937373256) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288167125515646877738) (lf 738667311682322444) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3342697)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506553) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 819749693805658152) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177416278150) (lf 116554004594764) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040911023) (lf 6272568606372032331796) (lf 16040911023) (lf 16040911023))) (node (node (lf 221195) (lf 11543863340) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 1117019159478976552) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6375989323) (lf 134703463465030) (lf 6375989323) (lf 6375989323)) (node (lf 1121531563521802424) (lf 828755799991205910) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812127763) (lf 1144030862913814612) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106505241) (lf 6493947543058389352456) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244315) (lf 101166210678822) (lf 3244315) (lf 3244315))) (node (node (lf 51129237069837) (lf 1117009263874179096) (lf 51129237069837) (lf 51129237069837)) (node (lf 9371810785588483047582) (lf 9150539923744552026166) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1099004218327990436) (lf 7674737322161552801800) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 936857581124190278) (lf 3195211) (lf 3195211)))) (node (node (node (lf 7158066364012550996100) (lf 9059893259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663461) (lf 15435874344) (lf 26940786663461) (lf 26940786663461)) (node (lf 57730333745221) (lf 1144030862041071700) (lf 57730333745221) (lf 57730333745221)) (node (lf 974931) (lf 828753600833699860) (lf 974931) (lf 974931))) (node (node (lf 702640716170477700) (lf 13422878792) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449600047) (lf 139649520484396) (lf 7449600047) (lf 7449600047)) (node (lf 44535388905489) (lf 134704133898320) (lf 44535388905489) (lf 44535388905489)) (node (lf 14093884496544902398014) (lf 891795196571336726) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182981044251920580612) (lf 10469212184) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11585104751532957909018) (lf 13422641224) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14161633435) (lf 8191093033839028895752) (lf 14161633435) (lf 14161633435)) (node (lf 3375401) (lf 891806191687614506) (lf 3375401) (lf 3375401))) (node (node (lf 6375596059) (lf 94568469331996) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 102261695545402) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 135805726941383) (lf 6051198665889813790732) (lf 135805726941383) (lf 135805726941383)) (lf 3424597))) (node (node (node (lf 10000375941) (lf 9328836632) (lf 10000375941) (lf 10000375941)) (node (lf 58827831877675) (lf 1144016568389681192) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912455598217) (lf 1144050653250650218) (lf 114912455598217) (lf 114912455598217)) (node (lf 1108019663920054450) (lf 936849887495585812) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1433745) (lf 900819990092513334) (lf 1433745) (lf 1433745)) (node (lf 11215841098488869093392) (lf 1144008871808434220) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14295916691) (lf 630578721601978376) (lf 14295916691) (lf 14295916691)) (node (lf 3514795) (lf 7305658340891777351716) (lf 3514795) (lf 3514795))) (node (node (lf 84023517546404981246148614) (lf 1035922479140667416) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12953559213) (lf 15301640278) (lf 12953559213) (lf 12953559213)) (node (lf 2089183) (lf 7010528434717234380808) (lf 2089183) (lf 2089183)) (node (lf 3326257) (lf 891820490707484740) (lf 3326257) (lf 3326257))) (node (node (lf 12953297041) (lf 819740899189112860) (lf 12953297041) (lf 12953297041)) (node (lf 55530505183301) (lf 9150539929242110165056) (lf 55530505183301) (lf 55530505183301)) (node (lf 66527500738633) (lf 6272568601973985820684) (lf 66527500738633) (lf 66527500738633)) (lf 3375461))) (node (node (node (lf 40133852209157) (lf 1105960) (lf 40133852209157) (lf 40133852209157)) (node (lf 11068532859376786292772) (lf 126450682921000) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 42336231399437) (lf 972854493581082636) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 7010456384819777716246) (lf 7986798647) (lf 7986798647))) (node (node (lf 3288473609) (lf 1035933476740448320) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 12214435894) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098997070629994644) (lf 6051207670890045292552) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3244303) (lf 1071957877390688292) (lf 3244303) (lf 3244303))) (node (node (lf 1269787) (lf 1035930175722176536) (lf 1269787) (lf 1269787)) (node (lf 140200686117051) (lf 8412553067204515938358) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789635) (lf 999900281473581064) (lf 15369789635) (lf 15369789635)) (node (lf 3440961) (lf 130854232637544) (lf 3440961) (lf 3440961))) (node (node (lf 12013854883) (lf 1026906483658948636) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 9150539933640156676168) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7315742765) (lf 828755799320117260) (lf 7315742765) (lf 7315742765)) (lf 3457387)))) (node (node (node (node (lf 1335429) (lf 3375485) (lf 1335429) (lf 1335429)) (node (lf 56628540203047) (lf 94563771711528) (lf 56628540203047) (lf 56628540203047)) (node (lf 48933166964805) (lf 1117009263874179148) (lf 48933166964805) (lf 48933166964805)) (node (lf 1144045712428351662) (lf 7231799298206673846292) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1269899) (lf 94567328825388) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 1144050653250650152) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 7449862223) (lf 134704671424600) (lf 7449862223) (lf 7449862223)) (node (lf 1007675) (lf 936849887629803542) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 136348502523990) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 116561118134336) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865689) (lf 7305604282303086018568) (lf 66526426865689) (lf 66526426865689)) (node (lf 3440925) (lf 7674737338654227218470) (lf 3440925) (lf 3440925))) (node (node (lf 1279072873654419468) (lf 1144039658134208536) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475369022) (lf 1026920777712959542) (lf 21475369022) (lf 21475369022)) (node (lf 61029942616135) (lf 8781541966586139164680) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 1071965570348154950) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483101701) (lf 94567328481304) (lf 2483101701) (lf 2483101701)) (node (lf 57727649128487) (lf 837769590141796392) (lf 57727649128487) (lf 57727649128487)) (node (lf 48933703852041) (lf 1035953265466703958) (lf 48933703852041) (lf 48933703852041)) (node (lf 679987) (lf 6494019607249497178132) (lf 679987) (lf 679987))) (node (node (lf 253969) (lf 704523) (lf 253969) (lf 253969)) (node (lf 16040468655) (lf 837764094462738476) (lf 16040468655) (lf 16040468655)) (node (lf 14027448521) (lf 5682227753418909384712) (lf 14027448521) (lf 14027448521)) (node (lf 140204243271902) (lf 936831192845123606) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 954848892909928580) (lf 94560953106456) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015911276715) (lf 704588) (lf 105015911276715) (lf 105015911276715)) (node (lf 14094516378) (lf 828753600028393480) (lf 14094516378) (lf 14094516378)) (node (lf 3195179) (lf 7305793455477668479024) (lf 3195179) (lf 3195179))) (node (node (lf 1302683) (lf 100066027552796) (lf 1302683) (lf 1302683)) (node (lf 5033746499) (lf 9371972912422530613306) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846534) (lf 828743704692031500) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408215))) (node (node (node (lf 13221666949) (lf 136348502523928) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1144019866924613672) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936859236700815496) (lf 1103490769484300296) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2040053) (lf 7305793440084505690132) (lf 2040053) (lf 2040053))) (node (node (lf 1695883) (lf 100064887128118) (lf 1695883) (lf 1695883)) (node (lf 12953460909) (lf 9150539918246993887276) (lf 12953460909) (lf 12953460909)) (node (lf 48933972254741) (lf 6272559592575707807752) (lf 48933972254741) (lf 48933972254741)) (node (lf 3211529) (lf 828755800930730020) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 13422362648) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1564735) (lf 17046683734) (lf 1564735) (lf 1564735)) (node (lf 17114587343) (lf 8191120055436793167880) (lf 17114587343) (lf 17114587343)) (node (lf 3522871) (lf 107764488405060) (lf 3522871) (lf 3522871))) (node (node (lf 105563720745104) (lf 8412553052910864777244) (lf 105563720745104) (lf 105563720745104)) (node (lf 97926681079912863791333380) (lf 9372062987713613070400) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282196222757368004680) (lf 7453160222693544607756) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3506533))) (node (node (node (lf 79790579942186610048679940) (lf 105562444922920) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 103915728511147) (lf 1035944469373550632) (lf 103915728511147) (lf 103915728511147)) (node (lf 51132727140365) (lf 134702523645972) (lf 51132727140365) (lf 51132727140365)) (node (lf 16712130743) (lf 6493992586751244533782) (lf 16712130743) (lf 16712130743))) (node (node (lf 1187981) (lf 109960491614280) (lf 1187981) (lf 1187981)) (node (lf 101717107957911) (lf 126456051843126) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232641470535) (lf 828744803935240200) (lf 52232641470535) (lf 52232641470535)) (node (lf 3178773) (lf 828755801064947750) (lf 3178773) (lf 3178773))) (node (node (lf 10404224882845061103626) (lf 1116998268757737496) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200686117023) (lf 9150449851752004452406) (lf 140200686117023) (lf 140200686117023)) (node (lf 1035953273856082082) (lf 7305766411889671651336) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 7674737355146901635140) (lf 3195205) (lf 3195205))) (node (node (lf 8338730055520019054755) (lf 8412670146501176623132) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 109958277021768) (lf 1630279) (lf 1630279)) (node (lf 1941733) (lf 792710507210866700) (lf 1941733) (lf 1941733)) (lf 3285391))))))
set_option maxRecDepth 524288 in
private def p33711 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x33c379881b0dba020c0038218a21f0b840765079819e41e40aa510d888223e2885c30f07312ed63038bb4a21301c415d80eca20f10d425c5103836a025c881510585ea1cca881c11722030bd484050ff8b02084a87ec03b01651bee06786fb0fa2200430750eb81ee125487550f9891a01941df90f8a1f7019487cc429080943de07b849b0b4643aa87ac0cf0dee1b8404146fd8dfa033a879c6b106e543c62f3846ca1df0bcc11650ed8dc21eba875c249085e1b3e03286cea1d31bcc06742198432088a404c8231012190251fc363147d439e1e084ef07e9439602e813ca1c7019411c803f00fd43863708752a1070194020843b01014166358860e8e67019484187d10e660884008800720b1420e03286e50e1a420a839d07304490dc635883708edb1ffc3b65061802e033c83086ca8e8b1f443a250df8236436a86ec2bf0c3d058e0378162a1b701bc0e78160a1af01bc08d90d68f03202c3c050d980de435e0e081608f1f1dc43c746d58daa033a37ac6f5019d418e19880cf20c605e286ac3b50659434e15f8628a1a342bc1d1506d83da41b2867c6870651432e03280f121954336343832ca19702bc04090c98dc21bb2863c11702a50976198825ca18b0cb418c504380e2410a861c2bd0729430604c825ca147196485150bf85a60e8a85ec363073942ee418876390461d8a85cc06d00a23ec285bc3b5063142d63d887710de1104603984a307821042859c101051a0b9205ac09d02020a3405a50b180a63f6a857c8110eed42b609889d0a1570aec11650a98d16429e352880f1046208239dc8050e754296037811b02c51b5e36b87baa0870aec82150a38cce1a2a850d07b0e81427e302862a9023204c408509d8df6033a3dac8230f69426e0e48398a133172c7dd509785ce0dac19b504581fe4112416c82f105a40c2380c701103a1b7a84ac4a701d91cf640d873ca127079c2d382268e5f202c39746e190161b820b2c06f02c9423e034823d211d420603380cf20f2056a3b0c82f0ec102e604e80b88e7f1cfc84082d6a1230144045508f807a01fa375c81d0dd53efe82482d68db719043528fbf100d1ade36d86b6a11b196436d9030a0a3162c32090510fad02d602c80b4a10f1cb483bc81d0e7d41ce83b872e8e5701a484346d58de6206c37446d38f1e033c36a86fc8d931cac39986c90da61b743c690728f131bdc06746cf819e1bcc37b86c90d9e1b743c49073a0e6020a845c0cf080a1bdc844c80b0f11421e0f38222a10b0efc281840aa10701fc0028152a10320743a8507f814641f625080eca0eb41d4067507b90161c2283cc70920ef202c37b50758df23fb40a947558da61d52839c009080941c63038ab0a08b02740d490448e0b206c382506f80fe411e06790470db941b6163906b80e20c0411647198ffe1c62834c09d016d415682a872aa0cf06cc0a9506590361caa38ac81d0e291e1640d8784a0c71c54830c81d0de9417e06a82e4a0bb03f4044505b8236057a385c70b0ffe1cc282cc15300fe415e382905590361b72829c81d0e0141464178806a09f1b4c39947f390461fca10cc733019e1b4c37d42118422007c10c504d83ce0882825c2d52093033c3a7904790361bca822c0570169410e0f6822ca08313bc0a1503f80e60f0420a503d804240ee01a820e9f8f01547e350398cde40de35a86db905a1b6c40fc81f0d493ec608280888727199c7d843918726039c1c8475f8c261b0236cc6d90ebd40d60fb81f90cad1a4e32f852b0d251b5e36b8816a06719a42e88688a063199c811502f8d921eac25d502d8cea1004283502b896a18b2814c67f0cbe0c8434b41f183e200da813c6730d6d40961cf82f90ee61d664178758a0471a6c35b5021896a18a2346c6590d19407e0a882f88e3f1c7c3dbc8130f6d407633d86c09a3335ac6aa83311a311c4636b8710a03701f428b8d0aa033042c17250178cbe1a4a80ac1511d69404e28390118f661ef641787bc8aff15fc32b42dd85c60b74076457f806200cc2bf500f83fa0b14132500d8586098a805c2c104c9402633084f0a00f197428784cf09c1401600e803307e9400e1a4834d014207bc1618264850b07bc1428262a00301b408380889fff29c460f85d918313ff609e8031042900060038001054e088c7fdc2d70e56206c3a74ff986a60d327fbc3570d593fd621e84251b393fce0398410811701b4082808a9fe300240028001091e109427e840302aa3fbe3c58fed8ffe1c2a7f5c0df01ca00da7f4c6a50fb6204c41241f183e207cc32b4fe780e612a42084fe580e61a4c33e84189fc701b4086845b01153f8608281c103bd3f7e3148631057e3f7625980ec9fb704147ecc06d01113f5e0828fd580da116404546998a5a1a627e9c65f0d313f4632f867b0d2d3f3e036810701193f3625c878510361eaa7e5c4a300e611241e084129f9301b4251845108253f1e036810908ae022a7e2c4a308a210427e1c6a5073a208441187749f830d6c3564fbf905e207a7dec2c504cd3eee32c868b0b163ee640787d990461f627dbc6a50e9620144134fb58b763e8a7d9c4bf098e03b27d8c68b0d6a3ebe4068fad905e20b27d5c6590cd614643464fa98cb219b43464fa789aa135c01b4fa58d3e0b9c1b083349f4707d416082349f43087412546898cb21a22222c4010889) (ReplayFast.packedGroup 6 0xaf41d48303071d46361ca839706aa46328b0c2ad03ce02640348789213a1cbc3a29160a3330afc172512d80de44b28cbc0e703bd465615887888c4f189c3565193803241a28c8c05720d1461e0808059230d463e0e181dea31b0ba41a6518b86b6180414f5189857a07448925187851a02e27eec1d11fb946161dd8402a30701841fa513b839a01bc89d431182c200cc7f9430d86220c3432b5181854e16843054fdd85963f728bfc4af082d45f61e084af1fe545ee23e80b0a1cf017c873517989463fca14ac1551fda005a149c29505261ab28bbc761103d45d61e08ff2a2e70f041fa5171842e00d41fb516f8faa1bf436e878f010645b60048402a2d7197c35651698d5618c27fdc2a70b42178e7fd8222880f088c39687350efe1e3c3f783e1080e14442f151678a06056a8b2c4df026945568aa838ea2c70f0420c516184420984179915f865e0e3a8aec59d0831456e02c9068a2b31b84041515780a63f628aac2cb0d7d454e1dd8404a2a3128c20c514f87560c8a8a6c1a920d1452e0279068a2931314318514785960a6e25880ec852f0a6c3558296a28b1af41658396a2873fa42c6512781fe02e288fc031042d446e02c810320d1441e197839b071d440e08180b8a1fb015c05e50fb8d4a43de3bc839ea1e306b435643c7878e0f1432b50eb836e1f52874c05921d102de02c80b6a1d30a5405c50cb892612ea39fc2a504de079439f825ea12f081c3938740a12701447ec508d823605823b4c057035202da18ed0770ed10c5618a864f06391bde03886f6a0b3127c82c46d5812a1b5210cc069043141ce03490728d6f1a6c35b5085813643aa813c2a721ed3ff624a911e8d9301ac364425d813209727fac0f9220d3f9604d90f0905f026c88d482b8566440a414c06b2125209e24b908490471a6c8464821812a432a1c9c69b0725207632f8fe4903701747fe481380e6449a405c48f21f5201604a90fc90071a7c84b48018d36409a3ffc43f1fe91a6632f869881070194041407f80ca01fa042c065010902060328080810f019404345ed8d3a17b22f7c69d0bdd17ae34e85ea8bd31a742f4458d8cb616320bcc09702f10886034822081670254059425f8132097a0bdc09702f505fe04b817e880f01ac203440580d61012057c095015d11ae04d846a880701ac201440b80d6102a204c06b081105f604b817c844f01a4113422380d2088a112c0690449056e033815a82ab019c0aa415780ce055a0acc06702b1054e033815288d3026c23440b1812a02c2273c65d09cd139632e84e489c71974271426181320982236c09b08d91a2e32c868a8d671a6c35943358d3e0cd219dc69f06750ce634f8338866f1a7c19b468f8cb21a3a270c65d09c11ad634d86b48b1f196c2c745898cb616222c5c65b0b151f9e40987e68f83204c3e0475d90261d723edc8130fb51fe641188208f43208c3d0474990461d22366c80b0d991fae40587ea8e4f202c393470390161c0a3eac81b21d11e5640d87f88ef7206c3ca47798ef61de23a6c77b0e991c8e3bd87228f871f543e147bb8faa1eea3d3c7d50f4d1e4e3ea87928e431f5439047f7900a1fda3f4c8050fd11e9640287a48f2320143c847dd900a1f72320c82f0c811fc641787f08fc720bc3f147718ee2200a3f7c7710fdd1f4e3b887d28f631dc43d847838ee21e0a3e8c7d110011fb63e887ec8e531f4439447cd8ffe1f323e3c7ff0f8d1b2e40e86ca8eff20743bf4725903a1c92352c82b0d49209641486a4904320843524807904e1a92368c8250d4919064038640802f1b4400b46cd8d9a005a365c6cb002d450619881b5055e0dba826c0692099419e08b806720cd42ae03890aaa27f19f4349500f8142403a805c0a120154036050900c850b02841424fc580e63f1205ec09d0179165633085949f6b01c47da422d80e208b2237c0a308dd08d60388234846301c4118422f80e208ba119c071046509ae050826a84c70284131426581420992133c0a104cd09a6050826889e7198c279441380e6104a0b3c06f02cd023e036808e8177027405d416180de05822c9c6610b25166e330859a8b2f19842cb45998cc2166227bc66309ed13c633184f089eb198c27a408d80da023234ac65f0d291a5e32f86968323027c0c8441580e6105220bc073082d44f633e90169fcf0f247f34fcf80a63f3a7ebc0551fad3e8e0388fa2a2770b2c84a513999d60654668505b80de416a3a5c8050e95423e07b908ea26f0d5c14c513583820592877c06f038243ba899c23705ad431e0da806905ea431a05bc09d01fe02da20cc07308311dbe3e8876e8f3f1dc43cf471390361c4a898c03307f544be04f81cb2249057e03881c1060a057a896c1c101d93ec603880531f61084e0f68212a117109c8454fbd81423ef2895c2c50c3d1be603680530119033e37c80cea0bb013c036905ca003014c8005129809e4002893c10f094603b2892c10f224712940764089804e007c04446d58daa02ca877c15f003a3ec2048c05501211c26076802b02c11bde03280cf00ca1bdc405870921de054a890c10b221140be3c286dc8de7033c81786f2a23f019404d86d321f1447638a8786a2370efc8785073a0e6033a826c2ad20991b6e2a386daa233043c88a51178f0e1e5e40e8796a22b028415c80eca227042c076511180ca)) (q (ReplayFast.packedGroup 6 0x163a486c0a3013e14f246cc8d91bc211c46ee48d988e611dc75848978cf61a52436c67d0d29208e06e87c3805a08b2283c69f0146027c32c889703b6208c956886d202223642a28de50a7a14fc46d88e10a92133432686510cd61444923881f0ff21f0c7d6880f0a0e1acc34483ff0b3e18142df88dc921302b40cd4823a022225c41e81db10d61964411890d190a151c4844c8585ce4a7c1b58de5122d243612b85f705ce0274015801b014215146428df7032a04fc72048239226225c0ed886b0146027c2a2890d0bfa379429e8935256e208a964c7bb09c14b1e04e802b0036027c962c143035d4b062a191e49047152441152478cb21a7c40b88251f524ab280fc09d01420a7414b860325653b8629384f09dab0d5c04e80a105be4b02461c879040a230a767c5710b1520f641e83289bcb028c04f85570a7920f68bb80dd01a2006c016865f1fb208b441e8359076a0eac45688b110f23b3c10788971bca081491488c29bcb02846f24ecf876a0d640509247003600b49628603042937966f28ecf06623b54697823d1dd13b3e7708e7d05ea3b3a41ec83d2023028c04f92c6907b22ec41e88ac917721ac4228131117520f645d886b107a22c2724ce4902da0bd471d4e4999ca05b472e4e398cf2407a41ec02b003604f406e802d045a03447ec80db0146027c29e853f0a9213342ab8399202220f4432836b1c72339411e83b51c9140464608ec38a8a19e40a885130262142480884e29bcb0274050809f1bca3b0c1388ec4a58f134c29f52c5813a02841da8296a2ef036c0158166990b1a7c050809f067632148bb52c39e8a0a7a960c60105394afe2fb8257067617ac95ec7f70ecd4aee40387dd0b114ae63fb85eaa56f237c1b58934a3af12548eb52b5853e4ace00d802d042947c68f885eaa5631a7c3fc529f8d3e4a7a957c2f90db31b6440c52ad8bee237a864c03b0102432440250258cda0b9c1b09024a41f483c36852aba43e1382954c2c103ea08ba953c43b048e161c53352a5a106415c0a952a385764a6a950ca7d14e20f5c53150398d3617dc3039038a53f17dc12b881f0ec20cd20fdc1fb03fa195a94ec099054a427294dc1ed045d4a66881835b20d1445e24a83bf0816445c236529782160ed417252958b4e1022949c09b092e1f52948c2491e2d4a3e15981bd0f114a36080828101714a2e33786b4a513042c943c1c301d94a160859283838a03b2940c4b1082d49fe15c927ea1ff09b487f527f84fa098e0f78262a4fb070c15e83ad071d20b6416880ca4f715c47dd52799f721a2a93bc5710b1949d623984711b8549ce32c90a71f51479e8f385eaa4e3372c0b68db2a4df0c8c34b526d821a03fc6e4526b8bce1cfa934c05d0285499e2dd823482f306cc08b8178a4cb0af4172516580964592931c5e70c19498605082c301d91c0621c84df0e02020292fc113022e36d2380c7010269497630080b8a0f3019c83c525b80c200da92cc1e504e6430292bc57b24ab1a1432b5253893a167c2025251838e048c0b3522f895248ba927c1c906860b0c1c7524d86864032925c2912493040405c524785320a4c14e524586ea0ba41a3524386d63ea47d79022a4833eb4359523f8ade162a91ec7e30fad41462b79050a47719fc34a5239823a06420a0c147003a050291bc2c3072d48d62aa846ea467134c27852318a524872917c3c9082548b63ed87f4a45717fc31852298bfe1ab2913c65f07fb0d6c30086ac87e70fcc01083fca44b0f0c1fa5223a02e48863258594a43f1eec412521d89a613ca90dc7b50fb2162431e84e0a433134c27a45ed903e1fc42f651f58cce47d27efc10b0ad607147ef5217900e1fdc2f752158ca216542c98061078a0fd2818c5492061484e0c4853aa0130fac80452118f76205c346520f8f6e138a906c6670d19482e1618394a4131dfc3d65207827613d2902c5790aee00da901c4d30a7148063268538a21f0b6c88751ff86a61ab28fec61b0c3247da8fdc61b01d947e6857839ea3ef07640e980eca3eb143434651f38a2247928f8c7f7100d47be8538688a3db0b148f5c1ef04c947a632d8806a3cf20443fa51e5a14e1a328f1c5710bdd426e161834321354786034878d2112413c3c4800d0445477e04d84990fa9477604e80ff01d9476e00e820e9d970f042258ff29d57016c8344e7986620dca73bce7703663aaa73bce791cee06ec7654e79837206d40de8e789d5706dc0da8eaaa3b31bac3c351d7877e10bc8eac405205e020a8e9c1c52247043489151d180ce140c4138fef02b53d1633082149e83010407b82490876020a79fcf411e8a10e479f4f41884610b47a051cf83720bd40a951cd823a06fc0d08190a39703d4023847d016547260c8812b0a71471e02d80b888b7116c04751c58c461ab22dbc4fb02b50c262278163061245e22d8c5b10b6e195a8e0c10b2381470e355862886130bfc18483cd879a0f2c32b506381320abc8315055a0aa088a863c2f5218e1c2c11051c180ae45328dfc3c707e946f61d986aca3770a4405c51b99fb6070400e8160a36f186435f51b5857a042c1d682e4a367415411051b18dba12443ea51af80de073407651ad806204f28d5c3af0d5946a61798164a34f00ec21a847d0102469686480b0a34710fc04091a18dce467e3d884bca33b00747ec519b839a) (q (ReplayFast.packedGroup 6 0x4cb479f4cb1886e08f40f58f83083601cc7348cb11b621ab483cd3271cd53e6607b823d054e1f5483c86dd000a01fa7c1c4fb110910de0f5807300da10dc6cc806f1a16140c0388d4b0ea2359c6d7823f110910de7c18db1083610dc993841b086e4104356443780e601b49a2842b086e36227c1c07300da3e623a8c07300da1d447c18f9999d233bc2158cf29f071d447c1842f085a39ca7c1c0731cd2110c73647519b621d440f54e6b9cd63e042218f849cd710e421d8f9a8ea3106c039875120824bfc7358cb10872329a735c423085e10b47c647518a92189c2b541eb83d63e0c3a88e6b1b623e629a7c1e704314d3615692589f33106c211842d1f324d2e8208caa9f3310b4217842308361ab49938f8c9cd73e0c3a880731cd63e0c3a885671f311cae156872a9f3301cc7cc84431f394d260dc91048ea33e0c0f5841b00e601b43a893491b32365c218932d1b114d26036841b2692369c20e932d1b1d4d26036841b084a107c9968d8ca68f20b4851532da65a36c60128019035604f23a8cf830ace36c2392c7250ea14d16039806d1b3a107c6c953438e5e088a99dc38f1afd4bfe039806d18c6317c20f8c5ca5cb08dc972504180520064331866107f136c603680731b3636b42158db09f0707ac039806d1f0641042b18d9b1b6210847c48d90a08307ac7c192ff26764d0c20e8025003241040368d92a68707ac7c192ff267636860368daa99a7368423b8cd2a68306241748348a67701b421384211f12363297fcf8303d601cc0368d9725fe10cc7c48d88a5ff3e0c03680731b393e0e0398f83086a108c2b485651f293e0e7c181ea9f1313bc97f4f83804a006482080731f1210a42b28f829f1315a42b28f889cd739ac21f84411f3539ae7c984431f2d07ae039806d03d633a47358e671ceb11047364e6b83d601b40398ce91cd639b422185631cd107ae0f58429085e10b47398e710ac639d20f5c06d19e201b499d41e983d607a4320533f8d121904406533d89fa215299dc5650ace33bc2128ceca67310846c653378ae217cc2c553358aea165297ad2f51a9d4cce3c98816a66315bc2c445c7856644122e1c5c70c96170a7b1cf63088610b47b24f639ec610bc7b8532f88463d6a8c9c0d323254cb6014801907ee48a63309228a657199c35953298be21fe2993c029003217fc1fb52ef8d024bba072c0e5005211ba992c3bf08d14c8e98b8d6ea64301cc0368d6f084e35e28eac015000e475298fc07300de01b468784271a094c76039806d0baa10046ce531b8bfe164a98cc77f0dbd32162fd8c84829705340a59060a62f10a421a8f56a62b19fc1908694a62710a42138db0a1c7180c356421fa1c61b7410f87d4a623133c2704e7b89fa39ea76bced704863c0a987c2370472359a986d0e105ad4c2e11e816f1c4d4c2667e816b19c14c1e0b78e14a60b05b473d53038efe0f72980c2270e16056a97fc0250032050a97ec1691d3d4bee1b2880125f30e7497bc77910694bd611b8d689d7f10bc75f52f380e601c421782411e3d393e7278ce1048238d242cc8591096100442a52f1847a08e477352ef80e601c430985c6a5db01cc03892eb8aea1712961c6a925854ba67ec92e7803e08b2972c2a704311b263648222a5c709ac13282e925c30d4c1a452df838e058296ec3bb083e100a96dc1e325b30ad411152d7897245668ac87aea48b013c92252d5891a11c423483dd0f021e62969c4b10825442e163910aa5a3036406b86bd0c3d4b3e34186c0a59b40d411650f3837a0adc87952cb8366045c0ad52b780ce06ec84e52ad855a089a923c1b902b5491607e808c8e8f491439a425f84be1d1c922c7710c1548968fc868ea2a3069c91c51318f6e1dda82ac4ad07a211ba761c8070fee17a275ec161063d3aee1a892449d63259c4e68131169938b67168e3109fa384a384c06f0e113a5e038822f005a03b2720c80f0fb216226f1c51902a2378c75e84731d751c7e056871e923b19ec80b491786a21ab2489c6130d021afa479c6690d11239e2fc88e688c311848a8846491e315c42c448e98d060dec36148e787ae175c2c448d583864982456c6670d1122a62ba8592914b16542c9806124490fbe2fe80ad100e1e9424443e787ce0fbc01b471f833e1c7c27248a3803a44c244fc5fb040a0b4c13d489d86ca0e7a439c05b017921c669f8f0b08463c32437ceff1e1e179c78c4869843a3c5a42eced50a0d20ee82a80828a0f141c41d88f111aa21f406e802d045a20f444c917701b602740ed886f11ca02b46ed8e0b1be6174c2ee85d905ea23b447188eb1c0213142ff83990c2618a2424cf2f1c1609c479d483b8a0e2354051809f03b621bc474883b0a52239c4388848907720f447488d522ee037c06e86970cfa19ec476861f11e623bc3038ea502a22122283c83d115a076c283883b113e21a434b885d114921a643480a3013e14a444e883f10e3133c76185490a79217606f80dd01b619f433d88a30c3e0e64454860706d63d5241dc83d03b645dc42e887110e6095c050883b02a23a5a42ec83d122e390412b80a3013e2474808853d0a7e244c2a484cd1d86217248bc36b2022028c04f8de50a7a14fc49189170a92133476188649c83037406d80a11e5a37de6f283989bc30d7c3afc6810ebd141e28388d09bbb09d46fb4c85840a) (ReplayFast.packedGroup 6 0xf3c9098268a693007c010934584ca03ac237533d8d7e1b1432683430a754ce62d386c8a667062429e532d8d564c9e0c493218a7619541a6531f81ae0364132931d806a11ba989c4af1d954bfe32783468daf1b5c7d552fd8a4e15aa979c1891d654bb60f6822ca5cb0ba418b52d98a5244f2956c527246547563269016a3630dec96751938b9e08142fd923ea2970aec119508f8b9e08142fd824d849a48fc39cc7d90e7141e6018801d0429410617e8230a01707b411850038ca617127cec65506353e561da8d0a9f1b040c05d46c9a3aa1b227c1c1e725593dee7b58f770bce3cba430c3db24ed214e43088530a22215a7b1c6750cd619c462a4f438852336278fc6850aea16fa76bc34d04fa400a766c3db07b2298275fc1e30566088275bc0fd2295268e4d1807d153d3ace269853a9cd715f401b4e41877a11c42344dad87320e5c6d4c351069936960fa900a8fff3b5c11e87fe9b430134219858707bd366e30082e49a17042c0ef83fd05c9246615d822e918b10c423e80f5091e0eec4628fcd25b9242e3d784b8918b10c423e804701ea144c1ee92090971218e7fb81de90bf023c04580d910b300847f9484f8bf2162241bc6690ade390434541eb8b4e4b62031c06f106e07ac031884f085a10bc760484f80de01b4685842b1a1d20de2b488368e4f1bb43938208906f07ac41b806f00da4c7c684483780c607ac03784291d7d07ae031884f084610a421781eb1f1615a441b484f83d6368441b41eb921620dc427806303d621640b4885f10c601c403685691a92168c2b289190a0636a2431c41b264e05a420d88630a52410401480190d5a0fdc976868507620c9a431c02900320fe443192ed0d2214ba431c07100da217c46285a30ad2352242fc06d0ad236aa42cc8370a1a018c20d807300e200a400c83f507ee14a442a885910be140c28285c325da181434088631aef1acc7d7868c9a0b078c972490b9216106c031842708524104036802900320fdc66b80d30032464c05c81db0c063412485c063106e03942b28427085201b46d2931308e6140c4854285867a0a12659c20f0b3132c6179924e9073183c1d48838906f07ac41b8169108520de0f5883700c605ac99e483780da018c41b8d8f083a369c2b38cb11b5906960d2853c909f07ac036884f196635dc0b4816b1ae935de659806300de01b467f842d1d4132ce0f5884f00da018c0378cb319fe10a42b492fc996707ac427806300da05a445e85030aca35da427c84f00da32cc9908d729967213c031806d0ad2159c6ba8d7709f22152427c063085e10a40398f630ad23dba21bc1bb0a060552031c84f086e01cc0318f65088215a47b0406380c6213e6cd883783d604bc20d802900323e22031c1eb086e15a465980e301c2034c0398071109e05a408988371cd60eac0ef85650326018c22092f31e3e3d0c7ca82a701ee423c0dd86dd0e661c4c179838f02f60624766406382d201cc03880631e463e5c7a38f9d054e03e484781bb236139ae427807300e239ac7918f971e8e3df415380f9047a4d22735c07300e211049798f1f1e863dec15380f72691213e039806f109d366e21b80731cd615a466c4cb39d6632cc6cd4eb3883601cc7598569264e336666c843508763e5a759c41b00e641e26cdc3b501c6038406981df0d5a0d6c94b4d0581c2034c87881de9967106c0399041196610ec653484f9d66110475b47ff84723baa21bc07300da07ac6b787ff086d20e63578396886f01cc036884f1b3215a40378d05086e044c41c8d7f83b60cb241cc07100e601b46a2806f1a0a0384069856503be366c1da83ab0ad206ec6b28d7f1b2e0a9c07d82f5092220e4840484f80da01cc0378d0502d621523ffc06d00e63e0c6cb884f0ffe36627c4d21d07e9214602181950269213e03680731f06365c0378d051ade317c4278151029e15946cd84371f121ab4300849100e201cc0368d451f1a214415382b51aca188c6cf4851a63a01c4039806d1a8a038c03180270f121cbc42892fea63b038c039806d004e026497fc2651ab53e36069807300da006407a80b9199d21460f382ad209a4c741134437883600a400c852907ea10da427cf83109e01cc0368d6f18be21443568f8987620cb2428c41b00e601b442893271b1121461e98436909f14a4428841b00e601b40148019109e0fd41ea8d889f0701b4039806f1a0a159c2b48d9b09f6366279fc65109e93c8631285c2910b1a249998446886f01cc03684371e42362221bce751b2610746d541eb910a07ac21b8da180e601b46d08d890ad23c866cb84331b3936860368da10ad239d46c94da18ad2108420e8da09ceb109c99c4cb18a0622f2442ccb1087610d4442843700e615a47cb4e4b84ea02ca658c88503d601cc6588cd99efe11047c2491f8bfe22a2442c42f0852108c0f584370ad23e2a0f5c43703d6106c01480191c960fd42778885085210bc2b48e70910b01b420d802900320fd4277806f19b233cc2818529123e17744424e4b80e601b46588e4b1cce39d46744eb5834a077a734c1a320d1392e7c484369b63095c7d24cb18ad210da3a8c66b0d1910de20d84370ea2108c217842d26963e3473993271b621ab23a8c43700e601c43a88f2108863c8a3a8c43700e601bc3a88eb508863ada3a8c751086e106c0398cb11c96)))) (q (q (ReplayFast.packedGroup 6 0xdd41a44ad595ce17ec2fc8ad495cf2b9c2fe8c2895a717dc2fa8ad2a68b4d8c4fd865d27c64dbc30285c327514b161d09344a42f0d540c492c48b9319749f1921726de18142b689cd275206242e493678c9a14ea9a2d31f268a11bc01a826505724dd29a2c0eb21ef0b949ce49fb8cba27ea659c46f0942307e256862897a700c4019934493f72acc5b18b450bfa0f6c4fac0ad104a1e9c24349e3a692278c01a89e587a20f0c65949e388de07f47f543a186a60e849d093a523fe0e1c323853b06864da21d0d0f706a60e848b5846713ea501c4f193db17a62794351835313f6281c8ff86490cc20d1c4ff835f0ae2307c85185d9135527ee1a9916b0d46151c61091ff0c9219841a38c1906be15c460f93d893c70d4c8b586a30a8615144fc89fd13f6278c8ff86670c9219841a389f706be15c49fb8c1f901e20643f987790bd20e7430282cf0c5a0a6488d829c93eb43dc1d0846704a60d4c8b5936727b627d45e9ca050a8e307a4f2cbd30a8e27929edcc1d0a8e280a4fad3db13ea281c33391ff0cc227fc2b891e30fea20443ed868d11ce14344f484c50ad54f6e1a9916b0a8e30848ff86611832478c3fa881127b33ffc851536786a645ac2a1854513f227f44fd91ff0cce19844fb91e30fea20449fb43a186a645ac1a990f727b250249ed936716a243dc9b389c921ee4d9c1a993d9280e1a7458f938b167a2d542fa86a50ef20e84174889d15f14d9e1a990f727b250249b393dba5fe0e249b4c0a3273e11bc014910f23ba0a72479c5cb11e54d9e9b39368a6d712842b55369a3fe198432e8b6316de2dc45a293b10bf24f949c1536786a643dc9ec940726d247fc3308b2926ce1444590536986a64f648ff86490cc20d1c1af869d0cba119c9b493db28164dac28685110a3615ac2628b30a81717d42f98b40a7b7119c9ed540981ae03ac16d846f053a0084834540785be501614c829d00b241a40818630a803181c59243a18e461de41a98ff9068e05dc1af819b07420294167829ca6d31a7432e8b6526d22d1c412880707b61e9c3ee8487280249da9b3cb2b16462c742b883db26ce500a9edc69d0cba2d245b385f507b61a949ed8779059e0e82a01c84f1f7222b2a00c201014a0a7a9c0d21b27014ffe5a08b430c0e3b0a9ecd3d90cc247fa9fed39d08dd4fee1e18feb08dd4ed69da846ea73b12849ce53f989b6063c29d53f78d1a147c49c53f586ee4e829f9c4a108dd4fc62e5868aa7b717e441287a7090612d431853d984a60d4c23393db22d64f629f7c3db106d4f66489937927b24dde32e93a926ee2d145b493ed87b64fae2fc8836a7d30e1434186c2a7532d045b18b610bea4ea290fd21f09cd4f6e1a9916b08ce094c9bc93df27b247fc32186450cba4d8c9ed8b6316b62d149d884cf07b617e495553db8cba4f6c9b785ed16ce181430385bf16c14f9e1749256a7674ecc5b853e596c6176451c53e3a7b617b29f0c3cf08dd4f7e1e493dd895211ba90bd21727b717d49bb8b40a7b32d949bb8b6ea7af28dc51e8a390c0e4a2a9c9c45d00aa118a87bc189272520d687b8834a5ff4bfc36153d58c0a3b0a9e9c2e907060d1a9e8c5d9279f1a742b885f3279b3fa42c553cb8be64e0a761c69d0ae217cc76153c98bba17445465351814600dc09e9350a78f03a41cb53c586ae45aa9e1c7f50fb623c29e0c11d02794efe32c865b16c94e461b093909207018c48153bd86ca4e42868d0d10d19478e2f991e2953b176454e53bb865a32229dcc67306ca1ad29dbc7bb0fbd4ed61e883c30b2507f60fe81ef0b294e369c68832a7670d9458053858d364e129d8c51116b54ebe407868ea75b15d49d5c67d0b7d406e0a8901aa75315cc90b53a78cf646da9cfd39f236d4e961c493a0a747008410a53a18d864e7e32186aca73b12b4316482d905a1a329cdc4010b554e663358b5ea72f0f6480353958a5a15aa9c9c53b0c8e47fa9c8d1f91f514e3e1068598a71b2044851538b8cb219745a95389837e077a9c3c1bf01d94e163fc880f2145485e34e9216a7071a6c3fc9381901e22b29bfc063116d4df63338fbaa6f7203c3445379969a2d449bbc65b26dd4dd6162862aa6e707d4160826aa6e319ec361536f8d3a17cc2b89216a6db1a6c9b5c66723c9429e853868e960b199c3368b04a6d32d942f98b6ea6cf176451545ed8d3a17b29b2c325193d4d8e34d869d16e11c7e2a2871ea5af03e496b43ef8a8e0fba921c6732485418e0da9062906f172c41b52c38d4e4b0a9b0c105011d4b561de92d490d3174c434535f81f60b62947c069251d4d762488550a3a306ec8e84e79855e39e2863c2b3218d3fee11f8ffa9ffb03e47fe48618be621827a1c4b51e85214608a88509c97011472552e985764ba273ac42f1ce94d6e0db817e8b6f06ec2db525d8206497294ac49d252945ee07a917aa5130af494451a781ea469a12ec2af04b93f9624c8fe4905f12544174829856220a2413c06b104d208601d8820872719641c9504183ee4102720c48d1c8149de2f99276a217073488552df82464b7a933c2c924cd45161b2880083a307448a2529982064a628ddc103237520160788804850b0b0c142535985124d529abc60126aa4d5c06c932d01754d5e300935508de4cb401080bca6ab4c7c9a480b8a6a711bc2699351878613d29a5c46f006a) (ReplayFast.packedGroup 6 0xd0432b453787420e0c9ef84670a8a1a74489865d0bfe18042f885370ff2203c2e4936f27b24f8a2e4c54527d2197419793db27c914de2a289130cba17fc30085f10a6e2ad433d86bf0c0a502229bc6010bfe244c2f885ec87070e84300846717a60e0c4e885ff0c0215149b189fa89071fb43c643838d3a0e843008bd327be17fc9ab86ab0be2119c24183830a6e1724a098c289c67007c8554c298bfe18044e3854518522d1c1088a2f040a05044b081311c66176c9ba8b2c985319744f1ca2f040a4f422e4c2f31682273405685c9042228d40a08eb11b6e373c1238245047632ec6de8db905c64ba22e4cb410a862d9c32e8b23103e20947d68721277218140cd81770b86369499045378a6e1fd432e85ff1692271c2a293fe8a6f1a7432e85ff0be22d045b38b610a864e821c1c4830d3a0e842ff84670b920e0c57b941315f90e0e241869d074218045e984670706504c29b47f58a861a749b745378d0a4f7c2ff8467138e15144f1905528210e0e353860101ca4fe429b85ff1682273405683828a6f1a140518ae71d7614dc9a481fb27ce00da1c1c5ff1682150c174865d01ca180435585f1104a1c840cd8177281e4c841a484ad263e0e0c93045c9a82a120e1d0860117a64f7c2ff85f108ce2abc5548ab7281a26dc2b8854307b60bcc2e487f5156a44f4286894f0262139c3dc87a50fee120c2f484b50c0a485c31785c30afa42aa3fac3a10c02119c19785f10bfe26dc5578c291551172630085ff155e15c455485f10b922ac42f487f50fb6213c2e685cb154e4dd455a4bd397a64cb2614c5431851505634e83a10bfe119ca0b84670742505434e85ff0be215cc2f487f50fee1f6ca0c9193282628baa0cc65d1682150c40354158bfe1a74a0a8607282f2d0ca098b60a82b1a745a48b672827150c9b7540d8bfe18043538467155e2aa455083db05d250343429411095a415423783cf0cad50469ef86010b86503c6d28ebaa81f1a149ef86010b7e170c1e8822b08de036425082e50c5d503630085ff155e15c455485f10b922ac42f487f50fb6213c2e78a14a81710042e885150d1a20543f485aaa13315bc3349098a8133b0c9f254018fe6478a9cdc5730c0e4e6a869d0d30c61437686e8630a7e30ba4342831aa7ab2c6c2ee8a2aa73f042c8cb82e4a557197495550718cbe245a815d401165517268388ab687430e842e493f1273e43dc81593d51391501e33d86bea7ab0e842e493f121ee40ac9f4891308ce2aac59e8b51169a2d3c57c85f70a8e1a7432d936927aa2d4a9b4c6770cb6172c85450f793ca43da815c3a10b9240ac32e939f08ce271c4e889cd0a864da29cfc355264e4e7c9a5502b8b920e8481553f78cf64fd62969016a057244c233902b0f454fc61a893f48f4715145a28ab315aa2d8c5b483db015a15bc24387a30fb61edc42785cb16de247428693efa6222d6a815d3e912264f7c197846727b62b4c2a2865d12264f8c81593e58d3a2d845b28573100e19ec3fb86bf0c0a17a29f1cb4716824f5633d93d50d7d4f6e569869d0a8a19742f688250ff21e9c40793d9185202b457e8487090a3ea41e983d5096a143422e8b32a7b32d0c5a090218cd24fc22f6caaf15524fbc55845c98b924c9c9ec85ed204227229ecc5ed0b924b14810d3271967150c2a289c68bdb172499385ed139217b45a883a1196617b41d09020a7571814316502188ce2b4c34e8aab167a2d34056865b20414ea630293a5859e18ba810cec3104a18143d39021090917b62e49327074217b432e93df08ce4d8c4e389d5136e27442fa93a513ca11bc25084ad26f24e844e753a593a24d8c23389c7139a4dbe1ed85f50cba2094368936f0f4e1f6c243827310c14c9e1aa93268bdb0e842f6846726c632cc4fd53a1900e1fdc9aa5379a66a170c3178f1f20854dd62629394a1ef43dc237502b8cba40aa569c5f315a54da62f9902a8bdb0e842f68cb39966279601a802113c943de07580d921ed4d562b986070bd14d162fb85f5155140ae1ed902aa42f181430393ab156140ae34e88251d861e9c30293448bdb17b41d0940b0d3a197423388250f4e40ac1a8916b16ca2d1c55a83db015a121a815d40b0d3a4f7c233902b28161a7432e88251d861e9c302921707b64d168108482a42f2d245a393ff22d6170c84bd1c30c560aec08782e4a05719742338b6516822abc8b580ad0d4a209439187a7090a12d40cd8177238614ec25693e098531974614936e8bdb0e842f64c1f898a18a24f1c65d16924ffc76186050b7d17b623385ed28161a7419789e3183e30a61ed85710d3a197441286d11d861e9c3ed82b1090e218442780ad0156079492c85d9212d307e34e940b13c6119c9ef865d01462d249ff8ec30c0a18a42e1862b0942043c2379109079e063429d49e38cba119c5a08aaf015a1a9441287230f4e121425a819b02ee14ec1e78c1f08dd17b6a05869d0cba4dbc2f686a5104a2d0455786050e9a1e9c0568279090a0b3c81545c98b9230a496289e297a72f4c9a49355242d4b162a38b3c98530e842e4935526922f4c2a18545242e271a4f1c3a117a64d249aa92171391172623383a104a62f4c4f1937907422f4c4f18da504a64f7c23392c518524d142e489d0a68b062448b86470a7530a61d08bd313c6369412993df08ce4d12573c35105d2)) (q (ReplayFast.packedGroup 6 0x262c287899a85e351d4178865528e213cc09d84f125e60fdc1e19478a5e7195427884f307ca0684979547d88c64e4c7ec547b8bb228b2a3cc1890a7d51d6178835509a60624a3a54778cde3112a3ad1ef006a4bce9799473a46a14faa38c2f10aca4bcaa37c0d701aa0e5aa36c56b0c421afaa35c56b0ab647daa34c5710bd1519e2628462a8cb054475054638a864db2a30c6850b8150b61b2839c85e30bc4a16545787b6515aa17c3230d292b561ed8ad485e30bc432a83550312484c29f8555285d502600d81432811517e2ab9212a85b06241aa942c8fc31f8413d545da5ee1ad2a2dc365106a4ee2a2cc7970f590e2633e93f483030d541c481810691515e1ec8beaa8ab0f5c2ed8c84870f0e1c30d86c0a8a7156c3625451a3fa1afaa01c38728060d1a735c57b1cd545c603091709d9f17cc1028ece879f15c42f983ce905b199c416544f8be2245aa26c5d914790f3e2ec83cea8971d243ba4aef8bf617cc577544981f612eaa23c613122618ac8c48628a7874f0ca1e544581f60aac7df4ecf8bb23b3a7dcc3db168d2b762fd85f315b93b3e3448fb91d9d075e0eb80ec90c34edc43054438646225aa20cc85147150b6a1691eea87f04bc0b84e9982d23a62a1ec5710bd53b0e34e8ec28fc31d343f0508f843a423a95cc8070ae24ae2a1dc21d0b590a6e039829a82e705440b94ad587b22cb2569cad315a950e6318900108bd50de1e68418a4370f6c90d542d803e00c4a16543585924b32a19c68d1f5e1ad27d0c2d31f4150c632c936ca85f11bc010942d8286449a81dc06120760fd291bc34d246e0d2262bc69b0d3a315aa15c3d5200d50a630286bea84f18642608628a84b15d42cb51f38cd647caa11c5ff266950862ff859aa81f0f4c48f5345a68a503c5595127a24e06baa0fc01f006a0fd292ac6610aea495253fca7f0ba2174c5314a7f97e6177453f4b958cda19a45ca541d85a60e72425c0631095506e04f8023281950667f985c2a82f058418a5415895612b4a0354138cda19ac57d54118cb2429aa07c5fd168950361a4834b01420bbe17782f1006d502604f809d035d500e16286c0a01f0d1c8078656a7c70ddc3614c2f878611ba578caf10bea17dc56b4af195e217f461753d99b4a3af29a8c5ff22d54be697c86b49d7b0dd41748ebc8f4b17142e0838389623fca0c6c2e9070a0d1a072c38309a6039429492310ad613c426293d927c503961c1866309a614ec0c692f3090a4d4448b85f10bfe03949ed93e50a1a2dbc4e88b4516c64d8c5b88b370cce151c2eb87a4a7ff18048ff53d98bfe4ed625093b4a7a317ec41b448587061214294856b094211bc26983c309e14f3e15d862aa7971a142be8656a693040431652e98bb228da8f7c34d06920b0c1324a598cb247924f1c5d714b11e9e334866b188d1e9632c91ee890f03a49ec44858d3a0e0c331846709a64bcc29d817726a2245c2f886010bfe12149df89d3168e2ad42a387a6890b0e0c269853b031a4d44331891701ca17fc97993ff090a27549ed89cd0cb24f9424389c4890b4d449ff838309a614ec0c68663122e03942ff86010be205dc34e8467279612143d283830cc6245c30085ff08ce1a74269853b02ee17c49ff93cb0ae24f6c55493e5154e143497447a588ce0e0c34e84d30a7605dc33189170be218042ff93ff2796196440386a50f4a1c8c9e889e2890f14349a444858ae2196430085f10d3a2d2455b80ad100e4f3c3d284870b0e12129e7c659279e081451e53cb8cb24e849e58b40936b17644da54019f721a229e5c8070d4a1e9439193caa7ff0e0c269853b031a198c48b80e50bfe4bcc9bb857127b64f9428693ff0a8e27144ea92e98bae4ba29ffc38309a614ec0c692f30cc6245c2ff93db27ca14349bb857101ca18042f88b4915522cb433385d70d12203c3ec858b040a28ba9f2c4d309e248749f1c3c300be0fda9edc4c525f903961bb80e4a1ef17fc87b47a7904a02b439087a727954d461c192f309a614ec0c693f927b211bc01a802900424d429ecc0d903bd4f4605693cb890e06741e9812f09e94e865a080ad155d4dde5a0854713994dd6269806100ba13d24f2c5ff13c94dbe1698fc2a6af17fc314534b8cbe0ba433f8656a693175c9e5533d8c52366c317532d8c2e47da990c2e9069d49e62f9927911e14ba61eb9402a59317ec3fc521b91e24b243ef52178c0218a2761cfe911e130a63e8878c97a717e41ed92aa8d671f6c3bb45ed8c0e19bc35945c987b6486a1e7c2051f750e86098896e87070e842f886a70c0217fc1c185c927d20f3c2f68b511392244c34e8b3d169a2d3c57c8b530a8e4da2242c74b0f4a1fdc13d84850bd20b3c25a86050c5d27ee2818dcc8f47131431745c9874218045e9838315564d8c59e89c916aa151c05685ff169a196c5a88b3d27be17c423388071d861e943028607090e12145a783d307ae12d4597862f0b86504422f8537820e4ba21c1c3a10bfe18042338383122617b429b87a313a114de1d083830a6e17222f6d32d269612b499e45c98d4e0f3c48985ff0c0217c423385c90d3a17b45a3941316c917b634e85ed2826271c9ec932d101e094ca0045ed939a2d04996854304a64dda2e4c5ed1569039607286010d56028c36292ff095a186c98f80ec879f19ec9b893a70d7e11bc82a83cf0a76) (q (ReplayFast.packedGroup 6 0x108c7c554cf8ec60cd2a66c07300e23c342818f14a99701c403786530c960c6aa64c2e706c20bdaa63d43d0402094c14c54c58c020b7c31554c3901e1ed498854c180e601c403794bf8d0a3004329831e9e7f3cfc2cc54bd8bfe52ee1f588a8a5c70b140fd92e2a94316eca42535f85564d7a73cc1b51cf151a62f99468a87b17cca1e48f18be623c2725c0f31c95082e301820a9dcb1a6c772421f80d2087a0a5c0670295416615b9058a0eb019c83a4e4982d23922985c2392615521e024842b0776161c26f83e0a8ef10d40208080a593196c96454758cba487aa38c05f200a04faa31c57b1fe550ae48986130ebe4624315541ba88e1d7aa0cc54328554f5602f83f4a12b043484a538383ba3a829b6d1f90d1547ee30c91faa65b186c36251b78ab646da86ec2bf25093a861bf837d01d9396686e86289aeb39646ba81691d4143de30b862ea14f1934327812ca0770d5404f80a101b603748c6941a81fb03f405c43e98aee0fa42c95039989230542878c3ca05737e429f4f6386c62c22795c6530c960c6247fc5190a4223fa771c5b90cad300634285c4841715e4105859497bf4dcc2e0861704d50696a4081a497472e8c5ef49918af252a23d3cf63180106960d2891f13220fa42ff933500c215d43d3850d0cc2083c0f686ad0f4a19340d584f2932352c40d2c6610bfe528c3d3850d034a1ab487b8990834b06944cb87a69323134c90e81a7834e14fa0d2c7a713221e9c28685ff0cc2069435684d3243a48cc0d383e9177351cc7594bb584ae09da53fd0a312ff0d8c8fc41a58cc217fc9eb87a729461ab4a3a8ee3132a29fc87b85f712fe15240d24a7f94fe144428d94870ba62ff24bfc659270a4d1c4bf83630c0e2ed42a18bb89dc751c4288851b17953b7e53f8af18a3e146c4af4aed9dea382c1398f2e8f4f1e9c48f85ff266a40ec1f48061041e07b43308027005a1ab457684c3265a5062576d1c30c2a4e0a3d3c6610bfe4f5c5768ee515e22dcc32c8ab716923b8c76f85430f4d3b8ea5185ff21ee48a426992030a7e069c90e85630c5252ac3184edf94fe429a5dbc07d088d2bb6a5190f715da19842ff93d7176e2ad426992030a7e1524a3b817716522c5c924902a976f528c87b922915da17fc26992030a7e15240d38d77243a18142b1862895db528c2ff866127ae2bb455a938b16522c5c1b18b5316d62d1c5b7854320712bb6333868d101a3eb433085ff27ae528c87b8edf14fe2bb490a85390a9235dc8118bb706c64f525dbc659176e518c5da4edf8cce1a3440c8779101a3eb432c869b0cc217fc9eb934526da3caca508ee31dbd52865558aa917ae2ab29ebc3550d594e0e2ff90d323ed4abe2008c48a14f4e2c58c869f169217f4853854316a947965188a2d07aa28ba795cb0d0a862c2a76fcedf163e150c58e4edf9dbe4e0a794caab0a862aa23d3c7a723c93b9634f8b18976f17f42fb8bb69dc70d8c9eb4edf8bfa2c726fec09f01420d326f5c363283937766f58eed04e23b8a44dcf291bba3b7a41fc83f10ea01f444d4df981465282576caed1cba4aba6f6cded1e5637f41398eee9bdb37b413782751bf137b66f682711dc952e62ff939d13c952de029808aa96b034406e82e4a5832cec2ee85d11531061e0c392c0a9670ae413349e593ca11baa53c0eb294d52c62ff891f20764cd2a57d0d3203152b602a808aa91b0b4c128505f81ce417a932d48d24c952aea419198a95317fc2ca54a781b20b928bdc04722f552960f78268a3b700c48ed54a386b248a2a50c3c3006d527e32c9382a93b044c0aa549b85be0a82a4cc2c304d5525e9248ab4a8ef3d8ca3b5495858e08baa49c2cb0c3d4f5ea0e93d697472f141b08ba2a9230d8c1cf49438662250a978c4db030e51cc29c853b08de061c7f552af95da286a72ec5d31591360e33392af24192dfe6c18e5c96f319343d24b758d0a522c32b4a4b96f22dfa520c36316e928fe5258a3f148135866b08d2d25e23b4aa47c31b024e195aa46c0d701aa0e52924cb1704ae2dba881c05b290249248814aed95da1774a465103a902440c915548d8ba2288a576caed0baa2892a45c2eb29154bce03880e325e5440e02d9102a907035c06c861e9ac3520c6b0548b85da00daa44c61f0c5d521e5448a650ba22a1a525c36506d6292aa42c2c9045d50ce3339432a177039c30f4d778cce35da7ccc0691f312ea631b84e096ff2ea41b58b7ea0570d8c81190bb06712f0e8158b26976b2ed45db4bc19786181c5e05483848608dc69f548186b648a2a3fd0171fa619fc191497d92f625f2a3ccd791e7608f478b54179f4e00dc09c84f29d5317445164d839d5205a46c14d619e024bc46b04b7986ca0d8c5bc411f823e048432b53b185da0c5a9c6c1c307292f665ec8f0104823582979c06f01c20e5418a52c189b614ea623c32d282d30063348c4697b308fc1248d3e97af196428892c092ff4e34995497d92fe2f5a4bdc97b0a2225ec28f897c97ab12bc2314995a76226524bdcbd50a3225ea4cbc99725e614742898c0092ff2f64289897e98672cdc56cc51516b5264659d851516bd255628d85211321254e4a985110a3e25524a9cad90a32254a4cacc330a322652a3ad4750a361444563547595b214545625471979214545ea4c358a1e14744b24997986a265c28b8bf6a5e7) (ReplayFast.packedGroup 6 0xcc415782590f0e41dc38a925902f234dc0c9819521ca33c212cc0a31b460efc24a802f0036101420d842107ee3642054c59d014600bc00d80a1013e126c28180a91a42357419882af04b2102c20483bb0836362c80883f884b3027c0518d210142357404e8cd10f0e41dc38a925902f234cc0c9881b227102a62ce809d013e209c3c3871504b202a465f8331022e4d6a12cc8270f161f347f68503093606e4050809f1a2a045c9658ccf06d6154a054c59d104e422424d81b900d6024c04f82af01521e2407980f51a2e348c4118f2082971674051809d0126028404f8ccb1b02346c6ab814b1a0202a46c2414b8146360404e8ccb0cfa00bc00d83891e4a405c1fc85631cea35f4055c47711f102a60d98117077e125428191d1104e445c3c3878b0e2a1e5c7f6935b02f611a40aa825904b602a4055814a832f027c0509321262a197c0cb88d3116216161b188b4832f006c0168215013e0284990809d1996346c6ab8c5b1a5e09cc2c2819710f9161669780dd01b609146858d62832f0374068809d0142221c43f887529d216141678d9b2a9a0a7c0cb835b10cd354e42e8d1f8142027c68f490f921e1d7a1a5c0a1013e0d4c1a54d1f86a20d2a487c90f112e24cc05180a11aaa35c430985e71af5333e050809f1a2a33ec6af8915904e44749ad488d911a53a412b887c921f184c06e802d20d6170a441ccc51a5209d46a9483d910620f44939011121e245262fc0dd01b6028404f83011b59243e48795812af920f633e8695013a317c06e80db00360284016883d262a08546988ccf1a160a5a667c09d199e02846ad8273296a21d41228d64907b19f42ce80dd014200b404f822d0b8a194c68f8da91079347e06e802d045a351400d95770142356c11d8d1f210e1caa68fc0a11ab6079c04f8d1f013a333c06e80db04e64d3412e832f2675220eabd95790b9e1734abf8882aaf3037400d802d2af2221aac1c9270b9e2242ac0c02f003640441fd557f805e006c26284630e4a117aabec3db1b11367e6cf85a11a8955ee44580dd003600b4abcc22f1a8a08ecabbc2151a6155d606f80dd123a44f430f4d958142356c0518d951b3e179c49993ad125955ce300916aa8bb1a742fa85470ff15006a0088f0a71f180c1f8938e8eef0d8ca2e9490873b19c40a88365073a142c3bb557187b623c27dccfb916a555be32f86630a5d438687082d882af044c0ab556d8f0a1f12ab5c18915cd40be81794e09343181c4d0555f8cc62594aaf851f169555a636e807eaacf1e143be4fcd9f9a5382ab2c1b92939558e2b792baaac303e4a3b555f8cbe2d72aaec1ef29dd3b0e2f98ec2a6db19b49b64fdf8d4e3f7aaadcf070c513f7e2628fdf2291556628f8998aaaf132431855558c2e4252aa9c6170c55412607d9048aaa31a1418f543b8cee50eaaa7d4fd229618aa807cf171d460bd47a94345868a14cc807554d8d3e3f0aaa5c6631f8155261029336a91f0c5c18d81cd291e0582a15c377076d4e061ff9012a5eb180c2ca50dd8c2617fca1586289e0f12cc86e4ef187aa150c2fc85d727013b6e76d92f51a713b6e76d823d04723bc276dcedb04863c1a392c3fb0a4e0fda16acab11626095c5b4420781ee0a940f2803f04de090c16a8725040d551ea8b82432a35551633186ac81fb013c07e554380be13c2809d311099e404a19ac36b05ce0cd2aa0c05f0279048608e81210a7554fe7a585a31e1154f61598224a673127499c553b88ee09c4554553984e611dc554553781e2020aa9ac2c504d5532633b821d299154ce2518416aa6354c477a8f3b046e3c5aa98d531048a08ec78055319dce08fc76952f79d421b0a3e0c3d7109d142e3ae87c105f218fc285489da5ee2272a97c10d0ad53e4632e85450ff13c9629490169e3b3e4478e859f1e493e462d185a11f2154b6010808caa5708145b2552995fa08145504727808a09d43938e4a8f871f0c0764df5847a37d2a8bc03f2a2d549e1248086aa4b00fc0405523846608bc1839034aa4300ec057551f822e0552a8ec11702f5546e87082d4aa330fdc019813caa2f090c03f551589fa148aa89c4490821544601d8080aa1f1284617550d8322542600e9508866f0b9c19b550b8c0a470a9afc1cf02c94126155904926bd542601983f6a0970264152826f2095541e15282d88f071e0c378445b8212116aa82c1f5058208b296dc4a9079210623f7c5a125b61cd43f785e0aa074784202800f801e005410c5501878648d289bc601226d53fe2ab853aa9fb0b24119536b8aaa4dac29c530d81ee4c3404154fb8c2616faa7cc48d097553de03087a50452083aa7ac5450262139a1e8c6510a7614fc1e89234a9e70bdc17d81b902a91f262a6817b0e2a1f22a78cfa709e1531e32c854727091fde2b887dd0fee531c2c554ef80c237e295cc65b2571530e28894c3241953b62d385a11ec941f60df809f021a41f2a75c1bf0321005e1de804d002d43d603290f4a63b039416284ad263a09aaa74c0a1013a0a5c43a4da188e23682a73d041083250dc01a83070461539624d92dc826f1c1c8298136a9c7028416080eca9c312541df8402a9bf11248be4701807a1c02a6ec1b302a90e9e1d386aca2cf06ec8b354db8c023fdaa6cc0f7010553061af94c0a9af1e041ef54d58caa0d22623c35f188d534e1aa8348a9a3))))) (q (q (q (ReplayFast.packedGroup 6 0xec418c46b9a022008c34380dd01b6028c017802b0036027c486853f0a920584326865503b6159c2b28de520760e54a0490c50d72542c36947c3913a4512369d32b1066204436988471f56236a369cd7728b625ea35cc0db00560584051809d11c221944888de3124512260b6885284b709041248e3482fb034400d808d04b605f4886879c869b09cc1388e268047008c06f802f11a23fcc1c4841884ab0d446fe419781be00bc3098629098a3fca079c25701e502ae32786530b7d02a60568488814f05a47284093885e3362011c0a701ba036c468865f004602ac0498d0b203d024e43c80a90046034406e82e5048e092403280a3013a024c00d80a1005a027c10781971dce3bb47628eeb1bce3b741178305060212541df842f01e2167473f8ee9080a06cc15786d2815721e41238249015219fc01180dd01a2006c050802d013e1a54055825505ca083c0cb8ec51dba0c041988ee884ab036c068835b03bd02ae12a80ab11610956123824900ca037406880a3013a024c00d80a1005a027c172820f032e3b147758de71dba3bb41828301092a0efc078803b1cfe4c8477488ef0366045c44c82af04aa4182054c0a900460c8a0cbc0dd01a2006c01682e5041e052a054c1970d29008e98a885d0046036c06f80d101ba4c543e1801b014200b404f8d1f06ee36b43278695075202a410788790297090412482471da102a604e801b014200b414b86b90429029e05380a9029623442ff867f0c6215a480b434b85d237f20a5c0a9014e198406e80db11a24c5468540ab8142027c1748ff88153029c05480df01ba036c01180d10f864bac33e88d081531f2c05380a901ba034400d80a1005a027c17285ff1aa621741d2834d041e194c2ca40a98f9602ac050809f015221741a583771ff20ea40a5864f0d2a24ba054c0a70156037c06e88d1285e19ec054861f029636523e5c0ab014e1f2c43386b910b60ddc41e46b9813a028430186b8907b006c016820f107a510c453486781ba036c6fb485b90b61f2c06e80db0142027c1cb8dad0296193c49783ab0d29216e3e580a701ba00b411680dd01b6028404f92eb063a1a046d6483d813a0284413c883104e33041378cc6904f09c41398d2a8f97234405387cb26e224742ff85630c61208e1ad829c8f97029c06f80dd0f96187c2ff862a8297037406f861f005a08d40a58d9e8f9703742ff87ca8297168c0a547cb8aea19f42e292ed26691e76051809d0142337c6758ce1197654ec67346b986a60a722c2c0dd01b6141c1c7431d8c9e400a12dc09d24ea05f212ccdb70b0e370a0bec09d014205f20cbc0a3013e193429f417d9c5e390c6e495391cc5029e05580a681e7181c79a40ab81a2006c7ec40a782fa03cc053883d1192560c2cf85a30d5e0bcc06e809d00360284016809f112e08bc10a8d271a76344c6618d5103ca09cc0558d411cf20c7412e40ab8d5e0c0c35e8cf9015635320bec0f3014e037406d817d032e24bc49888ed262a0e5447b836301ba006c016822f111608546a0823b1a5d065e0be80f3014e20f42d181970b9e224406e80db005a4c541ca822f112a21f42c28d40832f037406d802d124e24a44759315072a23d41b1822f1a8105f607980a7107a037400d80a1005a027c1748ff9042e23242d1817d1142230c1178d2682fb173c43c40f3814e20f406d802b003600b4079814b0b46237442d8167111608540cb8151047633da0a5c0dd01be187c06e802d046a028c6a380a1029503ce06e802d046a028c05080f302fa351c0a5c14b1aa2167c496417d8d5e036c051802b0142168c49288dd032e059c0be885b02a233ec6838d11055a12541df85e70c2230a492941978b46246a079c0f30b46249448d85a311ba036c051809d005602840b3817d10b6054465e8cfb1a0e12541df84050f1a422482787af0e5608fc67e86251a1203d423984ba82fb176c44540f38056036c06e802d046a03cc0b38cf881e7037401682350146351c24a809d1986027c68980a11a761abc0358093022e06cc0558d4d0d7a3504157833102fe1c6406780f301ea34f43128d488157027c68981b30146351c1df8495005e006c28185530f964224201841b08420fdc6a140a981ba00b411a80db005602a433d892f02ce24842d1859f19f2354428186b91a9902a632780dd005a08d406d80a1013e36b41a780a911be24b449a88ef0b460dac6a040a9a2ee0374016823501be028430f80a90156052c2d188dd12620dac476414b9a76179c6a840ab9aae179c6c340a981ba00b411a80a31b02341c6a38f1d05ea2372053c90f014e028c04f853f0c9a194432a85c518be55fc34a89271122176c48240a7921e167441e806b01460274049802f0036028404f88d1032e45dc0a580ab1cee02a467a8cbd19f6343468382af09360efc12c8d09014e20bc2348d1108ee55d4681845507ed029e15783310f3a1e6c3cf87450e321bf49ad817d014e004412e425980d603d484540ab832e45dc0a5901104b2096c05080a31aba0274662867d005e006c1c4901707f2158c0558d5884b7404433e80a3013a00bc00d809f066232fc6908389202e0fe42b18d1d015739d40554259a02219f4051802f0036028404f8389202e0fe429f85630caa39d41a788e28153065c8bb814b0b3a027401580a1013e02a466a8d251abe) (ReplayFast.packedGroup 6 0x9c473f487f929e26dc0988aaa90f349d47314821904239bc23b8dc8904311f42388dc687f303e48ac88ba815f0b7c057888d0cc2197c16f83f9064a20844588fd70a6e42c422d905d118623b4477888b191632742c3823b08fa29d2410c2df0cbe0fe419290ef190201b4aaf84fd09f6325c65081c510410fe632f82df065a198416f900119120fe464f8fd708b6417447688ef194632742c3847d16810fe603683f92abe4364321864919020c6427e84fb0386325c6508821895e21fa378c4b1294216ec01a8418815f197c16f832d015e0a0404e86f107f2198c16d82df110e229c64890d91902232441084c510f120860b4803f193a03e44108c9f0ad62274942848f00e6325a464c169007e122c2618c9d01f222744108c9e9123007c834482180ca1594650849111221b744104891994206ec08980990e0a1f54a4e8437055e0ab415894cd192e324c65284b12511221e0d488e290f319843318ca307e64a9c64a48218cc2198ca92947708360fcc64a40af85be23b443c80af05c20b7c13688210326197c331832d0282221c45340af912203e443c86f1007e197c17082df04da0cb447688c9015e1bb43708083048e328a464c65f065a198c0c981df0282229c0b481c11901224643c86f1007e197c33182df04da224419688ed193a03c465182472a6e1b7c37580af0326050447b88a6912321e432f866305c20b7c136832d11da20840c988910282229a448cc6f1042064c443c1952712321a378c87911920b7c47688911192234c13e88870cc24acc1fc82e105b60b7c13688dd0de211f4477c65f11dd1bc607c865f0cc6432440286f1065a49a445387b102d212ec640848b2259224646488d304fa221c330866311b62242475c0f12191224643c88c911a609f444388eb18ea22449f98c729123189463d827d0c8a31e463686612566190c16d85e7121e204c63885bf0b3e4a8c4958891098221fa487c647037e071429d48eb85be0fe4469890f04da03c447590c8921f197c331832d24d2229c64e88f782de23d62b48c9e91d7232416f88eb11db197c1968c6e91d72324469827d110e197c16f88eb11da11dc477c32d192923b632f832d193523ae32f93f3065a3272471c05702892386a3d8b3291bf11c445d85e70f5a1e5c23548dd8cc2198c46dc06107f5234e16f88c291930b7c14688c38cbe4eea45dc47129f12246330865f1122303c53485d91809228615a8241222121fe33086a905c218048879115013a4ad21fcc65f05be0cb4450887f003a0b841fc80f1229a31ba1fcc025005622ec88788a110fe198483c8c89007e09b4019801d0916198433181412382064c63784c3015e327437887b1097a106c21a83f9192922ee43f866120f2322401f88a102363204012802b0062190c324866305b609b4074814103264a240d48319192631bc11680f1015e322c376823905ea1cbc75f48a1804a00ac01886430c92197c32382e105b60b7c19688c9118604b464088a101da072418c8c93045a256417a8c8a914321fc16f865f065a198483c8c891142327c2b48033003a198c45d83f9192a4a9c65148c382460704012802b221e122c16f865f065a321c43f88a1193e15a464e80f900ca044432186a905c20b6c46148c990fe0b7c32f832d114e228464f8569193a03e40328111004a00ac32186a905c20b6c0b48c81024644b40e08c870916230e0ef8565032651440d78281192246348318c92917721fc03a8033003a1984331860111760fec22f48bb896218a2458c65f26c9229e32f832d18fd228643f866120f2197c16f832d1946322463f824702de250244ec0f9234521fe00e82e105be21fa44cc4b10831225662285d9150d224644885a10b4632d2448cc8f0b3e3232441c51117f521fe7ec888c90fb42d425d487985c2106c43e889110fe21e465b8ca9195e10bc0488c6090f3224443f8879195a329c215842f1956116c62e4879883621e243fc87f112221f420d86610cc60fcc654487f90fe224420d888308223172441c895088621f416f8882912b224420d86610cc60fcc65648918cbe0b7c19688910876328a448c2df10fe223632f832d18b1222e32f83251945221e01a80212585220e32f832d193e15a464e487f88361b4a43ec41b10fa10cc21a86d318c921f620d86610cc60fcc20d8cad08821b4c62e48798cc2198c1f948758562498a433c013080521964328ef51e2e08e46bc486590ca090411d8d2c90cb3b4c1238d3e90b73fe40e4834690a7214c42d8cc7047e330a42dc241049237c2429cdff1bea335a41fcbd928f10e861d089d484b7393c12d8cf3047a38f241ec1290321096e12d823f19b9052e76d883f029620f476d883f029634aa423c365148120fe76d8245048e08ec69e483d847e349a3e5c5f915851e76214841d1b251b4e083808e8d7315142a38c1a832f17fc2ba86130d02065c2df44e38cb23f0a244c66b17ad0956328864d29f5085e267851109c505f604e80a1231504fe29384f28047036c06886b903be3b5480886b91176036c06881df013e028c29f865504aa1934323853d0ace15940158161003604fc017802d0a0e1b4c2ff821707f6008c1d690b68047008c34380d10146027400d80a11fb21224232879d111a05f41238ddd107d122606d802b02c202847228e170912337a369c6ad074e)) (q (ReplayFast.packedGroup 6 0x370435887d1011212a443a8dc681131f443b78407255236ec04c87ef1ba2127c66b8dc10d620adc0dc80671b9e008c0828089221208c46de82f321e6183443a82571b8e51141e48fc91b911fbe2038089294115466e8840719ae37046d981b9009a372c27d849f080e335c6e086b1056e183c3fe87cd0aa116de2038cd701ce022411785bd0d8e2a2a241cfd71b960154082808d1f8e11346e48c5f1b89101e6dc8dcf020a120c6e884071b7a40040478fd91b6e106c02a823b0b6d101e2038dc51b9e08fc082808f2162106c22686cb9b6e16de12c87ee890736e46e78105090636f42038dc50b6e023c858844d04b250844fd44079b9e08fc0268dcb18be37247e38dc3077610ac2d182a7020a3f6485880391b6e09640f18406809b373c082845b011e42c46e484531b6e01346e244839b9e0414241845b011e372422986cb1b89120e6dc848311160ed41d68c589117120c1798dcb00da373c0118f071b9a0afc08290190c4a09b46e486cb1b8a12c42db9289192a44b46dd8dc1037e36cc0f38db509f6222a241cdcb00da373c0118f071b9a0afc8778db309f6120c80c862504da37243658dc5096216dc9448c951b7637040df81e705ea222c6da4c59a3720c52026c04d18be316266bcdbf058e0c049738fda99ab106c21d84130782370a2dbc4b1020a01b405088d5058a3704076912d056607140df8db31b9a0bd492f85b70e1a413c3ab81e3044208ec6e745b78b6e372c229808b00420e0a667c0230b4616846e291471ba1332e2ce8cc51b920b046dd82bb1b7a0b246e8806705464a743e8860f0d62331e2b38dcc998b0b046dd8099057636f41648dd100ce0a8c07d84930dfa1bd43b887150c16183c2f386b11b8e373429a8db524be330e198817e802306e403382f519821e24840872f0022089a660c00b001a4c0265fcdb3061e370265eccbd020a32ea65ec5bb1b8a373c077803f085e091c04186e502161d546de8cb7854a09bc16b4cb59b8e4b6c6e24caf87520742654c2a504de551c88390c0994f140c0fc4ca58f0a2b5c7da8fa31b8a1674204842f1b9d32862498dc8993f0d0c9b94c9d9b7e41b46db4c9b9f8a372264bc0231b9d3256036810701d9324e214842d1b92158c6e54c9181320abc3c44c8f8182032c247848d0922124c6e28dc71b9a374405192db1e0e24446de4c8d854e0ab46de91191b75321e06080cb24da042c247848d0922124c6de8dc51b8e37346e8891125b531fe1e48fc4878f0f1c92d4c7b9b7e31e61828db298eb36cc639d2df1b6931c620e8dc300aa106c0454c6f880a31b62d18dce91df06ec0db88ef1b6530a6082926d1976316c121803f18c107e60b38db2811307b46db81f9011127ee6dd8db71b7a0a5c1378c2883f307e40fa8dbb040203640838dbd052e09bc4fd844d1b9e165c12c8c29848a28824fdc0351fe5177e0e18d0a89070ed46df404d8776316c24780230bbe1b2c2c38dbd01f6120c2d18db90592013420189fb095a371c45d92091b4127ee082806d225a03b46d981c513f501362c3804d07761e1c3bf8da11852371a632c247048a32ec3658dbc98531e3c373878d0fda316c6308cbb0bbe1b2c2568dbd18521782630c0f9010530a62cf8dd10b4636e416480710f1e1b9c8448023091e01ac07d8f41185232ec08280ed0362070c3c482a91b81120e24184048d9736fc62f8dcb1fae370c8008db7009a177c03680231e0e373415f83bb18b6123c0358c69076a342c0df81c11b6a36cc04b81170a06100c3c3877f0d9636840f28dc7263a36ea2efcc5f1b963f5c6e183bb18b63744109859f24a636f43c690010fda09642ef868721aa36fa62fc10507fe12d42868c5f08ba023a62fc0551fb5317607d84bc98b710a4212841d197631666e58fd71b85311616284ad08de00d413593ff04c930a604c8dbb18d2168c6dc937327fe369260dc26f22652f5e1828dbe974f167c6e182590842494c241c4830bc12e8e719808c84bf0ac412f4b7d8caa1934634859d0b3e50dc6e24b77aa0a2b5e1808dbe950f3f9c6e24a4b889a024219fc33f050a3b5a520c099269d25ee9278db4926b08fc6e7493181f60ad411e8429267124b60e28dcc925714d46e349298b4208fc4938099012e00346dd8db51ff60d0c161826d04cd249e1538069043234147df81e103ce36dc1368dbb050a4934806833f23dd22862d0883b114124960de81b51b9a14d46da49239b921674153883b2222123c24984911b8a37444888dcc9077000c006883a922316740e284af00e616ec6dc8dcf054e08fc011861723a603b46e481051976110448d8dc712223f9a48dc09b091a4442488c1050aca11941e09234921f36cc93891048fd736cc18781668427084c124824519761d5e8588db68427167c21380fb091e084c20290890ead084e07d8427091e084c3abc7af0979084e1dd8dc3002a002415580fb0eae0b5c136859f084e1b8439787eb0106088c2f08cbb1b72160402a82131b6e09bc6d28dba8eaf109c07d848f233e1d5a47bc49d20aa3742477d2511b6923b60d8816491c7373c11d90011b6d237646e8d8f08523e1a46ec41d0846369a469c5fb0bf22b5a464cba117ba0d845df48a7914e2df41b58ba6914f0d941b18b76911b292c5d1488b84ba4284965485b86a6216a443c88704e609bc6ec48879ba6) (q (ReplayFast.packedGroup 6 0x36ec6e382b90952444a67ac2b500ce124c0e381e100f61e2484e872f0fa2089c17a8dbf1b820af441c4ceb805a009c0dd81b91b9a3704257928899bf124c24e84991b9237146e380a3102533661578dba98e711046e74b7789260adc3c449439b8206e46d981b518e5222e03d816090b308f4a6c482b992a117a3f7c73520ca1e3c36e840500120212203c15f1b7d0c2604c826f1f7d0526084808e80f701ec65d814908360c246e280e901aa216203dc14900f637241848dc501d210fc21a8d071b95052603d8dc902920c246e2848d0fdd05663d884b8829301ec6e481c7029205646dc81b1080e06fc0e18cbb1b6a370404b82b322221dc61208dce838f03e462f414998be16741848dc500f637240ac8db900d206c407481c70292104c91783c11b8e026c93a86f2838f05644458db8829316740ac8db90ee2372c0a48dcf048233d400181c68ee30c246e281591b7206c42258dcf1b86090402090f501363362184c3090ee1120e20e9184861301ec6e4848f02b236e420381bf038a070c65d8db51b9a370407c8503105501ee62f8dcf02b236e412081c1037e070c6d98db51b820bd403d8483218e1c347f68007209e1b8c4a1859d2a7901ee18480f71b7a01ec3128dd0861333ac0ac8db9048206c41848dc50b4610bca81888b8566070c6e0430982b236e41208ceb036231a466f8dc7013633ec445807b029237440e18dc116ee36cc1c18033061236fa5bbc2b305ea41cc2ce92809117337c6e3809b02b236e412081c51b9a33ac0d880e91116374467a8dcb16ee420c683cecb1b852dde0ac8db900d206c436e8b77252533d60ac8db9048207146e6844319e933ee66f8dc7013605646dc8241038a3734675841b089e372c0a48cf5810e1b743708705251e37040e681c91b6636d427d925f29b9337e0ac8db9048233ac0d88fe70836113c2248dc3008222846e881c716ef0a9c5bb41c7829205646dc8069036241bc04b8db5038e072466f48a184820ad44504cf183f609aa675c0e9038a373424d84971b8a371c1e4846e99bf243c6e04cd9a5b6371a66bc44f2a65333e07b8c5f809a32ea50cc2ab05b1250e03f808501f210ec2178dc91b863f2c6e24483838206fc6d990671b6905660ac80e7090636fa0acc04d02b124b656b8dc082b324b46e88db3197601ec0ac492d9b66039c496822d29420bcc6e2804d197636fc0df81c5038636d492f8dcd1b82250c8b3492d81aa007c7ec8cbb125a07b46db803f03ea36ec04c81f718be06c40df81c31b6a0d3c6e08331055e28643128dcf1b92110407c849121e928666dd8db71b7a0a5c1378a1892871c1c38790770f1e250c0f081ed03ea36dc6dd825d04da09bc94b8dbc928708bca50859d1b8a373c24d842f18c905660e18dc1038a37340df8db518be039c4a1822f045a05642ce82f31ba2419c38687d120b1250e0e18dc1037e36d462f81f703ea250c6dd485990b2023262fcccf1b6603540738c5f19763f6400f8bd70459317e6678db301ce36fc62f830525d9333e0738cd705e6013465d8ccf00f601f46e88c5f037e07140f6929b24be3734a50859d1b8a459c281849b0e1e1e3c2044cd781aa039c116801f03da3f6462f8cba999f373c65d81b101ce091c1248db71b7e36f4976830506020bcc6d98dc1037e4a5c6da925f04fa419c6dd87070662096638a817e82b3039c1178dcf2942371411682f30b3a06c406a8ccf04b232ec21781c51b9a126c5eb8db30a0631947f7815884b3373c7ec8fd700a6509412c8946999f372c49694a11b8a13e44a24943869e250a62fcdb7048e373a0a4c1c124e101ee6e78dbf01ce05246dc807b1b66120e182848298b3127424984991b8a37246e38b7d889e3f9a0a4c5a1048205243b8c1c11b65052615a81c5038637346e082f5044a1cd43b8905880f7070c6e081c51b9a1ac424f8dbf029249c4302806718be03e403d8dc91b9e1b145be8c590ff64224632807914de113c6e24c658a06102262fc1c31b820adc0e28dcd0d62127c0df8db5012e06c407380cf0dfa1db43b8860f0b3a08cc95482f31cf236ea62cc1c31b820adc0e28dcd0d62127c3078b7d81d2039c634859d16fa548a5d3d505013236ea5bbc6251b7927ee179822c9117019415a85a104321f5400395688ffb01cc01180ed24c20a8c16382bd1b7636e46de81e7199e088c39a87712302179c3f7d3df1b8d1f3e24584a31b92110407c84bc8d8f03e487a45b79fb232ea2a8c10b1b7914de01185371b8215445bb8dba8a6f0aa415b85368aa30a9415885379b7a374408784a72211120e116803102c50226085912c809b120c0448dc5080e373c0268dcb18be37247e38dc3077636fc8588fdb04b2007c00e815f1b6613f429b9485174e374229bd4251509120e6df85511b6602246e2840719ae37046e7802300da42c47ed84831b6e096400f824518ca36f46e482bb0a6e189422d91d3045e0c1c6e88dcb1b9a1b1c78f84fd0d623102044c4071b9e04140448dbf2162023c6db8453048a36f429b83b5060e405c1964089811215462038bd721dd02266e7840700da04140448dcd038a008c25780ed0592442404784510c5d02266d987ef0aa216742038cd71b8237443588549037204140268dcb09f616dc04487cf26ba3724228952d1f91022620392a91b761fbc6e8849f19ae) (ReplayFast.packedGroup 6 0x17843a0876b0f1243041b7837305a614d48268dcd0e62152c7f692468bc31cbc8ae8f82855f01e46d981b902220abc0bf430585e608c2157c0791b6606e404c8067018a1c5c38c86e1019e09746dc8305055d16de65d85a59e82373a182c2c91ba2124c6e48c59091601e40198dcf1f8a3fcc65d841b24e2549a157c48b00660094015807b01da10642dd8dd1092649b212ec71b0ede1d1438b872f03ce0bd412e822105a6450203cc2af00f237441648db9060a0b146dd801d01ae0afc6de85a5209a0bcc63745a5847a16da182c2af00f237440918db5059637041628dbb06621694088825984b21cb203cc2af060a36f415c82bb1b7636e42f0872d00f2167439588e30ee232ea03cc5e10e5a0abc1828dbd057636e403481231b6a0af46e082b91b760cc40f38125069e169404b80c517ae1bd43ab8dc50b4e07ac4718cbb00f225da3abc2af01d61d3e01984188bc3048c6da82af060a36f415e8dc1057236ec19885a5022209622d4c5b508310c162d48db91b7e0c1463745a9926a333c2f08dcd093e16a236dcccf0b4e34143ab46cb9142373a2f2c08708363fca2f0cccf018a00cc00e80310bca124c24e849917ae37246e28dc70b3a45e4a6f8c7f0836370c65d8dcf1e821b2c37287550fda0b5c87f85e08bcb333c2d4cc5f0b4a048c6da8097018a0abc075803300f616a46e285a7235241ca2d4c4191fe6167420d91108b4b0abc07580d7024636d40628025005602fc06581b7036a37346e08fdd009a4a241638dd1197636f46dc823d0a9e371464993388a9f01ec181c7fd1b9d0abe012802b00f60c0c07682af1ba2043404493a91b7913fe6e3859d25b511b662d933919750abe27f83030a9e37040938125006631a4a49859d0b623714157846f1b8d0abe236802b004a01ec18180ed01de0abc6dc80c5092a01349368c5b0d9232ea27fc46d0056009403d830301da03bc2a78dc1055e36e403481231b6a025c0628111006600c435e8dcd036e11bc6e384972526033c84e874f0e32413c9ad832f04d636ec82682f3071e0e6c16e82d91b7911b60158303055e36e4199c7cd1b9d0c0e2a78dc1055e36e4091812501b223b41818333126a36f46df919b07523fe417243338246049c1998dc5095e12a42a04333996a37241578db911da0c0c6dd81e7091601a40918db5012e03140888c6718d6202c6e884b3095a37346e381b718b60efc06787890dfa086438c90890f3e16942d4935b02f653842368469066613fc2f286da9017079c24581231b6a031400e81eb0b4e1cd4520878f036e202c6e683bf0956371a65ac8ed060636ec24580d90a9e37041578db9024636d4062802b094644ec2528dc51ba237342d381b7148123b60918127038e372425284a10a810c0e2a78dc1196a36fc18188ec996b32d4255803101ca09aa405c48b01b210144058cbc996b048c6da8097018a122c1578db900d2033c38c8cb51ba21e2484480d9022200740188dc704d60cbc9ad8dcd095e12946e28dc90b4e0efc87c8405197b32ec20d808c996b044401884b318e237323e6c07b047e09046de8c951975153e0918db5036a04942a7871906be044401885bd198636ea2a7c54f0e86048c6da81b5055e36e40348097024e04940628c69019e1f34247848d1b8a371c2d892da8f9b153c0918db5036a025c06282af1b7201a43a180cf0056009403d848b0f3749b40764743804a00ac03d80ef038e03b42538dc88a9f048c6da81b506be0494012802b006201ec6e8874301de071c0768dc9094612942508dc51b9a371c358854f0f3620bc2de8dba8a9f071c6e484a51b9a03043e6854e991b16846e74bd7893a126465a47439ba2048c6da81b506be0abc6dc8069012e04940628111006216f46dd81e706621d0c13085e71b8e32345eb80ce991b00cc245846e8e8704443a18bd78e3205fa2dec26b25c20992157cbd7055d16d62da85bd0cad31c69ad832f04d531be03d8164862700c411742af806208b2062c0c5054600c411680c5055e374415b892c85df0c4c0ad42af818a0a8c088803118de129c25884b3095a37246e28dcd1b8e0abc11a82f318b60bbc6d9850322ce0c4e7f794e085df00c406282a3055e08d46348123024e0c4c1878dc125c63362157cc6f096237142568dc7077e12cc6e684a71b920314066811100660074012802b18d216746e78427080a1e1c38a82af065e0bbc9ad833d025636d2157cc6f0c3a16742568dc7096637342588dc5018a0a8c088803100f609ac6dd82af1b820e6488582f323a236ca637c0c505460094015803100f603b4637826b1b760abc6e0822f197a3272637c02b054600940628033003a00c463482ef09b608bc19ec5b31dc5031e9708da5069d03161518025005600c403d8db9054e0ab46de8dbb018a443c13240c59b720ab46dd82a3006209ac15a8dd1095a371c2588dc5077e12cc6e68025191a37241568dbb054e36f41598dc1019a031c062811100660074015832f05de0d0c19e8db526b61c5c8448ed71b6e078c366803f197631c46374c8d856a374403d84a7191931d60dd81b718e933d60b08db28f9f168415a824104461cd43d887ce99d7179c6dd402d806201ec0fc8493038e167401a806719d600b46dc81f51b760264158909d0fa2182c2f393dd1b8d00b6675802d004e01ec67a80990136)))) (q (q (ReplayFast.packedGroup 6 0x94015807b03d207ac07781c7199e0c140768dc91b7a0bd425284a11b8236fc6e68dc70752457c48a41eb819e371424e82251b72169c03c8db30366025c03380c5213a1bf4827878f044e09446de89350db607ac65d8015000e102c0a8906e84a301e46d982251b72089c6df82f51b82033c6e2849d0366031404b8067213a1f440f485a700f620e2113c0cf1b8a127403c8db30366031404b80670dfa1e3c84e904f044a36e42d3811120ea41cc1138935002a078c6de84051b6e106c03e8fcf197507a60678dc5093a08946dc85a700f205dc6d981b3012e019c0628111004a00ac03d8c6718d60bcc176812d099a0c1484e86fd20ea4204839904f0f1e140c2828935044e37346de801503c607a489284050e6e372403e842704a10c160678dc500f236cc0888025005601ec07781c701da372425284a11b9a47446e34225806208941828ccf123236f2182c2250e1a00c418285e48e1b033c6e28025005601ec24e848f1ba2372416490948e172b5c11645e5819e371403c8db3012e06cc08880c5210213f4263cdcb0a060cfe2b28dcc85b3122c247879a844b01e40678177044a0b242d98033003a0094015803118d2136c5ba822c844b429c05585bf0ca204b2095c4a31b91033e0268cbb044a167409582f300f236cc0628033004a00ac0678db905ea37046df82d9017e06ec0d9814d1b9a36d425783ab249e4a246dd8dbd03ce08f411190650dba179216cc0cf1b72013465d8771005601e46d9812b05ea370406282250b3a131c0268cbb0c220bcc03d8dbf05b236f41d4838f102637240e38a411b76493c6da80970432078c19f8db685b3031466784c7044a16740268cbb047a29046dd80791b6604ac17a8dc105e6249c16c8097073625ea16ccccf124e0b6400693430ea5184615e82c31b7a36ec667823d1481033e0268cbb098e04ac17980791b66019c01890ab2a0a08b46e78dbd1b760b1c66782491b8206e4067929d06c21d54a8345bb81b23fca263c4c70b763702263c4c71976032c112859d02560bcc03c8db3006600c417a8db9045a331464d45bb898e32ec2458033004a00ac03d810501da0b2c6e88fc51941131e245812b05e601e46d98025005600c403d85bb098e49c462c8dd124ce36e417a8dc10596321c07645bb891604ac179802b006201ec2dd80d71b9e09241208dbd221236e22ddc22d0ee236e2263c4c70182122c01985e4898f00942638c8f1b91131e019848b0222032c03c8db30dba1c140aa8ff30256113c6e58dcf09f637340878dbd0492131c37287550dba4194060848b044a04ac012802b00f603b43088db90b760b1ca718dd11b8236ec50c8361019d1846112859d025601e46d9802500f60bd439586099b8249846dd410f80f236cc012802b00f6043a112c033044a1062087d189021e370488482f51b71152e02083f912550c0e1a18dba844b04ac17980791b6600cc01880eb091612bc25184b1046a37346e48dd11b7206ec0e38415083601343658cba825701e46d98067018a0444019812b091612bc25484a31b9a371c6e481bb0136071c37e90810f6213ec6e58225082a106c22588bb1b85089609584af1b9a01e46d9848b0376128c6e481c7018a12a46e3809b00ce1bf43d880d9003a10340468cbb1b9e110425e412b80663fcc03c841b02563fb4371804d197608946dc83031b7a152c938844b0b4b16946e1454b999e549c6e7436f889e11249388dcf2106370a181c03100f60dbc15d854a844b013465d812b1fda1b8c386904f0836031415782251b7a03041b74225883603143b8822501050abe11e8859044b001c110412b883601e46d9803300f631a43088dc10c1202fc06581b306de36d46de804d025204ac65d82af1b7208f420c82250b6249b41818dd0844b031401984190b3a08948cf8734855f0b1c15746098c22370420d80791b6603140888033004a00ac0a9804d083232ec2ce9271089e37246e79289038e323c3044611883601e46d980c5022200cc01281b902a610642ce804d197649c42278dc91b9e323c0e3836f0c1316d46dc85e18b7618ba2dac241107641ca1b7c0791b66019c062811100660dbc15f82bb057a0ae46e88db91b8236ec0dc80990bc21e240e38dc91fe6113c6e785a11f06413c228870d197649c48e745a98e163e0a1b7c025005601ec88942af80f236cc0188c69037606cc6e68db50a6604a42da822e819f00ac03d82af1b7a0dbc6dc80cf2241152e66f8dd10b7608ba1b9c2bb006227ea067c2af1b7a0dbc6dc82bb00f236cc0dc809900ce0314018848b095e12a425880cf213a37346e38dd10eda1f442f390f30d620bcc308859d04690dbe03c8db30372026403380c505ea0dbc24584af0962033c6e68dd10eda43ca1b7c0791b660bd40f382af1b7a06e404c8067018a00cc012802b00f617843a0876b0f1209841b986091ba20afc88942af80f236cc0dc809900ce0314019836f1b8e0abc6dc82f50a9617843c4848d092e331c6e4454b891612bc258929d1b9a16a46e842af855e36d4095812900f236cc0dc8067006231a42da854b01d6122c25784b1046a4a746e68dd105e616a63b790f28a9731a41578db5025204ac2da874e86df0abc6da812b025200cc63484a906de16a46dc436f89520abc6da80791b6606e404c8067018a044401981e705ea) (ReplayFast.packedGroup 6 0x91493542d9837606f465f425984b2373424881c7254636dc01f8dcf0882091c12ed1a101050966257841904b2372c21f81c7006a0ee41e083c91b86371c24692a9290a36ec46f8dd084b312bc9898c731b86106496d8041005e371c6e782511b7a09241fc425180f64482113c01100f613f43f54225847a0a9c667801100f61b843978087055e49c4179816683d712d411e8ccf124507a66d981b9121d043e6e0839b06e1033e0678db30046333c6de81c71b9201ec03a80c11026371421785671b9a140c42a8fb31309033e0e3810f1b91030665d8ccf1b7a071c6e480c1002201ec15f82bb057237446dc8dbb0b42090439580cf1b8a10bc3f78161021d033e65d80cf02b7004444540cf838e37246d980cf021f15a493840cf999e36f415d8db9057a370417a8241057e37442d082b91b761cac83286dd0e623fb40e38dc9017e054c0028085083610ec2088dc2818b10bc929407980f601c4a718dbb0dca1d5436e879500ca008c076910905920b1c6de8dd11b82333c124849923be28641b388748023033c6e281e91b6a004424d849512563732008c025005601ec1128dcd021e00446e884b301da49b40ad810f002237440f582251b9a089c12e82511b72033c6e280791b66019c0628025005601347838c5b197636f48b782590f1a1e3c82786e7055e05340434259819e371462d82251b9a09740f48db529c224aa0adc0111ba209446dc82251b9a0094015804d1e0e32ec11e8dbc8023096408782251b9a00940f48db502b636f48978dc904ba01e46d982511b72089c06280cf1b8a169c0088dc10056013494283ad18b632ec25594a7252a08e46e3878d1b6e1f4413e8ceb0c15096608782251b9a00940f48db502b636f48978dc9019e37141288db9044e0314026846c82b7033c6e282511b7208946e6810f004a00ac02691d3197624c46e4410f84ba09446dc82251b9a07a46da80791b66031408885351b8e026c087815b1ba20b2c6e081b92201056e08781e91b6a08946e685351b8e09741288db9019e371403c8db3018a169c00891171b82179c1618dba821f03ac12e82251b9a01e46d98111017e071c6678dc91b7a043c15f82b902b637446dd87070f2e096212ec0cf1b8a01e46d984fd1b96089419f425184a20b046dd8099018a0aec6de8ccf00f236cc03382c71b8206e437e879f059237441128dcd04b307a46da80cf1b8a14d44178dc684a3096412880cf1b8a01e46d981110062013465d842906261674204878b1fda08b417992471259096612882251b9a07a46da80cf1b8a01e46d980c5006209740a7804d197614d46e382591ff9097662f80791b6608946e68227018a0444018825d0dee06e46e080310e1509761128dcd03d236d404d892a84a308946e680250056474c6e44227804a00ac03d80ef038e03b42528dc8844b00c41128db9044e0b1c4fd82251b72089c16380791b6606ec0678dc50a0607a46da80c5022209448408099193e36ea128c03104b9089e1128db9006237041138251199e36f415d825d860a09662ce822e84a337040678dc5022201e46d9822722ce41ec1128db90376140c03380c5210232446dd82c103d5089e1128db906e636f466782f300f236cc0dd80310462332c116422580f236cc11282f504b23702112c2251b7a033c6e282271ba2169c12880791b6606ec28180c502220c14660908084b308946de80cf1b8a089c6e885a704a2152403d82f31b7e0ea41cb9407065509460678dc500f236cc08882b9057a36ec6e082f50b52459a113c2251b7a01e46d981bb019e371428181e91b6a0314088807b057e1d0c0f5908105e60bd46e083ad02160e3c0c281de83d707a46da8031013207ac6dd422598be333c03c8db30376033c6e28503018a08f4007cc6d001d07ae0c7826a801f4784007840a83d3033c6e280791b66019c0628097036608946dc82591b7a0944667859d03d23734281849b0dfa1e3c632840b083600541dd82191b8608f4a568cba83d30964128822500f205dc85380cf1b8a07a424a8dc711ee17120f4c1e91ba2089c6e086bd04b236f40f5807b199e01e46d981b3012e019c06281110dea1c5412e82f307320cbc0bf425d812e08946dc80791b6606cc12c8dbd199e09442ce80c5126a41ca113c2591b7a08946dc80791b660bd4113425983d23744012802b00f60afc3a1911303d2374403c8db30366025c0678dc500ce031424584ad0966129c37e8dc71b9a37243c7825c84a307a46e880791b6606cc04b80cf1b8a019c0628dbd199e096437e878f04a212b425984a71b8e37346e4825d877e140c62d840284a3033c6e280791b6601ec0f48dd11b7a07ac12882251b720bd46e0825d1b9a140c015802501da333c0d980c5012e019c12c86fd0fa6520c357855284bb00ac01292d101d9096603c8db3044a36e412882f51b8236f40f581e91ba2033c6e28025005601ec245849b01da4b446e642519b7a089e0f58ccf0bca033c6e28025005601ec16c41eb83d237441128db900f236cc0d980c502220b2c1628dc11b760cc412e817e83d308946dc80791b6606cc04b80cf1b8a03142d3849d03d207ac6de8ccf0db6089c65d82f50c2237020f5c1e9019e37141128db900f236cc0d9811105720af46dd8dc106620bd412c882883d3033c6e282251b72169c03c8db30222)) (q (ReplayFast.packedGroup 6 0x71e6e8812b1b8a128c0af802d000a36e4153804d197608f4667807b0836113c11286cb1b9e1d4c3fd85a10ffa286430783671b81059e002802d1ba2059c6e0815f1b72013465d8ccf038e106c49286ca838f04ac543416782563714251815f009a32ec01680051b7208f42a7415f82563714039802d000a36e4153804d197608f4667807b0916056c0af81e924e237049308dbb02ce37240e381eb1ba23f2c6e1804100fe1b746e790650b421caa0b3c1671b9a00b40028db9054e333c0268cbb047a056c0af81e91b8204ac6e28073092612346e88dc701463f720f5c07b0256371403981c71ba212646e3848b005a00146dc82a7199e013465d823d02b6057c0f48dc124c236ec2ce872b1fce419436e836e838f059c6e6802d000a36e41538ccf009a32ec11e815b02be07a46e0812b1b8a01cc64b8fdc82cf00b40028db9054e333c0268cbb047a056c0af81e91b8204ac6e2807300f6124424f84971b9237446e382cb20fd057e0958dc500e601ec62c8dd102be373424884971b92371c227907f0c2e48ba0afcc591ba2032c0958dc5005a333c9898dc302be372422789112501057e0268cbb019604ac6e2802d000a36e424684351b8e07ac96d412b82be032c095414d85e6004403d814d03f1053e008807b029e33d20afc0051b7231b40268cbb005a08f41538ccf07f2373a095c12b1b9200b40028db9054e013465d823d199e057c2ce8dcf07f2126c663415f8256372401680051b72013465d8dcf0b46231c8138cc6825700b40028db9054e013465d823d199e10a42478c6d0d91043e03287d50f1243d48b786dd0e5e001c0438151044101e617a8cf4800b0014164802d274a0014016804d197601e40b382a3059237441608dbb058e3704087841b199e013465d80110256071c36e80871b7e15a40af9270838f0264667804d1976019439e877b0f2a1f5430681bd036a0db46e68db504c214d400a8fe51b8d04ae1648dd1093e331a087c04d1976333c20d809900ca00442f38dc72a1e370c02080830dba36fc0af8db303721f5424e93df1b8901e600282c11b760b246e8802d199e013465d8dcf049201e46db873f196e179c3a98dc70dc2543c7a08dc280f300b40028dcf009a32ec12482a301d601c4667801103da01e4a778dc31e821b943aa82d704da40f4237407983da00b40268cbb049200141608dbb0592374415180eb01ba01c40088dc70bce01e47a08dc300c200dc1e08dc5085e29aa002c07100f600146e4907f1b8e04ac0878dc482cf09246e7412b800a3724038807b094604aa087c0051b9201c403d810f1b9a1294095cc9701d9043e0028dc900e2373c016804d197601ec01180ed094e37442cf82ab18ea4212002c071005a0b3c0268cbb00f6373c0118249088203b408782451b8a084c6e88305096612b411a8dcd1b8e0bcc16c8c7b0a060bbca7080050f1e1b9c060410f9b9e00b425a82cf021e17846e2410f8b3a122c0268cbb088200b41098dd1095a371c87c90890f5e3172016cdbd005a373a067c5e704bd0316a829043053d03062148c60807308e40f1803f18c2082439486e4805b013465d801100f6008c016859d073200e46dc82512546101c6db803f018237142cf842f1ba2020c25684b30dba371c6e6878529c236fc2818c79194d03060268cbb04b204aa01cc02d004601ec2d085a31ba2371415f829a805b013465d802d00e236e41208889005a01cc038806f063a00e4342831b01c601ec6348f94807336fc016803900e601c42e180e300f632bc1d48913072d00e60268cbb00e236e412080731b8a01bc0678dc1056607a41fc848f0ad23722016c04d197601ec634802d048236e46df82bb1f2900b61b98dd10046013465d807b080a00b46dc85c3056a0ee488a80ed1b76030415e80990e56370439790650dba00e4043815b1b6649c40dc82f518b216d201cc04d197610ec2218dc31b964c4c62c928f1b9900b620283731ba2008c0268cbb002201ec884848b005a371405580391b92128425285371b8e373406290431b6e102c0b380ce818b013465d83bf018a1e2c3b6809b085e0aec03d8c6905e60b6436780cf061e043c6854039809a32ec2178023002231a40e3840b1b6e410c0f68685078e370c18480410f1e1b9c630402d89160aec011801100f6204c2078dc908da00e47f58229005911b60268cbb0576008c03d88131b9211040e3825c880b008c0268cbb00f610146dc825105764a8c6db84070816371440982591b91101e0268cbb0022101c0674411a06a08ba205c04d197610bc01f848b002201ec8eb80831b8e1b7425587851b9a10246328c7b194d10161b98dd10046013465d807b056a0ee488a80ed1b76030439590650dba10146e2849d07f110160268cbb19aa013465d8087010601040ad8dc324e20f04225841287730ad4011804d197601ec075848b07720fe46e28813095e12a46e48dcd1b8e110448d87cf036e06f40f38db51b8236ec1a1927f03c636da1fcc42f0d910ee60268cbb02b6033a1ccc04d197609041238db9254636da1b9c07b057e31a47ca8dbe86e301547ec433f87820f246e18dc7086622ea189c4ad057e3252184c48f083a454a182cdd10966373403581c7091607b40fa8db71b760a9418482d911dd09166de8ccf096212a46e88dc7045e07b40fa8db71b76) (q (ReplayFast.packedGroup 6 0xa946dd82ab1ba20a9c6dc8ad71f69000e00280d30006323c9364003800636e40058dbf0602453a001c00b1b7e0eac0268cbb00f6000c6db81e3000a03bc06b800b00ee001c36e906504420bcc006873d008236f46548dbb0446056c6d98079249e087c0d98db4801b000c6db81e300ee001c36e9065044236fc005800501de013465d8065029a1f541d5800c800f000c6db804d197600fc03b815b000a03bc06c807f24e249b40e380c1005a370a001c077000a034c0268cbb0022000c93680870dba071c6e180070e6a1cbc827878f001e026404d8dbb2aba371a007c04d197600140ad8db324da071c6e1927101de01943c492b7029e37349898dc5085245b4060400780ee00140ad8db3009a32ec001926d010e1b740e38dc300c2001c3d5810b1b7a002c93880ef044608842ce814d02a2003c6e78dc512520cfc22592d31ba1001e0268cbb038e370c00280d301a200440f08007006e03041e08dc4810f002c0268cbb02b636cc0018dbf075601dc00280ef00ca31a4832800d0faa05340d98221209a36d40f08dbb249a0a1414386ac801b026404b800d1b7636d46588220800701dc00280ef008236f4087839b21c201dc00280ef009a32ec03f80870006030a087c0411b7a01dc005815b1b66001406b804d197601ec03c80c3036606ec6da8dcd24da021c36e9065021e37144988dd103a21af41798395209a0c0a087c00502b636cc93681bb1b9a06cc6da807701b2034c068804d19760044087812b0a96370a095c061078200dc0f082230b3a458a087c00502b636cc93681bb1b9a013465d8435087e043c6e14087800a056c6d9926d03763734077804d197651dc0438dc318b610fc6e2810fa626372a061c0411b7a01dc0ad8db3000a03bc06c804d197601943ea878920de3e6436e872f000e021c111841b0802167420b8dc480f3056c6d9800501de013465d8099012e030c6dd8db519621cca03bc00501b2035c0688332805b3b2c6e2400b800a1544005804d197600b4121823d025636dc0f68db8805b0014077804d197601940ad8db31b8206e401687890e5e1f5436e80d900f2370c0a98db905ea171c83982af021e167403b80c122c637120a9c00b009a32ec0a9803f1b6e07b400280d70459054e005815b1b6637040dc804d1976019400280ef005a1f5436e80d724da4bb40af8db6805b002c6e0815b1b66001406b80d30022026404d800d1b76371c0168db703de53bc6e1812b00f21b74832815325da36e20a9c2f5044104ae00280d7009a32ec11e822d1b7101e6002804d1976071c936402d8016056c6d98dc1009a32ec121802d1b720bd443d402d974e002e6e08005005a36e403c812b1b8649b400880991b7607d404d8dc7000a034ca778db7012e36d4005800305e6056c6d981b901de03640268cbb008236f40a9927102be1b743828ecb1b8a459c29a8dcc82bf013465d8243000a03bc639808282a7054c82b9516825700142a880790136371c04c8dbb000a03bc0268cbb02561b943aa8dcf04920b5c136931e825701342db407982b636cc0dc800501de013465d80650faa1b74087804100f216946de410fa4da001203cc15b1b6606e40268cbb000a03bc06980d1002231a40208dbd1b7e0bf418380791b6e00fc1218c7321e901e60f683c68083042c002402d82b636cc6e081b9000a03bc0268cbb005a1dc42e3402d85e6056c6d98dc10372001407780d9009a32ec938926d021636f411e802d1b863b2c6e28429021e000c00691b310b100b602081c7086a43d436e800d20ca0882007c00501de003a002c12b1b8a01e400284af18ea3732002c079009a32ec0ad8db303763734002856524e100160958dc5009a32ec01680051b7208f403c815b1b6606e46e0807b00e649846dd82a7199e057c36e86e520ca1d5439582d7183616741368db7207a10620afc1671b9204ac6e2804d197600b40028db9047a333c0e380871b86106c8ba407982ce37240af812b1b8a00b40028db9054e013465d823d199e01e46e18041086a43d441d809b09fd01e60f38dbb0142057c0958dc500e600b40028db9054e013465d823d199e019403d83c100f21e2404d8dc7095203b41628dd103d2167441d81eb88363f9a0f4c0051b7232344634079825637140f48ff303d2057c0958dc5009a32ec01680051b7208f466784a91b8e026c20a859d00f2249c6e041e782ce37240af812b1b8a00b40028db9054e013465d823d199e019403d809903ce290494e87890b3a1d143e886e1038e370c1e081e9245e4b4c2098dc71ba203ac2f3904904c218341cd836322c237020f4c04d197600b40028db9047a059c6e486e1038e370c0958dc50836112c11241c7808210d4630416782be04ac6e28073005a00146dc82a7009a32ec11e8ccf00ca01ec25181671b9e008c07682c51b7602640e3878914821b842ce8f411f96370a0e3c1670256371403984a300f6373c01180ed0596250a0b3c1c7025637140f581671b8e37440958dc5094601ec03981f903d249846dd85e7000a36e40af802d054e013465d823d0e8e1caa0fcc1671b8e026c0958dc50946057c039802d000a36e4153804d197608f4667807b03f2290403c860883f304ac6e281c703d71674a99407982be00b40028db9054e013465d823d199e004403d807920e507a66e081bd198d) (ReplayFast.packedGroup 6 0x175c91245378fa2182a252cb4513a22dc433393630a8e13fc5b884c7164e129458a8b5b0a6e25aa263c15b166e153c26385dd1471153e0ad8c32898f076c4e8854f16e24d8c2228659115a2044263454f919a232c0d3815b088a2cdc4898b6911d22c040ea854f12d615ac2908b5b2a66059420090148a9f15a40ee81d523f655bc8de862c898f2d142a386d1268a17e47fb866116c511160ad8b370bfe18045b18b4515660f5c2eb8445098e203c3ec9440888b056c59b85ff16c6175c5a283d7034e244c5b4856f11ce1f7c3c9854f0ad612d45ad85150889153e2ff8b63168a056c59b81a712262da42b788e70fba2054286903282b7069c262855316de056c48985a916d217c42ff93db0ad62d8c5a28b5116b614342e5856f07b601341a4d3b70b11056e26281a7069217fc0ad93db0a9e15ac5b18b4516a2203c28683db0f6a4fba1a4c4c5034e232c46685a5229218a4869850d0692042c07684ad0a7a14e432391bd1d6a1ab22d4c5a516b625ac2938b510aa62dbc26288cb119a434ca1391f713a2169e2a281310dae085a2d2c4c5034e15aa2a9c4c5034e4e520adcb450a862d440ad93da8a9f17fc5b18b71034e131c59b84c523ea15aa263cb710cce175c56c8688894b18041a984a52a8a2d42252cb710cce1294300834916e2153c456880f0f6a2d142a193ef098e130c318454f919623348a486310c562cdc26584c30ba203b430b8b68894b0b3c16f84a48a6f25fc7d5434986922d44331853716e1152e03e8a388a6f2d1433381d303aa2744593854728621a349a2881927fe1de4a488b14869303a41a48b45098f0f4c1ea83db166e2d8c26285ff123e39621a4cb5b098e530c5b841a78a962d140ad8b510a86131459b83d506922dbc2ab8b7129862d6a0adc5370a962d142b184b506922dbc32c815b034e27442ac854f15663e340568c770aa348cc1e983ee8a9f198c9ff92332a8a4874269950f22a214fa0d3c15b0a96158c26283490aae0694aa2921d09a64f940d345378a6e2d6a2a5c8cd1196056c1e3453786922dbc28c896a89ff4d1452c44a5a1a22c9a1a4c15b0a92232c4668b5b0692158c294852d16a22cdc252941b0c522dc430284ff0a6e1ecc9cb9007281e2d8a29bc671248113fe1a4852916a2131e2a18b44894b2d6c1a4852916a2133c2968b370a1a15245b4902d0f7e1ed4a0c8b44893315bc2e685aa86930d2448e8b70869344f45b48b5b02b61abc2638b3722fe100424c8b63094a130c27f83490a0b175451c44ffa02e19fc580913d16d2100430f82c91472175410e8f22894b12949ab44c7898a18a4252c4b31cb112665ad8b45227a2da420085cd0ade0f5c3e087df0f2628e44b58517176d0d2632f88cb119a18a431590171fa646ac8c4867f164e4ecc7be415b8aca155c5b885ff16c6196c3008ab3168a1aac2f8854916b619c42aa849902b60d24593415b8c022acc5a285ff16c6076c4b589d1098e2d44919921d02b61292263c3db099e04c438f44a589a6487429f81e908dd12665a285430a8e2d444e8923309a648740d08c2f0a7d0d265b89363104a1adc390835f27660d8c58a82e9069205dc0c4890913a111b62ae81dd23f5053e0a78f928827155ca03415386ae054a208c65505d20bac0c8902a88173cc470682711e7904a6174812929d509ee05685471f6e09ea203c65b0cba2fc2202c2a1052e0d4ca9a43f9898a14ba1f0c3e10a2a25521f0c3e10a32147c5f743e1930614444c243c7aab618c2052c0a5110e375a1dcc21d02a20bea1ccc31906360b1c2084373858e08d21b7c5291fa50db62b7821e86cf1964854433f86a250aa19ac69f05ce2022199c04707ba1e0c058431d92fe4832187c00f0b810c1e28c88fc860b194c17682eb07ce4c6a181c6810ab6187435f41cb8322072c29c43019b1a11cc6c542c191b23aba159c2b3058229d2052c0a5110e39f413a8e9485f30294138889a85eb0f347f942ef81ae465a16ccb3305af2cb41ed8b2e85834a8415983d514cd0ace76692a0855f273c5a7813112d10a7e07f80ba85372ea434641fd8bfe07f2143d1550d850a161b0836b17a1091e1238587010a4c641f04261822a1c020d7c05d00b206ba12fc1770a92150212cc6d10c761622128c357008109161e68414844f1f842c542258be64ae2111c36126d9088630082df0c61087e1ed884e842718ec7dd41718d1e05c4388881683eb15140fa4209a5be3694aa841f98c0218c20fac131241d07a601980210279079e05184ab2505074635583b6838f3a7c72b81691ae5059e6ba81671c3605bc67f416782da05ac671415f8c9a195418c415b823a55020a9c2df076d053e46e84351b31053633f812ba5be0c62087c2ad148103362698667243a13d428683d32801030e2fe89f4810f1c0c09a407f85f213ec400407b86d60b9c0a885191b0501e612b833480ef1444026c4cf07b6150c27040418c025512016cfc7200218c2008c3552a89003e329864b062d003624881bd0fa9002e1659286801301b422c9416800f124407a847302f61c7438c879f0dde11a400480b0800b016c6fc4003800600140858dbd055237041528dbb055637441538db9019a056c6d9804d1976001c6e2800b0dba329411384c6801700140858dbd000e371400182a91b820a9c6dc8c291939001e00182a91b82)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x225e11e92d68c77018c45b889700de01c431d94cb26964bcc2968fd0912f1a6407180e1112e0e5c459889700e601c403188d7120e0d9446f86950cfa54fc48048e3899e4cfa46fc07100de403a46ec2431a95236646c88dd189a176c60748dd8baa173c60448d994da2a442e68a968e5f1cbc6d594d11f2d2336329864f0caa1714a1a80aa8e5f3d0c3978d9c919719342959008919315140988216918f15e40f68594915b48b4a3448a78d4e18a2445c09f270d22261378de88b770f0422685ba861311f4023841d07760c24ab383de893b1274204434786a60d1a059c48d08e612e485a80b2910f18048a442c191b20b046ef847d1d71221624984bc90f707142b548758d860e742b5485980b2085242ac4cb0c59213e34d869f1789029e0538d6a907b12b4237412d89b604b241dc48323b2472a41cc09721d520be27d86ae868307241a0883c80030a9c07b8001261920a61a8834690273ea47d793b8901703949014809901226cc2e589b09013173c2ec8a128ffb54ac52a47fb947a1fbe1028ab68fdb151c2a189e88fd701541fd47e18a8e26323e8c5670c591f3e5af87cd8a222d523e0c7c10f9a25d428889728f9b144c28f8b9a8f8325c45c88519172d0d361a680028f7f026415287888f674e0c0e847438c061d0c10583e6844f17ec1698205044d1e9e32786530b811e7e5778ae90bee31423cec5fb0bf22aa23cdc55712251e563559423051618c23c9c0e903bd1e462e6856f0f811e3632d8ec28f07211c5d8476b8ed62cd42ee8a368ee326d4508476f93da174c4d3476d8ae650ea3b5c5d31d51101638184048eaf070c143475599ca05b470e4753873e42bc85147438e86164a3a7c3a116a91d1e019802102891d163a285d90bba2f323a2c9e314b51d0e902820d0b351d060af82c70c751b56239848d0da91cfe4b689d302622d4a39ecfad25150e6632983988aff20f42bf81908e6f415429c4735914e2322399c64f0c92195467847318ca6193c32a81fb17bd072e0e5853e8a0b17e4282439d821a0e72397c4270f391cb62fb8bb48e57124ca2446f780621bda37ac6510de90bc62c082f08ddf1bbc3af4729847a4a4238fc4952649091632282448907123c241471d820e2e8a189c0a306251c6e07895108e2f0b7c89b470d807654da385c4f929c91b9634386e48db7180436d470382063aaa32ec65d23e51c062f9921a8df701d472446f7803a4bc237ac4d916f11bbe97794468dcb199c3d346db86ae526a36bc3e1132d1b3e2f993c28d970bac9e546c98bae4f221e5c3c1079613d235ec0ff1d551ace07f8e6883e301740f846b1827a050402f92328d5f06cca8f467984e25482323c05b07860fda1d2c3a50d5918ee3268f9c837b06f435886fa8c3b13042ff8615081a4de20a7c14f11ba10b4212841f1b19053e0a7861d087210c46cb461d9efe10fc6c4414f829e3e02308d3231ec1091632586530489183e09d81391cd518361638232869315bc2e585110691182e300954a8c130d8428545e58bb619e4200856f043a16ba0b8c15102e1178611792a30af216522e4c62b0c52410ca8985c28b8f0b8c2dbc5ff2aad16d630991b08b5319f49d692eb266a0b24976434986924c42127c5d3043a093a2d2c46522c6118a2a7c3592a89152e8c986b3217d142e1738e388a0b150c2e441f58cba07d2263c6592709129e91984a5aa1e480a223c56f2875111633090e2873b129c00541a78a3251920adc39d088a056c48e8b6e82b711140d3839d12262da40ad8b370ba215ac5ad95330a2a10047cd4445834e0e744898b69168a056c59b844716a214a45ad8b6f088a12941e983d716c6164c335856d0c9650a4a0544a5888e2d442948b6f12d60e745ad81a712262da40ad8b370ba21004335850d0a962212223c96b0a1a069c1ce891316d22d140ad8b3707aa2d6ca0c84010f721e4451c807d0baa111a1cec96b034e0e7407284a5098e2d42252cb71168a056c59b851d0a0a2dbc77884a5034a2d8a282c15b166e14745a2854307aa19749b1839d0a0a197c9eb89d10262487c9ff93448a0b069c0728b4502b62cdc2f885ff0c022d8c1eb84c716a2150c28e947505e242b2263c1a724050e7658a839d164e131c5b78b71262a2c041b5839d164e131c5b78b4502b62cdc2828b690cfa4c547928b5b16022d4417394191c721d643d94505873a2c9c2638b6f16e22d140ad8b37034e19bc98a8b5b1602100428b815105ce142c71c87650eb60cdc3da817728323acc5a8439d96e24d8c5a2815b166e153c5b4866f0b522dbc28289d10a8e2d6c20085170b4a2d8c2ff94910eee1dd430287b50c560b3ca0c839d16a22c0433f8f248b4b196c2e6856f0bf23fa43e0450582b62cdc282851716b514165b485a916de056c59b850516d24d8c5a2815b166e16d42ff8b5b080216dc5a884cf07aa150c2d292aa8b6f14a41f484151f3516d65a2815b166e069c5b1865b0ade17e43e087dd100e150c5a892030a524f922d4cb71168a056c59b86870ba2148445684a5101e06943ec8b630ade239a2a7cb7102b62cdc2a785a916de148425245a9968a056c59b867d1e4a2d6c5a89419226252422a7d363168a056c59b854f16de19f489e8f250a1a2d6c5a884cf07aa150c95585f10b4b4d142a9c35b22d5153e5b88363166e1a1c29081a516c6) (ReplayFast.packedGroup 6 0x211c5c5489783f609a219dc65b257506660cc863b06750d161bb83510d0623a48d883451d750cee44b81671666225c584833b1303155c474433b8332260457a82e70676056a4c0c66329b62a9a236c46d11d10cee12b84d30aae53fc901817708ce0cec95e91e2912f225c4af497f8ba630124a1c5571015225e4a188970a8e2cb244bcb3916662c6c44b865b0e4a1fe487d880f06be3eac810875f17f925ee12b943c928727140cc8943167225ac4bd81990cc60ff47d48b09101e20343b18759163618247d28ac704ae2ffa4bdcaf5033240442ab88d692ef1f5c3f8943c92eb134c90e8973a39a53fa038cf651c163dcc7b78ea300e23d7a48ac91512e611cc2388e0292e73d6423e8e06805300a4669847108fa334248ace091ed211dc7ad458586f6161448a49718aba1b0a4b5cb3912be146459849559812261c28c8bfa9287134ca2f48758cf621d4a03493583ba24220e4c2e3126906660e48167033124d616e890928a507d626781f4926327c428889ea82cf155c0b3492d8cd60d9a0ccc199165d222e08080ba803300644454875803221d20f8c01903e11d0e00c87428f6700643d9460f8032183a208c01908210e7600c839c88db006423643c780320f1a182c0190609079e00c81e692570064735400580320012005c0190015075e00c81d6925300645ba492780324812492c01921b9248e00c94f092370064aaa491980323f7a48ac0191d41244600c9382921f006484a4909803247ea483c0191e0d240e00c941692030064a2848fd8032522a47dc01928190f9e00c83e691ab006446a48f780324452479c019250923be00c928891cf006488748cf80324772449c01923ed20ee00c91fc904b0064891463780323f7216ec01905b903b600c80ec806f006401b440780323e9a1c3c6010ddd06661c381c903322ccc596889707b618842bf85450cf61c94937850d28e90e1e0e48199138a197c599829b87fa0bc20ccc95f033207245998355258e0a6c1c3898b13024fb44c4438796662ce428f8b350b9619a44558b2c853700643408913070e1574891852f05b1066659981990bf22fac4f385a717c5066645984070e4a209436887210f76204414d883b13e204c42728199099a05dca7f429b91661c9428f829b14b20f6c31b889313cd18862ab93e88aff04c44af42d9803251aa0e4c2d90c4219ec8db865f0aae1b0c48988b90392064426d857e9173155ca7f93e10a79188616c80190cf6155c6f2945085b32c2420382d917e2233c00c88fb0aae244c47488b917e62e0c26584c30ade0b9c75092f70d8a19343218bf50c0a1884a7f8ff702ee4afc56248cf97c217e45fb88cf0fda4ac440787250aae244c5f9936911e62e0c28686830bbd233e5fb8bc917ea23ec2ab88cf1226235c1fe8bf317062b1417383612042095c47342d980320b642ab8de51172132c2618ea125ee1b14326861b29fe41f429c48ed9f1a4d2405d48e7a99e203a46fc72514b10b6659982d9112f17e42f98be885b3225c459855712260b62459c5450a86279a44bcb09080e155c6f28913112e233c1fe88d715a622cc2a18b2c91af00643419450919f00646f285570c865142459c8cf0e4a1b4440f87b70ec222cc5e38bcf00ee2f2a459c8d704ae3e944598b8891af2fa4609807717fd233e3928acd15924da455c489798122f9460385430bea225a45ed1c90a7922e62ab852f0ad522de1b0839e91672e0403b8b84912f1c9444b48af8bb22932455c50526f50d2628f8348858709aca9a82c30d81225e32e8bfa8f9717ec3e548938a3e07d2447c5d90b9629a2440c0190d064b3c8c486be869314149d742d996722cbc59a82d916660d245984877a42a14e2425c5111805210e2e98fa090772fdca2b8c088e4b1a740ad463b8cf614a42efc0190aae379443a83018aae1afa026c21f276e01320b8c3770ebd059e9f186430c9a0ddc362835125fe311429c4143837e06840ef4073875a177a038c503107501b6114946080530c0466640278a3205c200cc01910ed00961ab844480334dfc01284c504421314012807300e201b40148019004e083c0b3814310ca117c1d792290e4908e671a8ce10472389a183c1311c290b961fe80b882cf01b403984c508be050c014801924561c92071ce991c99038667c823719ed034e11c8e84804b009c00c80e1004a01c403680d301c60b94107814a81c3038c0b380e1015e342a0b3c601004a01c40368019004e052c7a280e101a63f040ef406f86aa4d02031c6032a9500960318881004a01bc296888e80df01bc031830725de059a183c06f0c76224c03780630286240c4258901060e01c403985c30c0a018c45988132866530446b463b80c644f40b3c143120101be0b3891d1126038c0708167123a405c33f839700c622cc039807100de050c42588d711fa0d940a88e891d4e168c7564167804a223a0a1c07300da519a012d0cd004904ce05f8080804b210c9bf863b11660384069806f00da009400c88b709ba050c0b381df0ad2233c455806f00da006401284dd0286071c0b3850d083601cc038866d1f5220343de88bd099e05442848c8319023a7467f8e871c36409424d8133115e0d5435685f10912225c86848b7917222dc9bf88b300de149c45581a7117922ae038806f115622f418a8fab06be47e245bc63b119d)) (q (ReplayFast.packedGroup 6 0x31c05583f70aaa0bf2104cae71d760dd41748685044208221fbc1e908de0de6269830b8396047429f42fd8d0a008c269812124063acc0b093df2472183c2a785bf1802188c18582fc859b132c261833d0413369445740ab841202ac06385b5098a132c26183f7130907fe26584c3067a008c0ea80ed05ba246c1bc822b059a1e9c0ff826887ef220c19e8ad303b650c419a85dd07ed0cf601194c50c2e07540764209818e088419e82e906ea2b9c1048eba878b008c31783a183aa0b7219ec0c70ac614341108211015616d434380230a5e0e849ef8453081a0cf42a4855905ba18bc30286f11aee052c51e433d83b60cf21d0c0c70ac61a1c055852f0a1a129411085b50046117c82e81db078a15242ac855505ba18bc3028d770ea20e84001944d14222bac0568c2a878b0f140ee919c894b031c2528563804615ac43d855503ba03b416e90f6894b031c05583f31146112c2b283c584421a140ed81d5078a4f6475d43c5a9d614ec1e889e907890cf61e2853886170c2c19e42fda2d252fc1db82fd067902ae055921883ff15f40ff40ab815612942b1921c93db145454244a5894a02aa4f4c6150b7d278e2ee85d7146902ae06389e30b6a26143338685243a1434906880d1f5a27a42a49313204635dc1af86050c5e02aca8490db216d27a60638eb31016076ca8494ea93c7149c90e499f83ba0eb431b862e83ff08a40368fbd03fd05763428317063208ac0ae8708929b25342ec899e82530e341c58918823f198c2698656818f04a406380230d0a047a4a2c02108dd07e601188e703f113de1f6846500a213da48cc4c1099203b219ec33d0c5d1fae167862a8ea32a0c2ec8c3a89b31aac315433d867a11763538630878b136426d846f29d614f2094c0c7128a185c30a89e30de204a42b284c500462464231845d27261fac45183c31fb20f1406a93e7143104a64a286170c2a1d4432a8023112604a429d47518046251430a8617018e131444989e30de21a1c19686130c0a1a143a883191fc24364451845e8ea30d7c26287510ad5278e4a286130c2e1a1c19689e305d20bb49c690d90629278e343832d128a185c30a86130c0a1a14011831706364b7c0e691af02c200cc093947306be008ca9788930ea31434a1987511325262652f85d917b91d464c487510bb2203c5418a7b0f6a01da4a2c0c7183e1804262862f20be229c4a2822b1a15278651585d91645264e62085d9151525160638687065a131431788a70d0a1704007830f00e5191628a852112890fde19a85d714ea150c53e43cb8ca2183c27940c78e8a1a1c1fb850d065a0f2c3028613130a50cc1b180c705d2264a063c613130a1434302943306c60d7c342831706324b7c063899287970fdc2b286850c8a08ac4f489e10046278c05589ed0796224c0f449e981b2130c99e49e392261a14322822b0d0e2784196866313c627a40e1868513c2198c343832d0c8a08ac48989e313d2070418c49e980460e5407683190996022431749e38d0a191411593ff1b4a278c4f493d287ef27841fb89f513f6185c30a868713e6008c509865505d20bb44e884f111fa0f0c0e28a1981da07640e54a138cc6134c19e49f58d0a1e944fa8c0093f71a14322822b0b7e27b44fac4d5078213c21fbc6510af627441fb84f093e71a14011952f0ad6130c4f98617073a224c896832d0632057c17689d1027a13ca4f9c56b098654bc34280230c8a08ac076912d03860cb418c815f0156544c278412b85d24b9409580c693e3170c2e084af28c5216614c88590539220e4da89f10bb2220a4f8ca650a22298a4f6d17913da3fca322c5c30f4e1704322857b05ea45e407589ed81b24cf24f0c6870dae14bc4f049eb8bae293a4f4c6ab212d278e01180ed0996342c31749e187e61a1c1968f5d056617642ee8b3293a3550c27949b995a61fe24dac5dd0bae146c53e499783e213d24c9cb090bae2c424c5c98b12c614645a5498b8a22147c4b24989933e30ec2d38a10930f185420685c2930b2cec2eb8b669063128c17a411f9062047a2c1c66b14b2160ca61498387da481a37ac6f5039525e628c8511132522ce32885c0861f1a14187411f8cc6149c90e86b1023a0f4408f430f857a0afc18748318a4e20c41f292329063149c33184d310621b2c09d8902915f4b7c18f41d78966075a418c66309a61b2c27a83ed07ca1bdc01b48038d3640da3f6c69b0d3a314a3c1c69d17791d6e4f08547178d17164dc854715850cd645987ed17c10c764068fad101e1fcc8a28549264e4ccc129846723c6056a03fcaf512f201fc4b5920d1306203203fc97915ea0c7419a87830b8a220c03f87ed0a8a2f8203fc2e706d619b432c8803115e1d6c418807f17dd22be95885f917c1200e2888b308b8b2ebc5d68545175617e445784c6866b25e457a8b09241a203c3b1880302ee0b9c40687590cda0dac17b821b2486152432c8b330a7a14ec7f384cd0c9a194419a85c50ade15c4606497995ea0c740cc8c0b13e619b43928bed0bf2151c4bc83669107220c5f8484b90962fe24c1c337161125e62ec8a6e8fef17cc3fb431d83b60c72498c2530e2d0c7657a8b0910020c744bc807b17950c764b5831c9003066459d433786d63eb43b088010a920cdc423c1771d651e0e49889e8850b1e0c5bd8783050a2e923c1c78306c2) (q (ReplayFast.packedGroup 6 0x17fc2e9861900461744117838d024e04a44778630824f1984341859100460c1432b838b124a1b0c202812721b5101694d831e871b174411780610156048c2ff85d30c32008c341941f041e1014361838d1212132c0fc440582461a0c11780ab0cc2174403091bf283e083c2ff9005080a0ba41c587330ba61864011890903f2239c0818823082110162b08122845f048c05585ff0ba618641c58023124a1a0c33086872636194c2bc9437045e164c2cd8405071a04a44158630880b101498d45d3804618a4440862a8ba3048c1c58023015624942ff86872952194c2bc822f0b26509c2cd8405071a04a4076810b0c61166e1c586830b8e0dec47480ed039e0c7a2c9c023024602ac492876a880b0cb43a4438b8716186c967439d94e2151c4d5420d8a8626a20e6c0eb0831048e05585ff024608342628e590156048c0e68661098a08841fe8486841b02ac2ff81232292073417084c50442008c3a18c1f060a1a1c30e832d001605720e6c0ab0bfe048c26290d32292406405581230bfe10148a44123815617fc3438023034a08341f4831b11fa0e74105840702460884318862905c20cb43c9954524aa52140e64123815608341ce85ff06361a1c26585930cc20fa42618ff70046082c203822f006e0cb4aa281cd0c5642ec07682cb27e60c54091853e839b17fc01188e7051607342ca45938bfe0c6c011820b080e0fa447e9254873b02ac2ff839d21a618c480c85ff09ff18c4202c66123790c6e00e83f1080a0c6a1cec6870156069425a85ff041a0e74960869b09fe0f4ca1091db080913fe32c85d10ede13fc1f78e5d143513fe53085d317cd10161f486610046164c328864b132d0e762ff83e90d0a247ca11857529ed0c6634e87f928ba17dc554420d815617fc27f820d0c62111405585ff041a18a430284ff0d0e06941ce92c10dca082c117859b200a39640748edf188e50ca106c4ff0d0e02ac0d2839d0dca17fc105822f242a132c26183190c561014106915b101240149fd912b053a0d4c0e548098bfe008c2c9864b124e524c19693b0880b082c202859a863313fc055866106320a2c31343198986008c27f88e70d0e02ac0d2839d0dca17fc105822f0b2a0cb40e6c00f039a0c62372c02501550e7605585ff242a198448f8575200a0e7445293e70395111614584448ba319642ee85d1144626c41f78a7689ff02ac34381a529621b949608edf09fd1b9619a85dd0ba21ae44d844ff8d361b9427f47778e861bde01986f6896312c4a3e422f845e52149e747498af208bc00746c981ae41a22a7c6850c2e08ac2e0447f8bea056a1cec5ff2636460c2ca43198ca60c6218dc0230b3616541f889268633192c18c415380465314110839d02a50c6618d847f0631129615d952288ff231ca4a446d8d060e344b843a38b962c9217ec9792ab230c213cd3a1139903f643980fd08c909962fc85f3185903ce1f28902815703cc31080ab05fa223c23f82fd08da174c055833d0d36199c1328345111e0e8c50782cd098a483440c8779217e09e41fe8ae487470b342e9854f098a196401183a321a21dd428f8c39094a4bf42a39329078d153e16782d3110e2b92236c0ab04ca0bf4447833d059a13140798a8d08da09e49eb85f1094a2a3c303847f0cce1a6c52c8d770a86152497e8a7c88db223c1a2833d059a26bc23f846d0a8e29d2236c66721a250c416785f122910bf605586f084f3229c22e80af295503ce0558265004603cc302846d067a186430d82fd111e1b242e98bbb18961a7c25285f504f2224c507427984f2153a364c023149e2a34547869f0cd212942fa854f112626ba2a7c54714b211fe28c86c885fb03cc05582650c0a11b419e861b0c321a1c01185cb0bb22a544a48a7705fa224c40442fd8cb251744078fab05f911b6333846d08fe174c5ed8777177511fe3338a4f0eee296a236c6670b961764528877714b909e633586c881e702ac1668265098a307c31785f10c0203cc8da92ce81e752cc1678659067a3b94932846d094a03cc2e98bdb1776312c13c8ae481e7293c52d8a8d151e28841b180f288db19642e585d914ee294452e8a95144609e61b190bd1f86095c3ba8f330e9211fc13c434597b6174c52d426588da3aec0558ae706ea0b34954854f058a1314110834501d212cc25682650062480475e4345815611b475d8ae706ea0b342a784c503aa0d122a7c4c5255218bc96f83b506290d161108ebb058a2b9c01182dd08ba0d1430f44f78a8e3062236c0ab059a131423692fd0a4e077427b947d1fb212bc8b1846488db02ac011889508da0b34262822103b60cf4378888f094a27342a7851f1872174c53e454f8a8e199c34d8a590bfa2aba19ec33d0a9d22560ed91b101560b34262862f183e3b9417185f10442050405d86f10d9212947588489000627340568ada8f071a7c3c1488f928e174c4ce47a78de22d842e98a348de3172c97446c9950a174c61f45639d6612ac1bc454f9526174c62744a5984e174c53a433d8b96176454c42fd8d0e172c44a42cd8d92223c364897f14cd08265638bff14ca3b3c5fd41ff93d62932063d2192a1a3aca055c0c70d0a02ac174837515ce3aec1668208815707fc06380ab03b605020ffc0c705fa132c261833d042207fa17ec0c703aa0bf21fbc023133e4bf217ec0c703b6) (ReplayFast.packedGroup 6 0x1314a5741238002048c10685ff284e0822117c4db0ac2062c2a0420f873a0c72104c0ab0d0e0ca4262802304121ecc31183c48413131401183a10c61048e0918001041208342ff8c1f2292076ca55420d82461e9a104c00102460824262922b0bfe307c33091bd29550826091833d04f2048c00084c504124bf4293854901fa02ac343832506321f0c107420984f2048c34d800101561a1c32c83250632082428680fd041e0d941cf87750ee626e47d68cb3045e083213cc00102460e2c28680fd068a05043788eb104f2000a1c5c00104120d1626292fd00460f1c35581dd0a4e21ec1fb80ab0d0e51f419484af05ba0eda18ec4f713fd083635c8a0084131a1c106869b04110c661d18344841f0c64107422fa772073e303815a8247000409181cf098a149c90e81d90342149ca3e90b927be1194276853e839f1e6c09180010046073c2ff861d098a0c720e7c1230002073c28684c50ad6076c2a480ab0d0e1f044be87c309c5073e0e7822f0ea2150c5a4422f8156000409181db098a101c1b082f1045e0e2c4f04407a41a20347d686670002131409180230d6a20b430285490c5e529c82f81d92212170c9ef840687e30ca41db41cf800213140e7861307e21d7a0e7c1230002131401181cf0bfe187418ed0d31125073e091848903b62b4c05586870cb2073c3e0897d063a138e3e68992893f08fc3964489839e08265698208882318bc82185c2880f14e432688b2880b1014503854313f910162a2854718410fc68da862e841b08342ec839d1ffe151c4ff439d8a8a150c4fb438b9f5220643bc8813275250b20dec49f03790d860558735073a17644c4838b06c229221cec0ab147e176439a438b94ae17645df437d8c7a16320b8c37d123218ba091c001004605c4a5e8925123e508c1e9820102460a1665992c5139109ee13d8b8d0a8e276213dc5450a86275a106c39d0a8a0832091c123156e2aaca618aac824717fc0558b050002056c9a293630246272c4ea94c31391048e32c8123050a09ec59e42858cb2144459f827ba2920b3c13d417182e20a142ec93768637276c2a38b8e850b26942a38a2e82e32b4c0b882850bb22aba142c1711429083e0558abb0bb2285a0b8c687015605c41928001041e143407e8319050a17640ad89e10d3a0b4c271835f06ca1d7c5b34285850a083a18cc2110156289c2ec9529171e276c0568de8841f083c33688de841302aca188a590cda08220b8c171050a1764182c9670a322d5a142c9410a3228ca0b8c20f050a49cc34f869d039e05c452942858cda176452c869f0d3a1fb40b88bbc81fb3e3407e420f8156289c2ec8afc841329242ec8ba0839f1a6c34e8a9d0fd90006000876a824719643468319101d01fe32581ce8003083c18d80ab0aea01fc1058023271e101c30183e90cc6048c1c5800082471a0418186571fe62332000c20f063615d497a807f0c06082ca5b868701560c141928123050a0e446b5826d0b3a5514104828b1e1220fc0008f38860b0c1410742558d0e09521c5c3532a890d762a38be8841f048c03f831b0716508c48f85ff0d0e008c49281a50156083c1f885c90c0a185c1ae84050eb6202c2a48559104a18c416792fb167510163928659103e3eb458d93b916750fc60558af487df0de490e420f81560c6c011892500fe247ca1185ff0d0e069433189170b9218544f283f1041e476c0f686f487170e2c56185f515950e2e2fb85fd17d10d0630a862e863b0d9487d431b824623820a9c55706821b0a091c5dd00fe198c055868700460fbc094860127fe048c48f942304160c6c203832902a61724302831d09de19141c88f5103ff28fc51e412380fe0fbc1c585d70cc64ffc2ee812303fe1d144f69390863b13cc286831d1479024e0498e751b1210cc6cb43ef80fe02ac4f185ff123e508c20285c90c2a30bc2ff83e90156247ca1185c9070618141e98687004624940d285dd0cb20c942088515087a10ac64c83ee8823177451e8d770a92480a1aec35d2a8910164f185dd08090fbe50f89ad07de29ca202c07f0cc617fc48b8023124a02ac5138a3d146628a403d8940871b1a048db86130ebe244c1bf837d05ba209431742878cce1ad20c1c1830aae0a1a093c141000501fe03f8a310bba2cba03fcaf1024e01fc011892501560e342ee8b3b16364ef457a438d815628f451593bd144d0c7651f9432824f0c1409342558652054a104d0432aa608b2093d4b100ff01fc01186ef0d4e06644da85d70bba02ac0918a7d0cda1d7c48986810c2627c41638549150a0acc53a92cd0a864e0412a407f910602ac58282090c0201fc18e8c0b170e0e2c5e6868d10321de4093438b80465314110861703aa243a18ec07f0bba28d203fc5d90bae298c4c2838b0156175c2ec8a430d0e01fc582868d071a0c743a2438d8bae1c9459883350b050e2e104830582a602ac86742098412278c599422f8fda2e6455d8b93173e17dc2448b8e841302ac34385d70bb21f2c03f82f101562c14392865914c608244d3854523e504a60118386824f204c30287eb2859048e0558a450bba2e1a055c22f024602ac2c983eb004617fc49285d3060a50841f48899287204a409341cf8ca2155c39b8300824f008c49286830cc217fc2e98619286e0e2c3618405024e073c3848919105616da117c1230156)))) (q (q (ReplayFast.packedGroup 6 0xbe216ac2010cc217fc9eb866d0d0e0cac0008319061e0b540d28197064a36c44218b1286335294343832b145625745838aa505aa095ca5b8b1b00fa355201cc687004e000419586610bfe4f5ca408039284619b4344880d0eb220543f4873b101e1d8c17c8319064a0b4c6d8822d16122c4c03e824e864b0c944ab8ac10c122b82192c573043a53242d78abd08022afa18cc0270cc217fc9eb80012902508c17c866d0d12203c3b1830f942a36c451442f9800219b4344880d0eb2203c3b18a2b12ba2c1c1068b2505ce0ee201cd4230bfe307c8a4954f23323ef401c810115d90b56a528001297a3cbc805886905a9043ea11826d0072082c11840398b02106c7b894211dea3c5c7eb84551af200e47b74045843a2c92013c66d00021964344880f004e0d14013810f008a2d34000866d0d1220343de875916ae259c18c84cf02a214242a480e526650116013810f000219b434488190ef220343ac8a3516ae0c640228aaf283a0d9418740278002043c17c8027000217cc34e82852821009e3368689101e1f6447883d3266e198c19293ff06f2009c1cec941040a253a1bccaad1d9e28ca013c027025e4862192c66d0d12203c3ec88f107a620643bc88170e2222dc587895b24320544a1f42f9821e00043368689101a1d64407876305f20c941ce82f106f10e7634488150d0e0d6c300839f07f20ff405793ab0fed0c961928b4a86f308b43048aa31d9e28a217cc001021e19b4344880f10321de440687590ec6182c17882f9045a182455190bf1451043e59180010cda1a24407837916421ed408789c312ba232458f410f800219b4344880f0fb20e7433193ff0cda1a24590880d0eb220543f4810f163628ac4ae8b070bca01ec2858b251bc22caa1d0c69d28210de6000866d0d12203c3ec837907390e7e45883fc873b2c8c99b838b9456081455243798cda2c8c300835b00021a2440787b52a8a2c8458e8077163d0d8612b860728790d164e6945d16810cf617788ce864b00042828b3e80d3151403441a7a26a069a087c687064e043c4ae431992ce1824588430f92862d9a17cc2f104190b864e589c3126e18244e042bb85760c3a16dc3770b090b3616688d8856b03ec44242ad8c921cc2153c0f10cf1084e319821282a7193c0a9406d8afa01b20cbc19712490a3e34e91f0829b0c840a642598cb6096213ec06520dd091e01f82468187151c061425f88ce097a004c055001109e60db87c884d70aec2f042258d3a0892109c6a10425098616782f8847705bc1304007836e001a00bc09b002d08be2a18700845b253c6d8895a843349ec0ad41f986f211bc07492390ac5054e32a815329fd031e07480c683ef05a476041ed9096145428d8c3683c71d5c361410f8a4e043c0d341e19412151c6114129931a146460b41239686150c5a7410f82c6429426b84f2819f149c91984d326d60fbc1f2846e818b00cc23740698a8624e2008c0111406150c4fc40118a8a151c60e4001845e048c300954b000208bc19e81230c020044a1381f90aba4bf2008c123067a088400886010002221c170879304f101061f594208023048c19e8221045e180400094bb0252167433180ab0d0e0c94020835b068a185c0088361072201a2008c22f02461804008804080d3471403440458cc618049eb404182460cf4110868701560c941178601000252ec094859d073a0d841c88041008a185c034828b2a8901a67a7860104da45a479c81ed063203ec78481e1054e0e2a022cf4f0442106c011862f08223d5416d82e1216609f4821840d092603b47008f2d1e1206c404a80f5056201a445086f31ad611f4239844d27be3de2020c0ab02460cf41108129073a0e441178601000252ec1b08687064a3bcc0209169051e38040228f4f01ea09fc79680c50c2a07e40d8859d04da033c784806904760ab408786d5091e3d349ef8f4a819f02ac11780c50c2e08b42d985b903ee047a020c041024503160558123067a0884094839d072208bc300800129760d8434383251de618bc13580ab02460cf41108129073a0e443438325045e180400094bb06c23d3c7aa84930c5e0b842ce8023018a033c83488e71e1238040d882b50476078c04a80f5043109ae16d8f551de61804a5d801f04d642ac7a693df0b850e76091835300830104117426b803e0fb413590ab1e923cb478485870bce08ec547438b847e178a117c22f0246000401187770f4e08bc01183450533185430b889283db541411681ed05310d1619e92170245033e31780230246239c16d81290b3a088413680ab2a0a08b40fb803503c2216c237836107223d3c7a68f551e5a124c067433d898a000218cd53510b109563368669173908be0918001045e035406c84c903f108be0008123045e03a4260822103bd031626080eb0c0218544c3862f238608b444880c4845f048c000802304aa0c6419e8743006611bc117433d84aa048c30080230dde1e9a12ac12304aa000419e84c50f2a48a212ac1230c02000412a8345110e02bc8ff4345871602ac582860106c2307c302834487171dc43a889930b4e25321a2c68728661ad441a897c84ab02ac12a8122867b0004091860104f10c76072853c8633180401188e7121218aa13cc4c51cb108360ad8b21161e2ab46d88afa8413172c4cc4123800208342ff91490246) (ReplayFast.packedGroup 6 0x4a426b8511131d043e1ab86bd0541010602094a3004d01061228041004e043c36d822107c1043e02081c9167a0a14a118b9500022aac2fe810e848b01040e48285167a056c2fa82da8443171c75594208393088401382450a1a146c0e48af4848b088457b815b0bea010413d82da84430884a1189910462009c343934502b60b7c36d85f51d6e091451742db80020e82110c041050a0b6c4e3866d004e00041108689101e20543da87e9096227141ea900713950b6e02082850cda009c00082210d12203c40a87b50fd212c42088001004e010414282210cda1a2440787b5102a1fa4258880d0eb21e840ad94230bfe198429082e31fee0b6c5548aa728322ab2171cb43166a50645ac42db8bfe08742b9876d0b5e181403584b707a6166432586c1236e0b6c1718854896f4c4427084e7167e2cc445f863f09a204c405482fb05ee53cc25b81b920f62dda290c001004e010414282210cda1a2440787b5102a1fa4258866d0d12203c3da949f16922ceca0c8b5e8963056ca1185ff098a508431483d30c0a4c445ac876d14650886286851b0a222cc40e4d4230bfe13148a494a90b8e434c31482210c9612c430f82db1aa60722258c4c5096107264b881c8882328b4517941914650e861d0815a820f041c150424586523582087c72506cd01060208027004a043c3699423021e0914343914b06522192122c10f004e000433085ff111628544d28a2f015a46ac705410fa8460004343832926c2043c4398521245615a47b8410f8d0e0ca49b092290822043c2cb823121fa09146b085d08ba7075449a45d1945a285451b89a5146628bc05684011c0914867058ef51e7635e413a8243127e148450d433783d207e218dc0bb290623b2127d0a3101a199c34d824f15a60d9a127c24f041e0cdc18d45b98f3a16e22e4c6670d36428c1b3880f0b724b242fc8a1c8b7328842fe8a748b6f17fc8a4446f87a2072c0c880e908dd0e8e1d181988b674174800829c8b5b26cc53c80ad144916963ff8d45046e3592038c84900e109de13b944b2839168e4bb9336835f06bc89342c3a47e48f422341fb83f60b0a03dc4d300fe01ea26dc20509b516862d092fc8b0b16142ef4307843a0544183418ba55e3052096c18b025916865ea85a486170c2c237923501d248e429d40c7818e54240e5459f8cb6450a2cdc4ad0d7d0d162008344818b0314a7540c1807e03022c9c34d1c49158e469856284b31a1c12c89548b2318d426d458d8ade16b22c2c64d12e5160e2fc86a48afb520c42a4563985617f457544898cb6558a160c54317a507d628981f4805312240148169058115860758234814b02940b488268ab34a04a998628818f540406393528a1703ac9e3450997822f1227bc56f0b5648f42c544e395ba2b6c2fe8c1889b7196c9e644d78a3e04a2264c0a3013a245447c40a7814e3a6a0fbce7303ee36ba09bc113026e5272244c82110f23982222ccdb046e337218cc94b0632291a208c5ff0af21662203c54725910f161e28d3e87ef3c4c0b68e8687db0fb42d085a31ecd0fb6786859f1e310f1678684291e210ee634486d90a150ede1db930f1a6a08f477743b79e0a237476c40e3876e08f407143b79c7605a474843a39fe6053a1cfc8ad266d0de601e803b0005024e049872e868b3e7c7c785e71e6d0c3e308830f265e35ca195c5031ecd0c968bf9281280d0c660a88a88861f4c5c20e8d6c85f33d9c78c85a31eed0b8647f88570a2a213216ac9bd0a8e2b3a12cc5210a2a2662127cbb30a8e277a116c46d0d0618842ab8301117a12b423788b900660642111cc310a8a282201cc4d300720f0c29f420da4ae24ac49441a78cce2d7a0cbc68b101e20443ec825882e7144445541538ae6181ca1d410f8d563cfa03dc681008b054c32b403989a62ee2013c15b004e00e44ac4027804e00e428c8afa807300e44c580268073011401c80270a1a043c03d40458072009c00089670cda011201cc0270a421a1c4b5802700721434087c3eb246500e601385210d0e25ac00080270a1a1464087866d0d1620347d693db0a92451401c8557188100e63368038821f009c28c8b2080f7257c28a8964808b143401cd27907a648ca013c15b0072009c0008af30d1e20643bc8a27217e2a8201cc02700720004347880f0cb226fca2e8af68073520401380010c162bf4347880f15f2141457b40278072009c000866d0d12203c32c810f008a05cc03d80010cda1a24407819710321de440a873b0cb2069ca2e90bf1551069e4db886b138a0b4c03e942d049e275449289ce832f1d8c34e8a15061e26942fb8f91277a28c44a18a3c82e728ac58d895d00fa19b434488170e2205cc590407b926e51744b04045808a01ec2ff86610cda1a244068759101e19648ff82e128ba25843368689102e1c441118b09161e01f40b9407b8cda1a244078659134a517451740458cda1a244068759116a257451585ff0cc219b48ff8b0716420b9c03d815116560bec4928044821f009c2ff868706560004262914921a640642ff9149088a043a01cc0270bfe198433680010d12203c40a880d0ec61cec3f4875927ae520401c82d5032e08b417c80010cda1a2440787630d0e0cac29781a704190be62ff84c52292434ca5a94a71125065e000866d0d12203c3b18027160e2a9403c8b2b032e)) (q (ReplayFast.packedGroup 6 0x1262252cf0d09363c521c9c0ab07250d1606f802f0832008c05180a1126624bc490834512090dd690590c30539057e3a0815e86770fcc77c42ed840a2a9a175d2ab0c7a0cea09ec65505d60bb44e884f301e604f21a6c003069a09d471f414d85d20dd40a68ae6882314a481443d987b2104224cc6510caa523a23fc3d9167911be430807e81270fcc0494411880219d498890130f7215243f484110d7d062e0c58c54888f196c82844118c0a1262106c2e904190c5ea4c9373062d0e5607380e90c3d057e1ca815e86b3094c36740f381e6248a0ebc1e70b3506061ac83770302500c9f181d70d81101e0f883f1806a4e8a1f7c1db00f50ee62c083a58422031a1ccc5fb09b50c6e4e08545161908660ea88bc832f48fc39e87d682eb5314108407b80f6065c03d8af70cda011410081750d15065e2ec8a2e82eb203c3ec831a80f7000403d405d89ea01740b9d11f027901ee03d85470bf2011410082e280f700040ba89d5137e19b42fc81730cc60114100909900f6273a0b9c9c902e6272a0bac6670bf20114100800104310116022804126ee010402283ef015605d42638b570cd60d9c34f8b670c422c420bac04500820f8203fc3db09c901160ba819700fe0fbc0228b4882eb065c03f83ef0156428c40b87110cce056c26980cd24f204bc1e992331dc21434596896102ea01f4517419787de0e640cb822d0809065e03f8b3d02b61a742f9819687330fbc0558285098e093e2f9815a832f197459f411f815a227a03fc07f07de047c022c683008901fe142807f07de047c1c285f90156065c0ad869d06ce19a43af83a4823f0fbc03f82e9049e0a142a385f90156275485184d3101e1f641cc88370b120ee42b68685023d0e661e983d71dc22712127c3ef0156010412785f9098e065c1e983d7255a2002127c3ef01560e6203fc3ef015608b40ad85f907e20e64127854713aa0cdc06640458cc6134c03f8044849f1a7c263824e873317e414284c70732065a1f8c9c1298e2c621f7c0c7004d065e32c81970c6a18cc95d43e188fe2d02034c0690fc224ea1dccb430a8e273a16ac2d50a8615144dd43af815a37ba0e8c6c503a21f421d0c4f313a25464278438d8b9e111a18fc8cb0d250576176815c837b0adc0de4073857a01ca123c43b048d00261f2800884ab21fc2fd8eb08443129418f4217a6ce1afa063c00103b6085c06380cf9daa174ca6240c7842e260412a8221042e28a4067875f018d033e513866d06be28cc4a085190771031e06382550d0e085c51b856f144e19b41108a29142a01042dc8507071a033c0ad86050d12095c8f34255a82609521c6c6c50ab6157416e84d907e10956063825502b5033e28386871316174c36280cf0ab6157435582dd07e1095632c868b079e203c554945d136d08860b38216818f085c116821702ce141c1c68041042e059c0638041042e059c5888afd05ce056c5b0857304aa1e0c5a68b570cb2144447140cfaa8a0ecc26c40c789a6033c19b80c70441085e0ed821687330f6c5aa4217842e2d244ea854700822d9c2fc8a3d0bb24d8c127d39906cd085e000824f042e428c40a83570c020b7c0ad909f0fed085e0008216861f0b7c4434217849e09440ed804116822d342a190a3101e1ed4758821716ad0b8e109859106cd093e0ed8041049e0b8c18780ab147a1fbc1098b490ac619644ea85471fd20c6e99b815a861f076c12782e306360c3c05590a3102e1c4440787d9073228bc64283d309a648cc90c8ee10a1a04bc596896100fa05d21ccd0a3101e1f6434d8407134a3214a2a83d3255a2712187c1db155217e4055830e8637093c1718041063602ac1d08398874b2d0c1ed8b4e8743428c40787d92a92056a18dc0ab07490b8e0208b6703b601041278aaf0156199c34d831b26ee0d9a127c001049e010451e81db05c50e66851880f0fb20e645188a2f2ae2056a1ccca7514fa150c2e4424f849e1a1c1cc87ef06523bd21ccc24f00822d9a127c3a103b60ebc33380410732198c12743af83b60104557879d061d0e8602081db07410e963ce8f29098d0e861d08aaf0f3a0a1426343a1a146203c34d83a1050a4b221d0c20f0636131a1ccc3cf02b50c6e2fe8b4085c716e4851880f0d360b8c50a8a2f080e2692187c4c7136e151c554424f849e513c171d377098d0b8600f823085b73fcc18784c884f7404426989288083508c02042078d06063e6f28557120102ce07a80b2821f132c91540418082043ca54864b0cc21a1c1e892df040d00e60c78038840f0cb43288398821f043c1d6810f008217fca11827a821f16dc020810f040e46c417085d284d30fbc90e9233078607e2103c2db05c6010433085ff2846081c13442e38d0e0694012810f00820b6c28682e329720fba171cae709a613cc4e893c085b71a1c36b810e84f752a413583b5001d09a61d294a904d6003a103c3af040d043e0878245876648a2087d423021d088619b9218821f528c012810f297217fc330891707de159490142078bfe55120e4d3b121b60c52087d4a30bfe19847fb810f0cc201042cc8579122e09a42bb8651045a081c185831b0afa007404681c8840f1ab41a8846e821f528c2ff810f008208b443994710bfe507c2be80910bfe19840e4891704d107261cd86870a5e37b443f8e4d19de38c41038e448253) (q (ReplayFast.packedGroup 6 0x28686b8e371be64b7c763819503820584088800d1e16036c225844d01423c4a06dd17d1fce3c540038f0e814305bc69f4051857e12b4896404788823c5a01dcf170106003478583711a7e3c046f98bd9007611041d486e70f62011c2b28f1509223172023cfd3000229b201dc41b1e0200347858df31a7e2f6401d8c61008e1b9c2b2844b0f62129462e40479a7e006e78983f702de435c71b401581ea21f4058400d8106003420d8435011e34fa006cdf308fa322c00a801b001a036c06e8073008e342a006c2b508fa03d4006826d10fa472a006c2b508fa03d4006819310fa45ea006cc8b00e63c2415a8d3f00ca11f407a939f09761eac0ea83b301ea025464582dd238a3c6415b800d0aaa3c52023cf09013e028468f8ec71dfe0cc4472401b802a34fc7808df3003611f437687af100a392c395826d04e23b4c1958f1880373c041d18d3e802b37cc23e804704c6006c00e805300a23b4c71b8f170b0e03bc1688f012a62392c39386ed002a535a168c47d008e0ad416883091e1a1e0422983e309be3c4a184c47d01ea242a168c47d008e0ffc1dd830907be0fb43be89070f0a3c54241850321b23a1a15ac49309223c644838f1484c7020c7ec410d88fa0cca07fd05d1be503be041808e81ab3acc0a040d1824a4362041c38501de034406c808301ae23cc78081051a7e0de406a837b11d503be077808281ab041469f80ff1e260fdc0b78e3701aa423207fc565010503be0868f1108e63c3c23e95011e1502ce3bd8468810704347888f1509220de40418f0d01fe37cc082810b1a7e3c0401d80ef1e1e11cc13180b305a24b5a077c1051a7e00ec0858f01056a0434788849106f203bc20384b925ae1eb46b086eb100a09b4138832a880f043478880d908fa30bc78543a38dc20ea21a3d0d71d0d0ad678c840f012a01ac0868f1109220de407782ab056a1eac3ea883903760c5a060cd3f1ac2030476940839e2a020c1d18f0f081e0f24155834687470434788849107461ebc3d686e10f2e101c207c10b1e01101e1bc810d1e2203fc6f98e411e160ea42dd8d3e87531ca438643a386f2043478880ef097211cc6f9810118ba3c02041c083070b03fc6f94083821a3c4478a849106f203bc06c809501063a1c03381bb0faa1bf43d587d3097211f4785854d09f63b2c7894083821a3c4478a849101de036406b80d1020a022469f8f0100ca020c41c92df1d8d020e01d837901de1b74394808284c734fc01d80651e0202540868f1109220de407780d708e602cc25c92d704da09c43d58d611dfe20e400682631d8e0d0c784437b84da09d41388ed323d63bfa1bcc10d1e22036420d83791e2610c42128f0b22ea3c321bcc10d1e2203641bc8f1708663b2c7854379821a3c4478684271e2d0d3669f8f0d085e3c5a1a5c8eb1c9609b4138832b1da50d1e41e8f18865747b477f43179d8e4b7c74342db8cfa14ba13bc36304ed0ab67ba832b1d490a964e2857f165d034e06983b682e30ea40b840a5814a0d342c94299803e46b204cc099232909be77b8f3d04ea3832124ca3b2a562ad2120c5750cfa1e9497680eb05923fcc9d6423f8402031a115c2e9068d08a6000937c84430e1436042158cb62cca106c55709a648744ba93f924261ac20c7c68b214619a4608417d865229b42d6837a82eb3d8c58d415f864619fc196413b86f2020209cc64b0ca6088479540df81be04e46ce823f1a8904e6124823d1e45037e7a38d6504823c0a066c357280900fe6078c150c0e304a017d0170cf65222004c0010a0e1a143058009005e056c066818f0ff500be2c08211018e1a1c1968ef4801306ac09c813b0a0e198c2c08687005e13b410680df065a002436593fb0a0e00fc1568316807f3dec0ad40098d0e1604283802f09da037c1968663027604e410684ef0c2e1b2c8e28cf1042a002477a8f2f1e763dc46bc826f054a090c01f86452619002609d8fd90116034400440df8272198c203402f8a0e1604343802f01be031c305821081bf13c426a8655027204ec331832d093208a4115821512063fac06880db1bfa05f47ec87090d5a057ca3686130ace1e8c1d1402f8a0e1604343829902ea0cb41a5802f01be0b6a1a5c4eb0a0e0a6409d81390cc61b2c01b860f0a9e16fc207889282eb05d406342998cc6141c09c84eb0b021a1c2038298841b0d2c1064299865a185416d802f05310b6e275813b0a3603447ec85270ad20b6a28dc13b0cc6183c4944407818e4acc203450787de009a176c2ed14590b8e05582e289eb173c2b785ae89cf139ca2c8e4089e7035c06a838e83db07b481c44e7891a11c47fa44e58ef6390200bc0170e3231c224dc7050f0a140c24d8867086d06be14981ae81a7034c27284e7046e169427e8cf889cf34c427e8cf689cb1ffc121823d1cf513460b7930b02da3852069c4d109fa39fc0698cfc89c31594a75853a84ef0b4c13b417d82fa52d2083c601020d136e5bf875502de05ac68044d984b607dc26c816b02de33f411f8cf889b3038c6a5823f1acd07de0fb816b02de343a26bd50522960a5a083d05d020e023a268c5a51dd50c1e30694fd203900a60148b8114c2279c5f08be7060e2f8a265c21d02a23852264c417082a0364a9644b78cfe1a5a1bdce05199210a470441c98d060dec0e488e88963149c2d044998c9a) (ReplayFast.packedGroup 6 0x4e78880f5003638dc0218007008e3c4c00a8f0b0862137c8bd810d0dda004c0434015808e3c4c788801b1c6e010c02a8f0f08e6123400a843d1e2d015605883c1008e3c4c788801b1c6e010c00380db1e2a124444e8d3f00aa11347c440db816207ac04181790193028c00380db0e3502c6023801b1c6e010c7888f0d091e3c4c0038083113a0dc469f4047808e3c4407a801b1c6e010c0648f0d08a63f9c787847301621ba43bd8fd708a63f9c7878f111c823c2a064cf11003638dc021848f01923c2c23e841d00290326023808308b20242023cf11003638dc02180071a7e469c78580470e36045c37384730f623c3c06080c91e19036e29a80bd817a3b1a064c0f5091e12f2060c44b1fcd011e78880471a7d02f600d8e37032a045405e40bf803638dc76381951a7e03c408a80071e16469c11d8f111e262df4438871b017b1b7436f87130dd605ec00d8e37032a020c0db81b51e2a3c2425588d511de058204ec94520d102361e1805508ae3e2202bc453011d00ce15d80ab0139006e00d803300ae48cc0a0401b80363c440468f0d00663c4c7e38d3f085a00cc00d8f111f8e34fc02b87031be60234786805f1e26001c38d86dd0dc61c143e380bd09ba051408d811d1d0e3b1c27e86ae817b00cc78980072a2a0d1a00dc08d003602f401984b5017e118c9ea40bd80ae1d1a00dc4dd1e1a00cc7898425091e001c0648b310a461a641f587c51e2e1e1400d8408811b017c04180bd1a7e113404640bd817a544c78840bd835237cc06084730179030600380331e2610fc38d86e70f621b7c37580f10972124c2468f191e1e028c1a582b51e0100ce0ac81550066439c7854033806605540ac8083212634fc06d848d018106a604180572321056604190931a7e3c340aa85691e220f1424780db1e1613bc06d8f0b01f2015c00380831d564f546f983c30e363c3c373847302b1055602b85270281036e02b800701b655848768ff480af322c0aa8df30106015c1724179949634fa0b0ceff054e3c020aad0b9032606847638347000e06cc0aa85670ad23c54789882f0e0e1c54a8e41559a7e3c440aa8f1682bb06cc00387050e261f54833817905460da4179832f071e3c220aac1b3000e110438d86dd0e2654720a3c71302f5050e2628fe6822f1c6c07891a4822334fc00380850e3620fc43280b51be503763c287050806004c0aa40db810611f48c88df281a3124444e40c989f213f478a90df1d0d03067f38f0e817f020c84940bda7be3c3a05cd56108e20ef498186de814355b4292409d907e252a028c00116d5008e21684fd205e1c6a00dc2091335001e0118d3f0036001c019c5691e21008e0038f1108b6001c788800d8ace3c547898fc71e1603bc2288f171e1a1c2c3c3877f217242c471b94871da5001e0118007013a3adc69f80510106008c04e81df006602fc064839b1916001c75b800d1e1a09b4431829305223c046b0951b01810276003905d001a3c340e08e87038a3c542818023096a34fc1e283f702d238dc0a08527166100ce011800703aa3adc69f803300a3411405e8e37003a05a40b08e868067322c04180070046075475b8d3f01f20e6c0068f0d091e01ac14988631da60a24148803280770e6c69f80f9012e322c01d83a7237a3c2478082a9107e1b1a01dc05b010643a476991c724960a24019cf011ac2412c77f4023800e06a471b80231a7e05bc78980f903463b1c0d6800d1e1a123c03580831916159478a86ad036e00cc785805b21d2492c05c80c11e020a2437087bf1dfd00ce00381a91c6e008c69f803d001a12d41e28f0d006600ec2738f0e8077001c64581ad0d5a008c69f80f9035238dc0d18ec7022a064c0068f0d091e01ac9ac81af1dfe358483180731e1100ce07c848f04b9008e82e8006801b001c82e8007001a1da471b400d9a7e0034785843501f205a474390d90066008c96d88991e1e3c642388e4128b2432a011cd3f02d23a1c0e0816501a243640118c8b0932001c04e84b5010610340ae85b1005723bc3174023a5be322c0b284991fce0c442578540801b001c64587691c6e05a40b78e871e260704225931302ca4b7c24c8fe70a81001e0068f0b0056001c07480231a7e0fdc7658df3000e071478a802300563a1c0068f0b1a7e0fdc0b48e3709de070c784803b00ce03d404a8c8b1e2e036c0a081ab2389008e0068f0b01060dc2003c02b1d0e00ec0068f0b1be612d404180a1000e3c4c1fb816b1a7e38dc8488f17083611340118f09057a0eb41cb805103bd008e78684fd00460ad403380f5012a06e406e8f15120e3c641f68b772112127206ecf0d01ea025406d83131e1e11cc7e640db9e320fb40de4007801a3c2c01d802b1d0e019c6f980f50106322c7eb8d3f02d238dc02f80731e12036c0ef8143032606ac2b28ec70d5a3c5408b8491000e418c7878eff07860ae414188fb04cd036e0068f0b00563a1c7eb8d3f02d238dc277805f03b6051a050cc8b00e60c52028c2d900463c5a015c03b0222037405084b5078a435c71b8df325be3b1c0ca81c102c200ac15a804302ca020c78b80ab01b63c3c02883ed0b8648ec60741118382058400e826281bb106c05090d71c6e37cc96f8ec7032a00ec0e0816100560ad4021816501063c5c05580db1e1e01441f685c30d322daa06dc4730029))))) (q (q (q (ReplayFast.packedGroup 6 0x544c78880f91e32122c2ce801b1c6e00f40028f0f0136001c74381bb009200ec78082ab107e09f2024c00d1a7e03e478c80051e1e026c77f886f056214dc95b403b9e32008c2578f15001a34fc07c859d00ca0014787809b010600ec0de8f08807703a407583ad236a366c13f828112260dd49f8850a801b008c046803b1e26003478880051e1e006c71b8f0b009610c426f92d48077008c0418056801b116c00640238046070464581650932001496f853e8057440c1fd40239e1a3a1c0158023000a3c3c786803b0e0e1e5c38f40438686526201dc0051e1e3c347438023009e538420d83bf092a00ec00d8e37022601ac04d80070106055c21b86af2aca0bcc78a8ec71e121be47698049008611ac3cc86cd03ca3bfc46a855f2135010e041809f0c6e00146458042809f006c71b8113000a3c3c1df8495000e020c64587870f161e5c7f6846b02ae10dc357956505e63c547638f09013e18dc021c86f0a66426c1a186bb03f500ee7438f0d000a3c3c00d8e37000e34fc01e803b069a013ca70403b9d0e3c34015c50309fa3c542b28f128027558407c80128047006c71b8e87022600147878f0d092a001c01d8f1100463c2c23b8df3005621c402180558ace3c52027c78b0f1e3fb43738133293900ae00d8e37022600147878495000e013c75b86b31fc6064c7638f130366107c27e916501ba1bfa011ce8700763c4478680551be6159c78a81bb004634fc7eb8f1309fa006c71b80051e1e001ca4e870f0f1e00aca704023800a3c3c003856900463c4a02ace8700763c440028f0f1e1a125400d8e37000e322c38181a31d8e06cc02a8f011f8e34fc01e80f700c6019e2b48f1280c710b427e808101ba1b7202ac70300b6011e8dd90f08077006c71b8113000a3c3c78683bf00d6026c003808308e611c46f98f0b00b61af48e386b303263b1c0d9803b01f203ec69f8f011fae0a041468f131dfe3b4c27e8ff103ca0a5201dc1b3003638dc089803b0e0e1c540bd403b836612d400d8e37022600147878f0d092a01ac04d8007293a10dc27e8f151e2607147eb8d3f078a00f4040803b02ba1b72019d25d25321ab2015c42b1e2d005608a8ec680271b9c3d888ba800b00542b480051e16028c00380831e22011c69f806501f2558436e871300aa004c78684a925b63c5c0198e87005603b40f380190362070c78a8ec7254a3c24248883906d205fa015c083000e028c788804700263c3425492db1e2e00cc74380051e1634fcab086e101ce3c4469f80f900ca020c0158f09037243dc15a88f719223bfa015c2cb005500ce0e08165225a21b40194013800e001478580471a7e558437080f900ca004c6f9801500c63a1c86c92df03820074763809700ce06dc2b28f1480cf123c05180830f120a8c07684ad1e3202641558eff251a3c02031c48f00aa001c0028f0b008e34fcab086dd0e0a1b8407c8065010610dc78a853503ce3b1c151809703661e2202ac01b00aa38da023c0ff0027006c00a80051c6e011c76381950026116c05180be808f0014785801b1c6e001c96f8e87022614d478a804700c63c3425284370a061c3c3c7918508423c5a031cb7d0029011e00a92df1d0e14d478a81bb003638dc0898067012a0014785804b000e020c788801301ea064c02384911e1a12a47f380190836114c15190470221011e20e848f008710dc281870f0f1e4612002c015003638dc00380051be6030478680431e22004c07a81951d8e3f5c69f83c502761b7496f8e87093602c2021c569002900161e18015003638dc003808300b641a40c980431a7e00f4023841b08aa3c4407c80810dbe414c00283fb09ba04d402ac113022a0c5a002c083238e082c0028c2f00b6020c83484ab030d011e02d808320d2471c1e183f500c6191a021c05b01063f5400ac01b008637cc023804f010e0154785844d00290156050819300aa3b1c04e8f15036e006c71b81151e26001c8b281470dfd02860218df3008e013c0419068810f010c6f98047009e020c834809d1e2a3c4c78684f9094a006c71b80551d8e04540c98278808f027478a80431be63c4c2338c8b1a7e011c04380f71e223c049ef91871e1a10b405081ad0c4d028627c801b1c6e001c38180451e16137c050870a813b02740109234813b54047858531003638dc02a8ec7022a010c6f98f13000e020c64590690326459437f87130dee0f440bd81b3036a3a1c784830d02c5015605880431be6068c0218df308ce01547888eb7010f34fc07c804680ab010c6f98083094201540c9809c80ab06fc00d921d0106010c6f98f131c6e01548348f8d0e06456c00e8f0b008a064426f8a0506a655ca02ac043034637ca021cf130146001c0218d3f010e3c34216871b017a010c23380550161021e233804300aa3c5469f81eb0191010e02183c91f8a021a046c0831495010e0778f0d1e26006c71b80070836021c0468f0b1e2e137c0218e870ace3c5427c870b0f0e1e2c82987c710a2149476380ab24a1010e786801b1c6e137c021800709fa034496e80cb026d034626f878b0f8e148a043c01b1c6e004c0ca80871d8d02c629a8f14810f14d42b540559a7e03c4023cf131e1e006c71b8d3f007a001c02380d11e21011e2508d3f185e3c4c00d8e37007a001c785843901021b743c2870b02863c3200ac3c31f11) (ReplayFast.packedGroup 6 0x56c2b885f30a0e00047dd90210402203c3f9804912de46c430285eb04a63aec4ad897b0e2e253a024c96d2042203c3f9815b0ae217cc00086691f7608040218607126217aa021c96d0cce012c4a7404192ce010c1a8804112da0fbc063818d2362080412986050b46056a020c04306ee25044b385f9029a40744ac86050082016c024807307ae257c89f82c312d101261bb901d0c0a05344ac85f912c60f6c0364041810201044b140438086012402d808586ae55ca020c67b108a01041c389688093010c4ad89670bf20124043808912c6253c1ed84130b1e18143eb87f112f6056a024c04312ce257c1eb808512c60fcc02482111df1012633d84dd008201244b44089808619ec4b3808712c601041c48968810f010c4ad869f1282259c2fc8411227e25644b482e70cee087491f84470fae1d643f182fb09ea14044b240858c76010e4b385f912da031c100815b0ae2010c7dd408186ae21140408683031a0ba48d8814d1282056c12981810c0a25b42ec85a301070804022408192b20fbc4b6867b1282020403983d70d26257a040c5db123a14ac4af407386ee407430285f900db01b4309896880db0e3491e9330808315bc2fc83570a860f6c10f87d70fba1f8c020895b06ee1b04302806d12b20e344a0406d831a0d640ad40418d3e47a201fc2ff02c5006615282af08022592007c25704ed001e00385ff0cc2003c2b4863121a6006480c828b0d5900662ff800f0ad213fa007c0070bfe19840078567078e18c431491bd238a0a2ca5a400f8bfe15ac26284a70031001e00394a90bfe488c32585690c6219848de942f0bfe001c91185690c62042c33091bd21a64d5ca11800f244e4662012c66f0cea312200cd3b510ed001e01290d5000d003e24381df08da187a003c00f007e009408594230bfe198426284c30c4a159c020859528421944329864b0af23f2c35f81a5068a0bbc4778089003216f409c834f046a001a007d357004a198403985ff004a165401f94230c960afc2ff8661203209ac68593ff001e07140f18394807f0914012c06d007e0104012403f8bfe19841d886ac804b16dc03681db03ba023ca118b6b03aa17fc3308083010218b42618567122e00941d388ed13ca02148e48d612552021c284803f1a32268c03e89a0810f3cf477b82431af5021654d8a9f144a181c137408180da16dc0ee808f010a0b24040408580da508c04186610bfe245c30f84b3273a076c10c408383ba075419f80830ba6186c30c885d1d2e0722041c5ff0cc20e9c0e8406d8bfe18ac020942300da186430d808311a2224a041c10f284601b42ff81df0aba070c91086c28103358451d406d8b6e17fc0d2857d072a077a035cd6102f9019e004804480cb2dac544840114d9018ea948a2680c30924644405b873a259a02cc73f024d015e0988af880ab056c027c00124f1012e0ad83cf128101264b1804912ce25944a0895f0bb6133c2878961045e056a024c8451249011e33d8c3507b1010e3358964807b0004345880f0fe6056c2b885f324f2009c341869d129e4b240218605007a17bc12b822112b500f60ad800124f21a2c407894f0d3a00f496440438ae217cc2f4803d88ea258200bc0270002056c343895d108a0cb401e94231dea259c1ce85f30ae21804377896f2146203c40688190fe63eb43bc80330c0a005c4ad87eb2179005e013895d02b600f4a11896700021a1c1968ef5073a17cc2b888450c021bbc4b790a3101e1fcc4068fad00661814036866724f22504101869d0cb22104023835f07024d1c2a484851ed63dec0218ec904be005c26681190c81011e342812a80670a1c01985eb06be256c129822a807b056c4228201007a259c10885f30ae2180411486ef12dd00f63438001065a2504013868512ba2114492896f21462054406873b1f5a00f4302828700660d7c095895a807b247c2ba82010d0a16fc2e0821b04960b3ca89862e807722a499a85a900c245ca019c363072500ae000892c80472464473922a803728cc1028aac802b224c009c55706020b2c361400796d62234003400d801a53b417c4007aa7e3d4a002c01500263c2c011803308923c440028f0f08e637cc35e83c100b6001c0068d3f0836006c71b803d01f2020436f905303261acc7638115026a13740154015800e003469f80330836006c71b803d0046004c78584491e2203e404086e70f620014a7c8f0e8027004c78980330836006c71b800d1a7e00f40028f0f000e322c1de84df01723c4478b82471da6005436f871b010a04446f9883f00b2011a00ac01b1c6e004c78984df000e003469f80051e1e0ef4019803d08363c5c1238ed301061dfc82983dd08ee37cc8ad8193034600548b240138066106c0068d3f004600147878007089e112c78880131e1500ce0248f11007600cc02a403b80923c4401d8f0b001a34fc21c806680670124788802300963fcc010801b1c6e003469f803d000e322c019871b1be649748788110806700147878497006600ec78583bd01661b72019c0491e22008c0258ff3004200ec78580051e1e322c23b80331be501260028f0f00763c2c0068d3f000e0122025c03b1e16003469f8023000a3c3c00384a31e220126ab084e50db900ee01183c11fe612bc1c1903f000a322c01d92df226a12642a0403b804612bc78a800d1a7e)) (q (ReplayFast.packedGroup 6 0x144c518401b84223884718815100c5004e519913d00263f4c81480230036080440d900b20f2058c5ac8afb043a00cc59f8b570bf20eac1da802d0df64c1c071401b96b240a40098031053208c40178023006644d457d821d0db62d5c00d8083260a3b62018d029002600bc0118033226a2d6457d8b3f16ae08742e78031006e006c041805f02d23a0a01bd02900d200da018c9cb000602b455680691c7900b62e7824c8047405c32594a91fa640a401191db02c6402c01890170c96004c18f802f0bfe4c6c01683b50282096c42984d910fe24f4056898e804700c480b864f00260c7c0a0802f20520d5c30182df245644d476a8743298a0a7426082c5025a008a041cafb16b22ab48478b56805f004c814802f0462020c119402f8026022405a915b223600ba027c3b5009d00be06b80d9005d02267e9905d076a052a043c087046208cc0348083803e1b22040cfa320821834414405792b2015c4df406795422a8c1b58ab6806300cc5988b590baa40a403e806715f608749b0812f20520204118803102c607da040cd4b02d644d467c4067966201f45ac85d5002640a49b08067053208c46a7821d15f5019e03e85d519e5004e009913d16b1017e0b6816f1c25013e04083b680970fc446d8460808341748ab82a0802716748148afb123a2d7c025954f008217fc5568b570026056a025cfd3075624745af902915f608740258b0f06d63c6c2e7800716ad012e80b864b0c9e40a457d821d118200cc41494d324a2061401b85d50b9e2cc45ab931b03fa0f9a01bcf271d2605ac0b68e3d2172353a00bc415082e00d42b04011826200ca006c01102b617cc34e850713160034000836705c619ac334820100ce2d62006c00d0252005c00382fc802f1434000800b0f9e428c40787f30cce1a1c36b8995009e0f4c23a848108f651a430284c50f4611948948e10801b0034008c00706090036286923307a6002c3518507106e005c00681a7009d003600884d32022143456c8c4316620f2c00640178a32005a008c011006e012c28a8a0b0a8e3092025c35d13dd00de00886a3006e15c402580830451012e005850d0d0e07b491983d32732013a01bc011000e0962008c50d006e19ac008923307a60fac0ad804f26ed00460088007041d00460058010806f002c2868037000e088c008c6a3008a004420282010ae208a201bc66320224874269923304d2017c1e983e507d6011401c803703e207cc33281e10d4601ec027804b106e310a040c08709a202040b580e0810f08e42228243047a388a040c4d1261101fe0a88d0280e7056c0009336801b198c342800c801f17dc0074071946204c44d2406d87ae11fa035c007146900ee01d942480d3402c26b40518a8601fa023c547008d00fe092803e804b19a4012404b8cc609ea023c5fd015100ee120903d0c060fa401d4043a96e041a020d00b1f461c5a00ec60d000900561af822a8027173c8c9923d02a5003609e865680171e6c6f28557001600340ec81a129fe14f4326801303ae0052006c55700160484006801d0082078c2c2864d09c101060058943028100762ab800b08da4fa491c80d48017002c6f2855711ae08b2005cde50aae001c00e88750c764e9c296841326e20c942b4800b03320414049401d801a009c2ab8b6b0086070c00e83010082193429c80e525b60e3c163832729da001200ec043038600340138de50aae1864165883b121223bc1c78105064e250c18e8233000a1cfc96f801c8083070c00680270aae0c0432686430a7253fc07292db24a2493c279927d071e03ac19381df00820ff4156840b15c5010e6f285570d861b1432686190c3614e4a7f889301ca0312020c1a3067900767238ce31c3608f418c400d9bca155c00681d51222077499680ec801b0c0c07480d901d6033c2ab88e902ce076c45e80bb094212b4254941503ae15ac13382170d8a1934270925107560eb4018801d06e6003404591db008a01aa006d2fd008211640064041a3b601146b085ad00b1003622f8071001a014201ec5710b3d00ce01e800712ce005c019896c807b011c4b189610086001c4b3803d12d22594020804b12be14b418781db1282016c108894f01fa24dc2e783ae8097150c9cb93b70f21011e4b080470086012689f84c5096242e4918404792be25bc0038967007a005c4b4896d0cde15bc3c885cd0fae259402087e3080210442d78959043a2502021c96d002e001c4b3403d92ce005c01e896c808301049fa815f0d31010601e896912ce00cc4b789650ce225844af87910b9a1f5c3f1939b02b500f64b289670712257c01e92d912c500f64b083d7006625bc34d85f9099e143c2a192aa8067010401e40178d0e005c3438507006625a40ad85710be616d44b7823f045100f601e89690c26104a01ec03d12be4fdc01e895f12c225b49f583db12c6149c106403d92c21e443ee8815007a40844b6403d8cf646dc32f803d1172081c14d8182808316044a0804312d2173c02040438086257c422886d0ebe184c1bf8170808716044a085db008301044b0403d807a18ec4b2804712c500f631d8068802f25b4019801712d100ce0ad85710be625b4283804912ba4084407880d0fe63eb401e896f0086181c019403d82b615c42f980010cd23eec1008055007a258402283db0c16258a024c96d0cd2) (q (ReplayFast.packedGroup 6 0x2bfc0558a7e80ab199c00a83d700a9027603d8b0b1686172c53f40238f3a01ec0118b1d16162d2459e836300661d4c28f80ab27222bda011c0230cce027458f83db00a9008e5aa802316bd0276283807b0156131c2a18a7f161901ee178805d80f6134c2c0804526ea01740b9813e80f7027c2fd807b015601141008037101e084c32c809c813f01ec05580450402084c01b880f0b02254c16a809f0a0a25444dd85a715a1027e2719410813b0a143fc409b87aa005204cc52d0005025e2878014810b18040424095800e0fca00bc0171061024e00b8896811b005c1fe4089802e0bd2042c0170d59020e00b86ca80f3005c685406d802e0f3200dcafd00da006a02ec4d3008a45c402e406d874a019e00b94da805f260c017406187a60f5c956801480a7005c9ff405187b60df40284041840a523200dc2f3004d005e03086610d521a9c00b805304223d140f785b2802f005c02080790cbe198c39f865f1afd005e03090b90d4e006c354806705420104330865f002d010603c8061020a006c33086a90cbe1a9c02083a50659019e82e8061810a01b404186610cc60fcc00a806700c101b6262806c80f301b403c88f500d90216036865f0cc60fe2041c06d0cbe198c03c83f918c501e632f8663098a1b5a036c01b08b9019e221843919590186655843b1971006e32f90d500360004651401b8cbe198400d80af0491006e05786610422006c1da88c28037198432f821100c1005e1248c7c802b005459780330e4a2cc42678513000e2ccc1608b2c802b005459a92d900cd0056003815b002a024c303801700da01e4599822504a6006a00ac15b000e2ccc0418a2d0b9e1f9400a809302a62bd2041c0071666196c03c872501050056049866f002e01e40038b33042a15bc044815b0be60a3c042880304a60052044c1cf012501b600b806700da154a042c1751005005e00380790e4a2ccc5168017154d01e6049807900da019c55393c500f228b458d8007010a2ccc0ba81cf0b9e19bc043c6a32516065c97c8833046e1f9c2c6408580da019c32f93ff22d60d542e2407980da019c0038b33145a01e4838854b163501e60038b33145a464c3eb87f1000e2ccc584836102b501b6003880102b601e459a86070ae601b458d8601154e2cb45998725145a0bb400b8089073e11e4113407980ce44f432f80071666180403c829b010e01b43928b1b165a2a9c4e28031015a1d3444f8a2c80f31aac033957300da2c6c553815b145a01e4599820503322c240078b3a80f31aac9a8806680db056c04685f100ce02541978007010a066459982ed145a15c459d8aa715ea01b4339807905ce1d943b387db0eba1d2c2c5849f05ed022635580670b9e022204ac0670006197c0038085166608441768b0905362ccc033852907e60a940a080631c55024e0038800811b4c540334089a6a22cca043c0670a520cd2033cb39000e2ccc28380670065020e12787f880e701141008037101e1f6403983e0809b15bc2e7804c809f226c02788891bf50206001947e80ef195491b404386b6010a038c211008901b659d836b1611019e01c85810332019c59d866700aa0114004806280cf02ac0338581033202ac0c7880d1f5a203c3f98b3b02b62cd42f985ed26aa1524034c4672405019e5978349165900e61008039101e00da031c06d05ad017e294800280b73c940af836e809f226c13082731dcd012e5a389d3015a2ad201bc0ab006d00e63ec8072806f003434740318cb6160a017c52701e500b610e802980e200ca011c66b00ee1444908401f8ff21dd4a48401b8c020b7c06640178ade173c1cc401380b63ac443f820500e1000e0ed80130006001c8ea83a08027076c8149135227a000c01180132052006c42f8fe7082e005c81f84152a660364010906900660504014801f2036015a00dc1410006004c814801b055e00cc59a85171c42054457f401f80fa145c677401b80663f4c001802d029205040119029076a006c805803680373f4c0a08003005a05241d584db076a006c0119029009e5414040830700d200ba00dcfd30292050401190292236040c834801f0462006a016cfd30282000c0119029005a4174018814f054a0ed405b8087053d00c682e8141283e3aac1188101006d00b60a08003205200b4a0f823100663f4ca568023076a1362016cfd30282000c0119029006600b49b0804f07560ed4a828081060e01a426d802f814a019a016cfd30282008c0099029296e402c0a7802d09960ed45c18513006100b602b82af043a05447488e8d1d1637544628e8e8037013c0194003800e006c00180328037076c7e983b520520e2401190b90532206c118814a80073f4c81491350712197c001801b005a00bc20c84bf0ad500b60118fd300420fc47ed804e803708cc07594e6800707740ed8fd3076a40a400991350712008c001905d22b641a417080d2800748c400186db071242c4025400383b63f4c1da9029002644d41c48023053e48c410880031c5a095402b82af1d62054410e802d02de3a0a001d52902a200e4001801b1c32144c13a8aaa807321fc1028eb0806f037c12d84d9003100c601982a501c633ba017c4af1039008e017921d004500be0ed81e900461ac4269923300720c2a011c03303b601c40a080132052008c5138151226a3882011c0330026) (ReplayFast.packedGroup 6 0x4c00a8cf301a2034c6748ced19ae005c01f803b0071005642f845b002a39b40698e66802b034400a8e70807b000401381db0282000c0098033007a394c022807d19c6217c22d8e55002a395a022c02723c900f6000802703b605040098033295a338c436807d146e40fc51980cb1ca900e601380d500fa2d045ab8b4d15fa026c03f403781aa321200fd03f003d00c606780d11b2d00ae01580db01a6038c6c4402b8056364c00a8d9c805f3e5c0708daa8057037406f8f84803f016400f8d6e804f017c000401f80b2007c7b2402590da0002010d03f2a663d2406e8f4e803f036c7b0401b81020002007d13d0003001c000400d8bf20082000c00d0016000401c80c5001e00da000c073018e012c05f80a90002018401b803d004d0036006807a801f003c0ad400d80ce006c00684d3003e019c01286850106024c00684d3013e00ac956802f027e0f940fc402b804e001c05982110066003401590b9295a4862015c07d015e34a2012c00d00ce004c194800703b6084405983371c51008605d8488803f001c00682510152056c10880b3016a002c01280010066007c010802b059a022c69c807d00ba019430384f68057003400f83e52559007e0068251042202cc005801f09a604fc85c84c50961007e019815b016a0b3420a8efb00ca02c403e86071a723bf4a41808e801b056c035800b000e030c0068013013a133c00080c901090036035807b001a4e2c00580c10072007c0398363010a039c00580c50072001c2a180310a92014200fc00b018a00dc07380070002012c05f802b100e1d2c0768084801b01ec035800b001a0114055938b018201cc01c801f06c600dc042854326de009a022c35500d10036006800700020f6c042400d818e02fc9c580550182002c022869b0ff21dd485f800c807b0814005803c80d348a4025405980b203640718d7280b302e46bc4047808e35b406f8f56808f005406e8d6e807b056c050803c8063031401b80390a86030407386d10f6e201c3ee881f0ec2001c0188001008e012c039815b01461fd419c846700d1014606080370d6e18e405b815a8063001c000803100f6004c0598050806300c41b180730097000406382f08047535429d401b8046075400d402380962b9c0c4802a8037012c0098329000e08440598e2920b63a040ed803300360544011404b82b6016457381770026001c00080b30096018493b404b832602fc3ef87210096067202cc193009601c40c98033014a0ca402c9251012102969af819300660ca4048c09d02a20a7c6ed406982ee14f202cceb300b1018e72d80631ca640fc72a80d901c6338c72b81090121018e06980d11cae54cc72a401383b601a405280128053026c955401380ce076c0348029000e3ac406a801304223ac41f980631df1029604c80a480d3076c097805f000e4efc0348565243902de00085710be64efc2cf929f016d030e06280b280b7017c02d40b981be3dba056c52f05b61a52030c085000e000403080ac80d3021407280ef25fa01a405d80b880d3031c04280e7006e00ac03480c281df0394063808501ce00dc01584b50ad21542072c09d00d6039c01580c103ea00ca023c0c701ca12d401b80bf0056001c2628001010a012c05d80470f521c8c0cf819b108e0292072c03100f6031c042804b01de4bf42b5829f000e000403080f10756383ca8484e91d6653ac072853881e3380c8b880b31bd103be0258059853e0162073c69b01cd00c60638085006e02fc015800b000e00e4000869b00621d34076c11f004d039e0058038802b107400a40e3884e0052070c4230029037e214801481bb10d400a40db8882005206cc42f002901f603e801481af175400a40d58bb60052069c433002903462108014819f10ec00a40cd8a3a0052065c401002901462fc80508193150c23740c780160316029801f80ce01ec01c8073000e4efc34d80c1003e023405f40c182b617d4042400f84da009c059800e817f02142a3802a817b001c59140bb87ae005205cc007000300045b240b780021ff2025c00100950166000805880cb000403240b580022daa059c001049102c6000818a815f0004a4b40ad80023ee2055c001109d02a6000879e814b000439f40a380024922050c00118ad027e00088d0813b00045ae408580022d1a03dc001165101ce0008b1680e30004581406b80022d4a02ec001153d01560008ade808b000461e403980022dca01bc001156900ae00089d2804f000451d40238002283200dc00113b900360008a808013173400a4001800e000400680708003002c000800916cd00060ad80090036014c300800d001600243f68085008a0004145907907e24ff426981ca80030004851880f0012008c10780730055008e0048a0900121964a2e8c22801b023402e803710321de4006800b004600241d28039004e2d9a01cc0091621009e00480271bd62aba013c00916450036000800d214620347d6805303120e94013805500dd0036029800b0002008c0048aeb001a3104335868910321de401c800900de55ac1af941d17b901760ed802680ab0d7c818831c80730e94013402380d6002628380390012023402240098772017400580230012027402a8aa5163a01ec592409d96922adc5b6807b80c24f4202ac07b013a015495693db07a615249f587c31626)))) (q (q (ReplayFast.packedGroup 5 0x1eec01c801f001e017c03c8012803f009c033850d011a01842a293110095004e013805b00ba03540338ad511e21f5c3f185710cde004c2d5401d8a86133c04b8028803300643698d9c803335a442f8f46802f36748488e6c802b54cc20b85590c5e18040404005800a01ac003801700e2019c025850d00b601340324005800a0162009c0cb0095001617980028003003c2b4800f00d200042b280051fce004c29e81bf002a02348e4401580a6004e0078069000200147f3856500f6243429e81bf0026472400a88931fe615ec2a7401581020d02009c00100f60ba4036808907060204317400580d2009c0009361000e0fcc0024003802a000a008c08f00050016015802e8007011489a8025002200f4039800b0006132420b8083004235aa001c03d00aa004c00f8057055e00440398005000600647a5802d0039000e01e8055002605040058003014d001601e80550026007c02b82af00e6008c0168004804749147d18fb10e3a013c14b887e803f00f402a801302820044728800b000701fc0014011807a0154009814100e6002c031874f00ae0d94030801100cd004e01e807326c200f42b48023002600f402a8073015a007a009c013007a01540398047015a105c01880eb01d201d441f4023806a004c01f803d00e6002c011808b1ad6036c7a94023807e00f42b28022807f002c01f803c806b15a401e4031846208cc01a81cc805f0244018802e812336347c580d91efd023e04780008007000c8c7408f8006057a045c00303fd0216001838a8107000c2854001a7ea0002040c003294d01fe001946e80f70004001942e80f3000c5e140778712000203ac00300f101ce296800080e3405c000406b8cfe0002034c67d0001019e0018b1e80cb000c58e40618006270a02fc003164901760018a2a80b7000c591405980062bca02ac5290001014600180d50179012e0018b2080930b04517402386aa0624011403f80060e442b28355031214ec0e98076802700cc000803f1ae648ec009403f807e011691d8000807f000485c90ef26c2395c74f816b0a5a3db2009c075002644d40e34013800200fc294852d212235cc03e8007002500fe0008f6d096e00fc72b90a51d3e05b485c8d72807f05bc0b58d7321de3a7a01ecfd3000100ee03e80328073000c595402780b6000200bc04900010056001832280270fcc1598f5a8007000404c8002801300241b64003804e0254000803d0642009c0ed8141002600cc0018a33008a289c0a891351c3d000e0008003004e076c0a08013006601f400a8e6519ce217c22d8e5f01c6398a00ac001006601f4001803d06421a4401381db0282) (ReplayFast.packedGroup 3 0x3540008005006601f4006800315562d3c0099192800700340088003006601f406a8001000a2b54066801f156215bc33781cf00421e742c44021806600143eb87df1f5a1eec35a94f506be0d8c4db806f1545007e06a803700271ce4020400d804e004406a8001001a048c0138033169e2b54066869b04ca0baa006c02700221a6c06a8013001a2cf456a878d02b5004e0e7866f000a004406a801306c6021a009c02700a6023418d400f811a2752002c00f00ee0174007800500bd003e007800700b5003e013805d00a2003c0338581010a2b54108833a801f002c003802700b6056c02e801101aa019c56a88f10fbe)) (q (ReplayFast.packedGroup 2 0x142ce801b00e6035c019800700fa2d5c0658003155e0b4c00c92810029000e01380070c0215646ce801700863ac2000c02700160004008800316aa2db456a800d0066033400787b90fba0022007c02700162d54a7a800e801300245a4400d804e0044005800316aa2b540028ab70076007a001c0270022) (q (ReplayFast.packedGroup 1 0x1c0088001146228d451e869b1466025c2678048800300040018005000e01dc5b04005804e0004003800b169a2d9c34d8b5716820f8400e40038002) (ReplayFast.packedGroup 0 0x270016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33711 : (runProg 6 (evenMask 217) (s33711,get4 s33711 0) p33711).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h64 h76 h80 h84 h90 h102 h107 h109 h112 h116 h117 h120 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u45 := (R u109 Z2295 109)
  have u48 := (R u112 Z2454 112)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u112 (R u109 Z2377 109) 112) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33711 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3824,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z864,Z5016,Z864,Z864⟩,⟨Z1773,(R Z5678 u107 107),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2813 120) 126),(R Z6992 u28 28),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨Z163,(R Z4142 u84 84),Z163,Z163⟩,⟨Z1105,(R Z5155 u84 84),Z1105,Z1105⟩,⟨Z1942,(R Z6194 u28 28),Z1942,Z1942⟩,⟨(R u121 Z3055 121),(R Z7205 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4494,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1372,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1372,Z1372⟩,⟨Z2204,Z6755,Z2204,Z2204⟩,⟨Z3413,(R Z7578 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z628,(R (R Z4838 u76 76) u102 102),Z628,Z628⟩,⟨Z1590,(R Z5443 u102 102),Z1590,Z1590⟩,⟨Z2560,Z6850,Z2560,Z2560⟩,⟨Z3635,Z7799,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3874,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z938,(R Z5067 u84 84),Z938,Z938⟩,⟨Z1821,(R Z5716 u102 102),Z1821,Z1821⟩,⟨(R u120 Z2907 120),Z7049,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4232,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,(R (R Z5193 u26 26) u90 90),Z1128,Z1128⟩,⟨(R u71 Z2007 71),(R Z6558 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 Z3181 62),(R Z7253 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4616 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1427,(R (R (R Z5343 u26 26) u90 90) u107 107),Z1427,Z1427⟩,⟨Z2262,Z6773,Z2262,Z2262⟩,⟨Z3456,Z7614,Z3456,Z3456⟩⟩,⟨⟨(R u80 Z679 80),(R (R Z4899 u76 76) u117 117),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),Z5498,(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2620,Z6869,Z2620,Z2620⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z3985 u26 26) u76 76) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z980,(R Z5089 u84 84),Z980,Z980⟩,⟨Z1837,(R Z5806 u107 107),Z1837,Z1837⟩,⟨(R u57 Z2948 57),(R Z7108 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1167 71),Z5230,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u120 Z2062 120),Z6717,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7288 u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1485,(R (R (R Z5367 u26 26) u90 90) u102 102),Z1485,Z1485⟩,⟨(R (R u109 Z2347 109) u125 125),Z6809,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3521,Z7708,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R Z4938 u26 26) u90 90),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1689 65),Z5579,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),Z6892,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4044 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1049,(R (R Z5127 u84 84) u102 102),Z1049,Z1049⟩,⟨(R Z1868 u116 116),Z6010,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7146,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4368,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R Z5280 u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2157,Z6737,Z2157,Z2157⟩,⟨Z3353,Z7503,Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R (R Z4788 u26 26) u76 76) u90 90) u102 102),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1554,(R (R Z5403 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u109 Z2443 109),(R Z6829 u28 28),(R u109 Z2443 109),(R u109 Z2443 109)⟩,⟨Z3589,(R Z7749 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z811,Z4979,Z811,Z811⟩,⟨Z1736,(R Z5653 u102 102),Z1736,Z1736⟩,⟨(R Z2689 u56 56),Z6912,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3835,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R Z5023 u107 107),Z887,Z887⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨Z2839,(R Z6996 u28 28),Z2839,Z2839⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4170 u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1112,(R (R Z5163 u84 84) u107 107),Z1112,Z1112⟩,⟨Z1950,(R Z6362 u28 28),Z1950,Z1950⟩,⟨(R Z3092 u64 64),Z7218,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4516 u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1377,(R (R Z5328 u26 26) u90 90),Z1377,Z1377⟩,⟨Z2212,Z6759,Z2212,Z2212⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u109 Z635 109),(R Z4844 u76 76),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1595,Z5452,Z1595,Z1595⟩,⟨Z2581,Z6856,Z2581,Z2581⟩,⟨Z3645,Z7809,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3878,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R (R Z5074 u26 26) u84 84) u90 90),Z958,Z958⟩,⟨Z1825,(R (R Z5739 u102 102) u117 117),Z1825,Z1825⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),(R Z7085 u28 28),(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z262,Z4252,Z262,Z262⟩,⟨(R u7 Z1137 7),(R (R (R Z5197 u26 26) u90 90) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2016 71),Z6610,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 Z3206 126),Z7261,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4692,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5350 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2280 112),Z6794,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3495,(R Z7633 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4910 u84 84) u102 102),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1637,Z5519,Z1637,Z1637⟩,⟨Z2633,Z6875,Z2633,Z2633⟩,Z3679⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3996 u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z989,(R Z5101 u84 84),Z989,Z989⟩,⟨Z1845,(R Z5816 u107 107),Z1845,Z1845⟩,⟨(R u121 Z2953 121),Z7119,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4296 u26 26) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u71 Z1174 71),Z5253,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2075 120),(R Z6721 u28 28),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3318,(R (R Z7360 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z493,(R (R Z4763 u76 76) u84 84),Z493,Z493⟩,⟨(R Z1496 u125 125),(R (R (R Z5372 u26 26) u90 90) u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2401,Z6813,Z2401,Z2401⟩,⟨Z3528,(R Z7733 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4942 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5588,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6896,Z2665,Z2665⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4056,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5133 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1893 u45 45),Z6030,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u57 Z3020 57),Z7154,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4388 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1274 121),Z5301,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2164,Z6741,Z2164,Z2164⟩,⟨Z3372,Z7513,Z3372,Z3372⟩⟩,⟨⟨Z548,(R (R (R Z4794 u26 26) u76 76) u90 90),Z548,Z548⟩,⟨Z1564,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1564,Z1564⟩,⟨(R u112 (R u80 Z2498 80) 112),(R Z6837 u116 116),(R u112 (R u80 Z2498 80) 112),(R u112 (R u80 Z2498 80) 112)⟩,⟨Z3608,(R Z7754 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u1 Z825 1),Z4992,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1746,(R (R Z5659 u102 102) u117 117),Z1746,Z1746⟩,⟨Z2740,(R Z6949 u28 28),Z2740,Z2740⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3860,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z912 u84 84) u90 90),Z5046,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z5701,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2851,(R Z7029 u116 116),Z2851,Z2851⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4184 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,(R Z5181 u84 84),Z1118,Z1118⟩,⟨(R u7 Z1986 7),(R Z6454 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3107,Z7223,Z3107,Z3107⟩⟩,⟨⟨Z387,(R Z4552 u102 102),Z387,Z387⟩,⟨Z1386,(R (R Z5334 u26 26) u90 90),Z1386,Z1386⟩,⟨Z2245,Z6763,Z2245,Z2245⟩,⟨Z3437,(R Z7592 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z646,(R (R Z4859 u76 76) u107 107),Z646,Z646⟩,⟨Z1601,(R Z5464 u107 107),Z1601,Z1601⟩,⟨Z2596,Z6860,Z2596,Z2596⟩,⟨Z3656,Z7822,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,(R Z5755 u107 107),Z1829,Z1829⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),Z7091,(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z269,(R (R Z4260 u26 26) u90 90),Z269,Z269⟩,⟨(R u7 Z1145 7),(R (R Z5203 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),Z6638,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3231,Z7267,Z3231,Z3231⟩⟩,⟨⟨Z453,Z4708,Z453,Z453⟩,⟨Z1461,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1461,Z1461⟩,⟨(R u109 Z2332 109),Z6799,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3503,(R Z7651 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z705,(R Z4916 u84 84),Z705,Z705⟩,⟨(R u80 Z1644 80),Z5531,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨Z2651,(R Z6881 u116 116),Z2651,Z2651⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4010 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z996 u28 28),(R Z5110 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1851,(R Z5858 u117 117),Z1851,Z1851⟩,⟨(R u121 Z2961 121),(R Z7128 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4308 u26 26) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,(R (R Z5259 u102 102) u107 107),Z1183,Z1183⟩,⟨(R u57 Z2093 57),Z6725,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,Z7490,Z3323,Z3323⟩⟩,⟨⟨Z503,(R (R Z4773 u76 76) u102 102),Z503,Z503⟩,⟨(R u126 Z1530 126),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2426 u48 48),Z6817,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z4948 u26 26) u90 90) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),Z5597,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6900,Z2674,Z2674⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1079,(R (R Z5138 u84 84) u102 102),Z1079,Z1079⟩,⟨Z1925,Z6074,Z1925,Z1925⟩,⟨(R u57 Z3030 57),(R Z7165 u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4416,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1280 121),(R Z5309 u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2183 u110 110),Z6745,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3380,(R Z7520 u116 116),Z3380,Z3380⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z4803 u76 76),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1578,(R (R (R Z5414 u26 26) u90 90) u117 117),Z1578,Z1578⟩,⟨(R u57 Z2512 57),(R Z6842 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R Z7764 u28 28) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z845 65),Z5000,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,Z5666,Z1758,Z1758⟩,⟨Z2772,Z6960,Z2772,Z2772⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3864,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5059 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1817 u107 107),(R Z5711 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2859 120),Z7042,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4200,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R Z5186 u84 84),Z1124,Z1124⟩,⟨(R u7 Z1993 7),(R Z6543 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3123 u116 116) u128 128),Z7244,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4602 u107 107),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1390,(R (R Z5339 u26 26) u90 90),Z1390,Z1390⟩,⟨Z2252,(R Z6769 u28 28),Z2252,Z2252⟩,⟨Z3446,(R Z7596 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R (R Z4870 u76 76) u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨Z1605,(R Z5475 u107 107),Z1605,Z1605⟩,⟨Z2611,Z6865,Z2611,Z2611⟩,⟨Z3665,Z7827,Z3665,Z3665⟩⟩⟩,⟨⟨⟨Z35,(R Z3939 u107 107),Z35,Z35⟩,⟨Z973,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z973,Z973⟩,⟨Z1833,Z5774,Z1833,Z1833⟩,⟨(R u57 Z2941 57),Z7098,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4274 u26 26) u90 90),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1158 71),Z5210,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2052 u48 48),(R Z6694 u116 116),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3254,Z7278,Z3254,Z3254⟩⟩,⟨⟨Z473,(R (R Z4740 u76 76) u102 102),Z473,Z473⟩,⟨(R Z1471 u30 30),(R (R Z5361 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),(R Z6804 u116 116),(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩,⟨Z3509,(R Z7688 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z5546,Z1659,Z1659⟩,⟨Z2657,Z6888,Z2657,Z2657⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4030 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1038,(R Z5115 u84 84),Z1038,Z1038⟩,⟨Z1859,(R Z5990 u28 28),Z1859,Z1859⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7133 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4332,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1207 u56 56),(R Z5268 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6731,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z3339,Z7497,Z3339,Z3339⟩⟩,⟨⟨Z518,(R (R (R Z4784 u26 26) u76 76) u90 90),Z518,Z518⟩,⟨(R u126 Z1542 126),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u112 (R u109 Z2431 109) 112),Z6821,(R u112 (R u109 Z2431 109) 112),(R u112 (R u109 Z2431 109) 112)⟩,⟨Z3572,(R Z7742 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u112 (R u80 Z799 80) 112),Z4956,(R u112 (R u80 Z799 80) 112),(R u112 (R u80 Z799 80) 112)⟩,⟨Z1726,(R Z5623 u107 107),Z1726,Z1726⟩,⟨Z2681,Z6906,Z2681,Z2681⟩,Z3776⟩⟩,⟨⟨⟨Z158,(R (R (R Z4128 u26 26) u84 84) u90 90),Z158,Z158⟩,⟨(R Z1100 u30 30),(R (R Z5146 u84 84) u102 102),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1933,(R Z6094 u116 116),Z1933,Z1933⟩,⟨(R u57 Z3034 57),Z7185,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4472 u102 102),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),(R (R Z5317 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2194,Z6751,Z2194,Z2194⟩,⟨Z3386,(R Z7544 u116 116),Z3386,Z3386⟩⟩,⟨⟨Z620,(R Z4826 u76 76),Z620,Z620⟩,⟨Z1584,Z5429,Z1584,Z1584⟩,⟨(R u121 Z2542 121),(R (R Z6846 u28 28) u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,Z7770,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5008 u102 102) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5671,Z1762,Z1762⟩,⟨(R u62 Z2789 62),Z6978,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3825,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z868,(R Z5017 u117 117),Z868,Z868⟩,⟨Z1787,(R Z5679 u107 107),Z1787,Z1787⟩,⟨(R u126 Z2816 126),(R Z6993 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z164,(R Z4144 u84 84),Z164,Z164⟩,⟨Z1106,(R Z5156 u84 84),Z1106,Z1106⟩,⟨Z1945,(R Z6195 u28 28),Z1945,Z1945⟩,⟨(R u121 Z3057 121),Z7211,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z364 71),Z4506,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1373,(R (R Z5325 u26 26) u90 90),Z1373,Z1373⟩,⟨Z2207,Z6756,Z2207,Z2207⟩,⟨Z3415,Z7581,Z3415,Z3415⟩⟩,⟨⟨(R u109 Z629 109),(R Z4839 u76 76),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨Z1591,Z5444,Z1591,Z1591⟩,⟨Z2572,Z6852,Z2572,Z2572⟩,⟨Z3641,Z7800,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3875,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z940,(R Z5068 u84 84),Z940,Z940⟩,⟨Z1822,(R (R Z5719 u102 102) u107 107),Z1822,Z1822⟩,⟨(R u120 Z2908 120),Z7082,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4236,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,(R (R Z5194 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u71 Z2010 71),(R (R Z6562 u28 28) u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 Z3191 62),(R (R Z7255 u28 28) u116 116),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4620 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5346 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2264 u48 48),Z6774,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3458,(R Z7616 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u80 Z680 80),(R Z4903 u76 76),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z5508,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2623,Z6871,Z2623,Z2623⟩,Z3674⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z982,(R Z5090 u84 84),Z982,Z982⟩,⟨Z1838,(R (R Z5807 u107 107) u117 117),Z1838,Z1838⟩,⟨(R u121 Z2949 121),Z7113,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4292 u26 26) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1169 71),(R Z5247 u102 102),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u120 (R u112 Z2064 112) 120),Z6718,(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7308,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4754 u76 76) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1487,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1487,Z1487⟩,⟨(R u62 Z2365 62),Z6810,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3522,Z7713,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R Z4939 u26 26) u90 90),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5582 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2662 u116 116),Z6893,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨Z88,(R Z4046 u76 76),Z88,Z88⟩,⟨Z1070,(R Z5128 u84 84),Z1070,Z1070⟩,⟨(R Z1869 u116 116),Z6014,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7147,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4376,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R Z5283 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2159,(R Z6738 u28 28),Z2159,Z2159⟩,⟨Z3355,Z7506,Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R (R Z4789 u26 26) u76 76) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1557,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1557,Z1557⟩,⟨(R u112 Z2485 112),Z6830,(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3591,(R Z7750 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z814 1),(R Z4980 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1738,(R (R Z5654 u102 102) u107 107),Z1738,Z1738⟩,⟨Z2690,Z6913,Z2690,Z2690⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,(R (R Z5025 u107 107) u117 117),Z897,Z897⟩,⟨Z1791,Z5697,Z1791,Z1791⟩,⟨(R Z2848 u56 56),(R (R Z6999 u28 28) u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4172 u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1113,(R (R Z5164 u84 84) u107 107),Z1113,Z1113⟩,⟨Z1977,(R Z6410 u28 28),Z1977,Z1977⟩,⟨(R (R Z3093 u28 28) u64 64),Z7219,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R Z4518 u102 102) u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1378,(R (R (R Z5329 u26 26) u90 90) u102 102),Z1378,Z1378⟩,⟨Z2213,Z6760,Z2213,Z2213⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u109 Z638 109),(R Z4847 u76 76),(R u109 Z638 109),(R u109 Z638 109)⟩,⟨Z1597,Z5453,Z1597,Z1597⟩,⟨Z2582,Z6857,Z2582,Z2582⟩,⟨Z3647,(R Z7810 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R (R Z5075 u26 26) u84 84) u90 90),Z961,Z961⟩,⟨Z1826,(R Z5742 u102 102),Z1826,Z1826⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z7087,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z265,(R (R Z4254 u26 26) u90 90),Z265,Z265⟩,⟨(R u7 Z1139 7),(R (R Z5198 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2018 71),Z6614,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3208 126),Z7262,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4694 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5351 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2282,Z6795,Z2282,Z2282⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨(R u80 Z690 80),(R Z4911 u84 84),(R u80 Z690 80),(R u80 Z690 80)⟩,⟨(R u80 Z1638 80),(R Z5521 u102 102),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨Z2634,(R Z6876 u116 116),Z2634,Z2634⟩,Z3689⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4002 u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z992 u28 28),(R Z5102 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1846,(R Z5853 u117 117),Z1846,Z1846⟩,⟨(R u121 Z2955 121),Z7121,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4298 u26 26) u90 90) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1175 71),(R Z5254 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6722,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨Z3319,Z7367,Z3319,Z3319⟩⟩,⟨⟨Z496,(R (R Z4766 u76 76) u84 84),Z496,Z496⟩,⟨(R Z1497 u125 125),(R (R (R Z5373 u26 26) u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2418,Z6814,Z2418,Z2418⟩,⟨Z3531,(R Z7734 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4943 u26 26) u90 90) u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),(R Z5589 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2668,Z6897,Z2668,Z2668⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4060 u26 26) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1075 u117 117),(R (R Z5134 u84 84) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z1894,Z6031,Z1894,Z1894⟩,⟨(R u57 Z3021 57),Z7155,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4400,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1276 121),Z5302,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2166,Z6742,Z2166,Z2166⟩,⟨Z3373,Z7515,Z3373,Z3373⟩⟩,⟨⟨Z550,(R (R (R (R Z4795 u26 26) u76 76) u90 90) u117 117),Z550,Z550⟩,⟨Z1566,(R (R Z5410 u26 26) u90 90),Z1566,Z1566⟩,⟨(R (R u112 (R Z2501 u110 110) 112) u128 128),(R Z6839 u28 28),(R (R u112 (R Z2501 u110 110) 112) u128 128),(R (R u112 (R Z2501 u110 110) 112) u128 128)⟩,⟨Z3609,(R (R Z7757 u28 28) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u1 Z827 1),(R Z4993 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1752,(R Z5661 u102 102),Z1752,Z1752⟩,⟨Z2741,Z6953,Z2741,Z2741⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3861,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z913 u84 84),Z5049,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1814,(R Z5703 u117 117),Z1814,Z1814⟩,⟨(R u120 Z2856 120),Z7039,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z194,(R Z4186 u84 84),Z194,Z194⟩,⟨Z1119,(R Z5182 u84 84),Z1119,Z1119⟩,⟨(R u7 Z1987 7),(R Z6534 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7225 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4576 u117 117),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1387,(R (R Z5335 u26 26) u90 90),Z1387,Z1387⟩,⟨Z2246,Z6766,Z2246,Z2246⟩,⟨Z3441,(R Z7593 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z652,(R Z4862 u76 76),Z652,Z652⟩,⟨Z1602,Z5467,Z1602,Z1602⟩,⟨(R Z2607 u116 116),(R Z6861 u116 116),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3658,Z7823,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1830,(R (R Z5757 u107 107) u117 117),Z1830,Z1830⟩,⟨(R u57 Z2938 57),(R Z7093 u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z270,(R (R Z4262 u26 26) u90 90),Z270,Z270⟩,⟨(R u7 Z1146 7),(R (R (R Z5204 u26 26) u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z6646 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z3232 u64 64),Z7273,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z455,(R Z4716 u117 117),Z455,Z455⟩,⟨Z1464,(R (R Z5357 u26 26) u90 90),Z1464,Z1464⟩,⟨(R u109 Z2334 109),Z6800,(R u109 Z2334 109),(R u109 Z2334 109)⟩,⟨Z3505,Z7655,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z716 7),(R Z4919 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u80 Z1646 80),(R Z5536 u102 102),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨Z2652,Z6884,Z2652,Z2652⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4012 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,(R (R Z5111 u84 84) u117 117),Z1023,Z1023⟩,⟨Z1853,(R Z5859 u117 117),Z1853,Z1853⟩,⟨(R u121 Z2962 121),(R Z7129 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4312 u26 26) u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1193,(R Z5262 u102 102),Z1193,Z1193⟩,⟨(R u121 (R u109 Z2115 109) 121),Z6726,(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨Z3326,(R Z7491 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z514,(R Z4774 u76 76),Z514,Z514⟩,⟨(R u126 Z1535 126),(R (R Z5380 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2427 u45 45),Z6818,(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3547,(R (R Z7739 u28 28) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u112 (R u80 Z788 80) 112),(R (R Z4950 u26 26) u90 90),(R u112 (R u80 Z788 80) 112),(R u112 (R u80 Z788 80) 112)⟩,⟨Z1712,(R Z5598 u102 102),Z1712,Z1712⟩,⟨Z2675,Z6903,Z2675,Z2675⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4108 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1082,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1082,Z1082⟩,⟨Z1928,Z6078,Z1928,Z1928⟩,⟨(R u57 Z3031 57),(R Z7168 u116 116),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4420,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R (R Z5314 u26 26) u90 90),Z1341,Z1341⟩,⟨(R Z2185 u110 110),(R Z6746 u116 116),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3382,(R Z7522 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4804 u76 76) u107 107),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1579,(R (R Z5417 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u57 Z2518 57),(R Z6843 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3614,(R (R Z7766 u28 28) u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z847 65),Z5001,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u102 102),Z5667,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u62 Z2777 62),(R Z6961 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z917,(R Z5061 u84 84),Z917,Z917⟩,⟨Z1818,(R Z5712 u102 102),Z1818,Z1818⟩,⟨(R u120 Z2860 120),(R Z7043 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4208,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R (R Z5188 u84 84) u117 117),Z1125,Z1125⟩,⟨(R u7 Z1995 7),(R Z6546 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7248 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4604 u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R (R Z5340 u26 26) u90 90),Z1391,Z1391⟩,⟨Z2256,Z6770,Z2256,Z2256⟩,⟨Z3447,(R Z7603 u116 116),Z3447,Z3447⟩⟩,⟨⟨(R (R Z676 u16 16) u30 30),(R (R Z4874 u76 76) u107 107),(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨Z1606,(R Z5479 u107 107),Z1606,Z1606⟩,⟨(R Z2612 u116 116),Z6866,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3666,(R Z7828 u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3976 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z974,(R (R (R Z5086 u26 26) u84 84) u90 90),Z974,Z974⟩,⟨Z1834,Z5778,Z1834,Z1834⟩,⟨(R u57 Z2942 57),Z7103,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4276 u26 26) u90 90),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1161 71),Z5216,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2053 u56 56),Z6713,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3256,Z7279,Z3256,Z3256⟩⟩,⟨⟨Z484,(R Z4741 u76 76),Z484,Z484⟩,⟨(R Z1472 u30 30),(R (R Z5362 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6806,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩,⟨Z3512,(R (R Z7695 u28 28) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z723 7),(R Z4926 u102 102),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z5572,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2658,Z6889,Z2658,Z2658⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4032 u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1041,(R Z5121 u84 84),Z1041,Z1041⟩,⟨Z1862,Z5993,Z1862,Z1862⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7135 u28 28) u116 116),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4336 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5271,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u109 Z2128 109) 121),Z6734,(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨Z3341,(R Z7499 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z519,(R (R (R Z4785 u26 26) u76 76) u90 90),Z519,Z519⟩,⟨(R u126 Z1546 126),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u112 Z2435 112),Z6822,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3574,(R Z7743 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u112 (R u80 Z800 80) 112),Z4960,(R u112 (R u80 Z800 80) 112),(R u112 (R u80 Z800 80) 112)⟩,⟨Z1729,Z5638,Z1729,Z1729⟩,⟨Z2682,(R Z6907 u28 28),Z2682,Z2682⟩,Z3778⟩⟩,⟨⟨⟨Z159,(R Z4131 u84 84),Z159,Z159⟩,⟨(R Z1102 u30 30),(R (R Z5147 u84 84) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1935,Z6098,Z1935,Z1935⟩,⟨(R u121 Z3045 121),Z7202,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4476,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5318 u26 26) u90 90) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2196,Z6752,Z2196,Z2196⟩,⟨Z3388,(R Z7550 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z621 u45 45),(R Z4828 u76 76),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1586,Z5431,Z1586,Z1586⟩,⟨(R u121 Z2547 121),(R Z6847 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z7777,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z854 65),(R Z5010 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u102 102),(R Z5674 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 Z2790 62),(R Z6982 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3830,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z877,Z5019,Z877,Z877⟩,⟨Z1788,Z5693,Z1788,Z1788⟩,⟨Z2825,(R Z6994 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z165,(R (R Z4154 u84 84) u107 107),Z165,Z165⟩,⟨Z1107,(R (R Z5159 u84 84) u107 107),Z1107,Z1107⟩,⟨Z1948,Z6245,Z1948,Z1948⟩,⟨(R u121 Z3059 121),Z7216,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4508,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1375,(R (R Z5326 u26 26) u90 90),Z1375,Z1375⟩,⟨Z2209,Z6757,Z2209,Z2209⟩,⟨Z3422,Z7584,Z3422,Z3422⟩⟩,⟨⟨Z631,(R (R Z4840 u76 76) u107 107),Z631,Z631⟩,⟨Z1592,(R Z5445 u107 107),Z1592,Z1592⟩,⟨Z2573,Z6853,Z2573,Z2573⟩,⟨Z3642,(R Z7801 u116 116),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3876,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5071 u84 84),Z942,Z942⟩,⟨Z1823,(R (R (R Z5721 u102 102) u107 107) u117 117),Z1823,Z1823⟩,⟨(R u120 Z2914 120),Z7083,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z247,(R Z4240 u117 117),Z247,Z247⟩,⟨(R u7 Z1132 7),(R (R Z5195 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2012 71),(R Z6566 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7256 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z427 65),Z4676,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5347 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2266,Z6776,Z2266,Z2266⟩,⟨Z3489,Z7622,Z3489,Z3489⟩⟩,⟨⟨(R u80 Z681 80),(R (R (R Z4905 u26 26) u84 84) u90 90),(R u80 Z681 80),(R u80 Z681 80)⟩,⟨Z1634,Z5509,Z1634,Z1634⟩,⟨Z2629,(R Z6872 u116 116),Z2629,Z2629⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z983,(R Z5096 u84 84),Z983,Z983⟩,⟨Z1839,(R Z5809 u107 107),Z1839,Z1839⟩,⟨(R u121 Z2951 121),Z7114,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4294 u26 26) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1171 71),Z5248,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6719,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R (R Z3261 u125 125) u128 128),Z7309,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4759 u76 76) u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1490,(R (R (R (R Z5369 u26 26) u90 90) u102 102) u117 117),Z1490,Z1490⟩,⟨(R u62 Z2367 62),Z6811,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3524,Z7714,Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z4940 u26 26) u90 90),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1694 65),Z5586,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2663 u116 116),Z6894,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3725⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4048 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5129 u84 84) u107 107),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1870 u116 116),(R Z6022 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z3018,(R Z7150 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z329 71),(R Z4380 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),Z5298,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2161,Z6739,Z2161,Z2161⟩,⟨Z3357,Z7508,Z3357,Z3357⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1560,(R (R Z5406 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u112 (R u80 Z2487 80) 112),Z6832,(R u112 (R u80 Z2487 80) 112),(R u112 (R u80 Z2487 80) 112)⟩,⟨Z3593,(R (R Z7752 u28 28) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z817 1),Z4981,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1740,(R Z5657 u102 102),Z1740,Z1740⟩,⟨Z2729,Z6918,Z2729,Z2729⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3858,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z909,(R Z5027 u107 107),Z909,Z909⟩,⟨Z1797,(R Z5698 u117 117),Z1797,Z1797⟩,⟨(R Z2849 u56 56),(R Z7000 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4176 u84 84) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1114,(R Z5178 u84 84),Z1114,Z1114⟩,⟨(R u7 Z1981 7),Z6422,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7220,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R (R Z4540 u102 102) u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1379,(R (R Z5330 u26 26) u90 90),Z1379,Z1379⟩,⟨Z2242,Z6761,Z2242,Z2242⟩,⟨Z3428,(R Z7590 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u109 Z641 109),(R (R Z4849 u76 76) u102 102),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1598,(R Z5454 u102 102),Z1598,Z1598⟩,⟨Z2585,Z6858,Z2585,Z2585⟩,⟨Z3649,(R Z7813 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5076 u26 26) u84 84) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1827,(R (R Z5743 u102 102) u117 117),Z1827,Z1827⟩,⟨(R (R u120 Z2928 120) u128 128),Z7088,(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z267,(R (R Z4256 u26 26) u90 90),Z267,Z267⟩,⟨(R u7 Z1141 7),(R (R (R Z5199 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z6622 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R Z7263 u116 116),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u125 125) 126) u128 128)⟩⟩,⟨⟨Z436,(R Z4696 u117 117),Z436,Z436⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5352 u26 26) u90 90) u102 102),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u112 Z2285 112),(R Z6796 u28 28),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3500,(R Z7643 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u80 Z692 80),(R (R Z4912 u84 84) u107 107),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1640 80),Z5522,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨Z2635,Z6878,Z2635,Z2635⟩,Z3690⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4004 u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z994 u28 28),(R Z5103 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨Z1848,Z5855,Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z7124,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1177,Z5256,Z1177,Z1177⟩,⟨Z2083,Z6723,Z2083,Z2083⟩,⟨Z3321,Z7378,Z3321,Z3321⟩⟩,⟨⟨Z499,(R (R Z4767 u76 76) u84 84),Z499,Z499⟩,⟨(R Z1498 u125 125),(R (R Z5376 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2423 u45 45) u48 48),Z6815,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3534,(R Z7735 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4946 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),Z5592,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2669,Z6898,Z2669,Z2669⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4064,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1076,(R Z5136 u84 84),Z1076,Z1076⟩,⟨(R Z1897 u45 45),Z6054,(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u57 Z3022 57),(R Z7156 u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z333 71),Z4404,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1277 121),Z5305,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2171,Z6743,Z2171,Z2171⟩,⟨Z3375,Z7516,Z3375,Z3375⟩⟩,⟨⟨Z555,(R (R (R Z4797 u26 26) u76 76) u90 90),Z555,Z555⟩,⟨Z1569,(R (R Z5411 u26 26) u90 90),Z1569,Z1569⟩,⟨Z2507,(R Z6840 u28 28),Z2507,Z2507⟩,⟨Z3610,(R Z7759 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z840 65),Z4997,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R Z5662 u102 102),Z1753,Z1753⟩,⟨Z2743,Z6955,Z2743,Z2743⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3862,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5057 u26 26) u84 84) u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5707,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2857 120),Z7040,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4188 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1121,(R (R Z5183 u84 84) u117 117),Z1121,Z1121⟩,⟨(R u7 Z1990 7),(R Z6538 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3119 u116 116) u128 128),Z7227,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4584,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R (R (R Z5336 u26 26) u90 90) u117 117),Z1388,Z1388⟩,⟨Z2250,Z6767,Z2250,Z2250⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z657,(R (R Z4864 u76 76) u117 117),Z657,Z657⟩,⟨Z1603,Z5468,Z1603,Z1603⟩,⟨(R Z2608 u116 116),Z6863,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3661,Z7824,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3886,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R (R Z5082 u26 26) u84 84) u90 90),Z969,Z969⟩,⟨Z1831,(R Z5759 u107 107),Z1831,Z1831⟩,⟨(R u57 Z2939 57),Z7096,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z294,(R (R Z4264 u26 26) u90 90),Z294,Z294⟩,⟨(R u7 Z1148 7),(R (R Z5206 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,Z6650,Z2030,Z2030⟩,⟨(R Z3233 u64 64),Z7274,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z462,(R Z4720 u117 117),Z462,Z462⟩,⟨(R Z1469 u30 30),(R (R Z5358 u26 26) u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u109 Z2336 109),Z6802,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3506,Z7659,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z719 7),(R Z4920 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u80 Z1649 80),(R Z5537 u102 102),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2655,Z6885,Z2655,Z2655⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4014 u76 76) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1030,(R Z5113 u84 84),Z1030,Z1030⟩,⟨Z1855,Z5868,Z1855,Z1855⟩,⟨(R u121 Z2963 121),(R Z7130 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4316,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R (R Z5264 u102 102) u117 117),Z1203,Z1203⟩,⟨(R u121 Z2117 121),Z6728,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3328,Z7492,Z3328,Z3328⟩⟩,⟨⟨Z515,(R (R Z4775 u76 76) u107 107),Z515,Z515⟩,⟨(R u126 Z1536 126),(R (R Z5381 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u112 (R u109 Z2429 109) 112),(R Z6819 u28 28),(R u112 (R u109 Z2429 109) 112),(R u112 (R u109 Z2429 109) 112)⟩,⟨Z3550,(R Z7740 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u112 (R u80 Z794 80) 112),(R (R Z4951 u26 26) u90 90),(R u112 (R u80 Z794 80) 112),(R u112 (R u80 Z794 80) 112)⟩,⟨Z1723,(R Z5608 u107 107),Z1723,Z1723⟩,⟨Z2676,Z6904,Z2676,Z2676⟩,Z3763⟩⟩,⟨⟨⟨Z141,(R Z4124 u84 84),Z141,Z141⟩,⟨Z1088,(R (R Z5142 u84 84) u102 102),Z1088,Z1088⟩,⟨Z1929,Z6082,Z1929,Z1929⟩,⟨(R u57 Z3032 57),(R Z7170 u116 116),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4448,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1358,(R (R Z5315 u26 26) u90 90),Z1358,Z1358⟩,⟨(R Z2187 u110 110),Z6748,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3384,(R (R Z7529 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R (R Z572 u16 16) u28 28),(R Z4811 u76 76),(R (R Z572 u16 16) u28 28),(R (R Z572 u16 16) u28 28)⟩,⟨Z1580,Z5419,Z1580,Z1580⟩,⟨(R u121 Z2535 121),(R Z6844 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3615,(R Z7767 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u65 Z849 65),(R Z5002 u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u102 102),(R Z5668 u117 117),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2780 62),(R Z6969 u116 116),(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z926,(R (R Z5062 u84 84) u102 102),Z926,Z926⟩,⟨Z1819,(R (R Z5713 u102 102) u117 117),Z1819,Z1819⟩,⟨Z2868,Z7044,Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4216,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z5189 u84 84) u117 117),Z1126,Z1126⟩,⟨(R u7 Z1996 7),(R Z6550 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7250 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4608 u107 107) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,(R (R (R Z5341 u26 26) u90 90) u102 102),Z1392,Z1392⟩,⟨Z2257,Z6771,Z2257,Z2257⟩,⟨Z3449,Z7612,Z3449,Z3449⟩⟩,⟨⟨(R Z677 u30 30),(R Z4889 u76 76),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5494,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6867 u116 116),Z2613,Z2613⟩,⟨Z3668,(R Z7830 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z3980 u76 76) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z976,(R (R (R Z5087 u26 26) u84 84) u90 90),Z976,Z976⟩,⟨Z1835,Z5788,Z1835,Z1835⟩,⟨(R u57 Z2945 57),(R Z7105 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1163 71),Z5223,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6714,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨Z3257,Z7283,Z3257,Z3257⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4742 u76 76) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1475,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1475,Z1475⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6807,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3517,(R Z7696 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),Z4927,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),(R Z5573 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2659,Z6890,Z2659,Z2659⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4036 u76 76) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1044,(R Z5122 u84 84),Z1044,Z1044⟩,⟨(R Z1865 u116 116),Z5998,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7141,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z325 71),Z4352,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1217 120),(R Z5273 u117 117),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2136,Z6735,Z2136,Z2136⟩,⟨Z3351,Z7501,Z3351,Z3351⟩⟩,⟨⟨Z531,(R (R (R Z4786 u26 26) u76 76) u90 90),Z531,Z531⟩,⟨(R Z1547 u90 90),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u112 Z2437 112),Z6823,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3575,(R Z7744 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u112 (R u80 Z804 80) 112),Z4964,(R u112 (R u80 Z804 80) 112),(R u112 (R u80 Z804 80) 112)⟩,⟨Z1734,Z5642,Z1734,Z1734⟩,⟨Z2686,Z6909,Z2686,Z2686⟩,Z3780⟩⟩,⟨⟨⟨Z161,(R Z4136 u84 84),Z161,Z161⟩,⟨Z1103,(R Z5151 u84 84),Z1103,Z1103⟩,⟨Z1937,Z6114,Z1937,Z1937⟩,⟨(R u121 Z3046 121),Z7203,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4478 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1369,(R (R Z5321 u26 26) u90 90),Z1369,Z1369⟩,⟨Z2198,Z6753,Z2198,Z2198⟩,⟨Z3390,(R Z7566 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z623 u45 45),(R (R Z4829 u76 76) u107 107),(R Z623 u45 45),(R Z623 u45 45)⟩,⟨Z1588,Z5437,Z1588,Z1588⟩,⟨(R u121 Z2548 121),Z6848,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7780 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z856 65),(R Z5011 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u102 102),(R Z5675 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2792 62),Z6988,(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3833,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z885 u26 26),Z5020,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1789,(R Z5694 u117 117),Z1789,Z1789⟩,⟨Z2836,(R Z6995 u28 28),Z2836,Z2836⟩⟩,⟨⟨Z166,(R Z4168 u84 84),Z166,Z166⟩,⟨Z1109,(R (R Z5160 u84 84) u107 107),Z1109,Z1109⟩,⟨Z1949,(R Z6254 u28 28),Z1949,Z1949⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),Z4510,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1376,(R (R Z5327 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2210,Z6758,Z2210,Z2210⟩,⟨Z3424,(R Z7586 u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u109 Z632 109),(R Z4843 u76 76),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1594,Z5448,Z1594,Z1594⟩,⟨Z2576,Z6855,Z2576,Z2576⟩,⟨Z3644,Z7808,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3877,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R (R Z5073 u26 26) u84 84) u90 90),Z943,Z943⟩,⟨Z1824,(R Z5738 u102 102),Z1824,Z1824⟩,⟨(R u120 Z2920 120),Z7084,(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z261,Z4248,Z261,Z261⟩,⟨(R u7 Z1135 7),(R (R Z5196 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2013 71),Z6602,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3204 126),Z7258,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4688,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u112 Z2279 112),Z6793,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3491,(R Z7628 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z684,(R Z4909 u84 84),Z684,Z684⟩,⟨(R u80 Z1635 80),Z5515,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨Z2632,Z6874,Z2632,Z2632⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z3992 u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z986,(R Z5100 u84 84),Z986,Z986⟩,⟨Z1842,(R Z5810 u107 107),Z1842,Z1842⟩,⟨(R u121 Z2952 121),(R Z7118 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4295 u26 26) u90 90),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R Z5249 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u112 Z2074 112),Z6720,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R Z3263 u125 125),(R Z7322 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4762 u76 76) u84 84),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1495 u125 125),(R (R (R Z5371 u26 26) u90 90) u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2368 62),Z6812,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3525,(R Z7716 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4941 u26 26) u90 90) u102 102),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5587 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2664 u116 116),Z6895,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4052 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1073 u117 117),(R Z5132 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1871,Z6029,Z1871,Z1871⟩,⟨(R u57 Z3019 57),Z7153,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4384,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1248 57),(R Z5299 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2162,Z6740,Z2162,Z2162⟩,⟨Z3359,(R Z7512 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z4793 u26 26) u76 76) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1563,(R (R Z5407 u26 26) u90 90),Z1563,Z1563⟩,⟨(R u112 (R u80 Z2489 80) 112),Z6835,(R u112 (R u80 Z2489 80) 112),(R u112 (R u80 Z2489 80) 112)⟩,⟨Z3594,(R Z7753 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z823 1),(R Z4991 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1741,(R Z5658 u102 102),Z1741,Z1741⟩,⟨Z2735,Z6948,Z2735,Z2735⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3859,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z911 u84 84) u90 90),Z5042,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1803,Z5700,Z1803,Z1803⟩,⟨(R Z2850 u56 56),Z7001,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4182 u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1116,(R (R Z5179 u84 84) u117 117),Z1116,Z1116⟩,⟨(R u7 Z1984 7),Z6446,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3097 u28 28) u64 64),Z7222,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4548 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1384,(R (R (R Z5331 u26 26) u90 90) u107 107),Z1384,Z1384⟩,⟨Z2244,(R Z6762 u116 116),Z2244,Z2244⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u109 Z644 109),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1600,(R Z5458 u102 102),Z1600,Z1600⟩,⟨Z2586,Z6859,Z2586,Z2586⟩,⟨Z3651,(R Z7821 u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1828,(R (R Z5749 u102 102) u117 117),Z1828,Z1828⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z7090,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z268,(R (R Z4258 u26 26) u90 90),Z268,Z268⟩,⟨(R u7 Z1143 7),(R (R Z5202 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),Z6634,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3211,Z7266,Z3211,Z3211⟩⟩,⟨⟨Z440,Z4704,Z440,Z440⟩,⟨Z1447,(R (R Z5353 u26 26) u90 90),Z1447,Z1447⟩,⟨(R (R Z2292 u76 76) u107 107),Z6797,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3501,(R (R Z7650 u28 28) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z703 u110 110),(R Z4915 u84 84),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1643,Z5526,Z1643,Z1643⟩,⟨Z2637,(R Z6879 u116 116),Z2637,Z2637⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4006 u76 76) u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z995 u28 28),(R Z5109 u84 84),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z1849,Z5856,Z1849,Z1849⟩,⟨(R u121 Z2957 121),(R Z7126 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4306 u26 26) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5258 u102 102),Z1182,Z1182⟩,⟨(R u57 Z2086 57),Z6724,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3322,Z7489,Z3322,Z3322⟩⟩,⟨⟨Z500,(R (R (R Z4768 u26 26) u76 76) u90 90),Z500,Z500⟩,⟨(R Z1499 u125 125),(R (R Z5377 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z6816 u116 116),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4947 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),Z5596,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R Z6899 u116 116),Z2670,Z2670⟩,Z3755⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4068,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1077,(R Z5137 u84 84),Z1077,Z1077⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z6062 u28 28),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u57 Z3029 57),Z7158,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z334,(R Z4408 u117 117),Z334,Z334⟩,⟨(R u121 Z1279 121),(R Z5308 u117 117),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2177,Z6744,Z2177,Z2177⟩,⟨Z3376,Z7518,Z3376,Z3376⟩⟩,⟨⟨Z561,(R (R (R Z4798 u26 26) u76 76) u90 90),Z561,Z561⟩,⟨Z1574,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1574,Z1574⟩,⟨(R u57 Z2509 57),(R Z6841 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R (R Z7761 u28 28) u116 116),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z843 65),(R Z4998 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R Z5663 u107 107),Z1754,Z1754⟩,⟨Z2744,(R Z6957 u116 116),Z2744,Z2744⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3863,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z915 u90 90),(R Z5058 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1816 u107 107),(R (R Z5708 u102 102) u107 107),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2858 120),Z7041,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4192 u26 26) u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R Z5185 u84 84),Z1123,Z1123⟩,⟨(R u7 Z1992 7),(R Z6542 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3120 u128 128),(R Z7228 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),Z4588,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5338 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2251,Z6768,Z2251,Z2251⟩,⟨Z3445,(R (R Z7595 u28 28) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z661,(R Z4866 u76 76),Z661,Z661⟩,⟨Z1604,Z5471,Z1604,Z1604⟩,⟨(R Z2610 u116 116),Z6864,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3663,(R Z7825 u116 116),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3895 u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z971,(R (R (R Z5083 u26 26) u84 84) u90 90),Z971,Z971⟩,⟨Z1832,(R Z5760 u107 107),Z1832,Z1832⟩,⟨(R u57 Z2940 57),(R Z7097 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4266 u26 26) u90 90),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1149 7),(R (R Z5207 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2043,(R Z6682 u116 116),Z2043,Z2043⟩,⟨(R Z3234 u64 64),(R Z7276 u116 116),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z464 u26 26),(R (R (R Z4735 u26 26) u76 76) u90 90),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨(R Z1470 u30 30),(R (R (R Z5359 u26 26) u90 90) u117 117),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u109 Z2339 109),Z6803,(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3508,(R Z7671 u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4921 u26 26) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),(R (R Z5538 u102 102) u117 117),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2656,Z6887,Z2656,Z2656⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4016 u76 76) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1032,(R Z5114 u84 84),Z1032,Z1032⟩,⟨Z1857,(R Z5871 u117 117),Z1857,Z1857⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7132 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z4322,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1205 u56 56),(R Z5267 u102 102),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 Z2119 121),(R Z6729 u116 116),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3337,Z7494,Z3337,Z3337⟩⟩,⟨⟨Z517,(R Z4779 u76 76),Z517,Z517⟩,⟨(R u126 Z1541 126),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u112 (R u109 Z2430 109) 112),Z6820,(R u112 (R u109 Z2430 109) 112),(R u112 (R u109 Z2430 109) 112)⟩,⟨Z3551,(R Z7741 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z798 80),(R Z4955 u102 102),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1724,Z5615,Z1724,Z1724⟩,⟨Z2680,Z6905,Z2680,Z2680⟩,Z3775⟩⟩,⟨⟨⟨Z156,(R (R (R Z4126 u26 26) u84 84) u90 90),Z156,Z156⟩,⟨(R Z1098 u30 30),(R (R Z5143 u84 84) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1931,Z6087,Z1931,Z1931⟩,⟨(R u57 Z3033 57),Z7179,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z340 7),Z4452,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5316 u26 26) u90 90) u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2188 u110 110),Z6750,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3385,(R Z7530 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z599,(R Z4821 u76 76),Z599,Z599⟩,⟨Z1583,Z5425,Z1583,Z1583⟩,⟨(R u121 Z2541 121),(R Z6845 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3616,(R (R Z7768 u28 28) u116 116),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z851 65),(R Z5006 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),Z5670,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 Z2781 62),(R Z6972 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3873,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z935,(R (R Z5064 u84 84) u107 107),Z935,Z935⟩,⟨Z1820,(R Z5715 u102 102),Z1820,Z1820⟩,⟨(R Z2877 u117 117),Z7045,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4220 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,(R Z5192 u84 84),Z1127,Z1127⟩,⟨(R u7 Z1997 7),(R Z6554 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7252 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4614 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,(R (R Z5342 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2258,Z6772,Z2258,Z2258⟩,⟨Z3454,Z7613,Z3454,Z3454⟩⟩,⟨⟨(R (R Z678 u16 16) u30 30),(R Z4893 u76 76),(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5495 u117 117),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6868,Z2619,Z2619⟩,⟨Z3670,(R Z7832 u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3984 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z977,(R Z5088 u84 84),Z977,Z977⟩,⟨Z1836,(R Z5802 u107 107),Z1836,Z1836⟩,⟨(R u57 Z2947 57),Z7107,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4279 u26 26) u90 90) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1165 71),(R Z5226 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u112 Z2061 112),Z6715,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7285 u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4751 u76 76) u84 84),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1484,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1484,Z1484⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),(R Z6808 u28 28),(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩,⟨Z3519,Z7705,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z4937 u26 26) u90 90),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u1 Z1672 1),Z5576,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2660 u116 116),(R Z6891 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4042 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5126 u84 84),Z1046,Z1046⟩,⟨(R Z1867 u116 116),Z6002,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7145,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4356 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),Z5275,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2151,Z6736,Z2151,Z2151⟩,⟨Z3352,(R Z7502 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R (R (R Z4787 u26 26) u76 76) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1553,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1553,Z1553⟩,⟨(R u109 Z2441 109),Z6826,(R u109 Z2441 109),(R u109 Z2441 109)⟩,⟨Z3579,(R (R Z7746 u28 28) u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),Z4973,(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1735,Z5652,Z1735,Z1735⟩,⟨(R Z2687 u56 56),Z6911,(R Z2687 u56 56),(R Z2687 u56 56)⟩,Z3782⟩⟩,⟨⟨⟨Z162,(R Z4140 u84 84),Z162,Z162⟩,⟨Z1104,(R Z5152 u84 84),Z1104,Z1104⟩,⟨Z1939,(R Z6130 u28 28),Z1939,Z1939⟩,⟨(R u121 Z3048 121),Z7204,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4480 u107 107),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1370,(R (R Z5322 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2200,(R Z6754 u28 28),Z2200,Z2200⟩,⟨Z3412,(R Z7568 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R Z625 u45 45),(R Z4836 u76 76),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1589,Z5441,Z1589,Z1589⟩,⟨(R Z2556 u117 117),Z6849,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,Z7798,Z3633,Z3633⟩⟩,⟨⟨Z859,Z5015,Z859,Z859⟩,⟨Z1765,(R (R Z5676 u107 107) u117 117),Z1765,Z1765⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6990 u116 116),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,Z3823⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33711 ok33711)
