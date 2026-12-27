import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s31650 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112159246352395) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 981879284820557868) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130305886871749) (lf 101164197519368) (lf 130305886871749) (lf 130305886871749)) (node (lf 1144045712428351662) (lf 1044943975268007958) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1155085) (lf 9060679776) (lf 1155085) (lf 1155085)) (node (lf 35737416622125) (lf 125351037239348) (lf 35737416622125) (lf 35737416622125)) (node (lf 12544308438262509879316) (lf 5903624711100845686792) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 14093884496544902529118) (lf 1044939578160955428) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 46732801187861) (lf 85768350105628) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575583) (lf 918839885153534016) (lf 12953575583) (lf 12953575583)) (node (lf 14967070927) (lf 7674737322161552801800) (lf 14967070927) (lf 14967070927)) (node (lf 3490077) (lf 7453376422963449479230) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 139646433132584) (lf 6375596059) (lf 6375596059)) (node (lf 125907840311429) (lf 1026940568519524436) (lf 125907840311429) (lf 125907840311429)) (node (lf 127008828350631) (lf 6493947549655459119124) (lf 127008828350631) (lf 127008828350631)) (lf 3342673))) (node (node (node (lf 1335431) (lf 94561490010123) (lf 1335431) (lf 1335431)) (node (lf 1333088032240467976) (lf 139649520484396) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 5436465227) (lf 134705744887830) (lf 5436465227) (lf 5436465227)) (node (lf 2007267) (lf 936849887898239002) (lf 2007267) (lf 2007267))) (node (node (lf 918828891648401540) (lf 819740897712603164) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 3691405347) (lf 8412580088802280210486) (lf 3691405347) (lf 3691405347)) (node (lf 16577716375) (lf 8191029983444245594120) (lf 16577716375) (lf 16577716375)) (node (lf 17249067201) (lf 909828290939273254) (lf 17249067201) (lf 17249067201))) (node (node (lf 1237141) (lf 94561490010152) (lf 1237141) (lf 1237141)) (node (lf 175926222913568) (lf 981896874993221704) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181475939) (lf 6493920523659648335884) (lf 7181475939) (lf 7181475939)) (lf 3522861)) (node (node (lf 35736342749213) (lf 128650914381864) (lf 35736342749213) (lf 35736342749213)) (node (lf 15503843527) (lf 15704342612) (lf 15503843527) (lf 15503843527)) (node (lf 59930565173323) (lf 8781397857995132813332) (lf 59930565173323) (lf 59930565173323)) (lf 3342687))) (node (node (node (lf 4630814725) (lf 425995) (lf 4630814725) (lf 4630814725)) (node (lf 1351139265060642852) (lf 12885426228) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 16040714443) (lf 134702926594110) (lf 16040714443) (lf 16040714443)) (node (lf 8523817079) (lf 7674638256163890004000) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 819740897712701468) (lf 1695903) (lf 1695903)) (node (lf 11437512780695877238806) (lf 981884780365381686) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 120410684874907) (lf 7674566185375712411656) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 999900284157935664) (lf 3178761) (lf 3178761))) (node (node (lf 10404368998033136959498) (lf 119852807651368) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 983112) (lf 5033730115) (lf 5033730115)) (node (lf 59930162274341) (lf 6125039685380314759180) (lf 59930162274341) (lf 59930162274341)) (lf 3309887)) (node (node (lf 11208532131) (lf 819749695819005996) (lf 11208532131) (lf 11208532131)) (node (lf 120410416455883) (lf 1053962167626055770) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315693645) (lf 8781541973183208931348) (lf 7315693645) (lf 7315693645)) (lf 3457387))) (node (node (node (lf 581639) (lf 1053954470104891403) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 1144026463994478644) (lf 7449485359) (lf 7449485359)) (node (lf 14027423888) (lf 134705745363024) (lf 14027423888) (lf 14027423888)) (node (lf 1040507) (lf 8781541979780278698016) (lf 1040507) (lf 1040507))) (node (node (lf 1812111379) (lf 105563585773596) (lf 1812111379) (lf 1812111379)) (node (lf 1564851) (lf 100063611977782) (lf 1564851) (lf 1564851)) (node (lf 6241755165) (lf 7231916385199915925512) (lf 6241755165) (lf 6241755165)) (node (lf 3326223) (lf 936856486981271620) (lf 3326223) (lf 3326223))) (node (node (lf 10478164980977407000588) (lf 5637734440) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1613893) (lf 1053954470105055308) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 891813890684928012) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3293511)) (node (node (lf 55528894275589) (lf 8412634126500250615852) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388921869) (lf 126459138850916) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438291503) (lf 7010555464011580047382) (lf 69826438291503) (lf 69826438291503)) (lf 3506553)))) (node (node (node (node (lf 155659) (lf 85770967351324) (lf 155659) (lf 155659)) (node (lf 127005875298467) (lf 11543511084) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301381) (lf 134705744773128) (lf 121510062301381) (lf 121510062301381)) (node (lf 1007735) (lf 1044949472826228758) (lf 1007735) (lf 1007735))) (node (node (lf 9887797121270128132100) (lf 1053967664244621323) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369121227842879528) (lf 1053967664244621364) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 1827027) (lf 7010429355525432049672) (lf 1827027) (lf 1827027)) (node (lf 141304358887647) (lf 8191246171619522560036) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10537312403) (lf 981870487116922908) (lf 10537312403) (lf 10537312403)) (node (lf 140200686117023) (lf 105561170018368) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202699612319) (lf 7674755336560062316552) (lf 140202699612319) (lf 140202699612319)) (node (lf 3244321) (lf 1044943978355015748) (lf 3244321) (lf 3244321))) (node (node (lf 10805829787) (lf 1144034160575987752) (lf 10805829787) (lf 10805829787)) (node (lf 125357547602052) (lf 1144034160575987796) (lf 125357547602052) (lf 125357547602052)) (node (lf 135805189808295) (lf 6125039689778361270292) (lf 135805189808295) (lf 135805189808295)) (lf 3473749))) (node (node (node (lf 1597603) (lf 981879282806915083) (lf 1597603) (lf 1597603)) (node (lf 15772000419) (lf 100061195714612) (lf 15772000419) (lf 15772000419)) (node (lf 5302214727) (lf 134705744969760) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 7674728324857902694426) (lf 2023635) (lf 2023635))) (node (node (lf 385055) (lf 85768349745180) (lf 385055) (lf 385055)) (node (lf 1466531) (lf 1053942375476953142) (lf 1466531) (lf 1466531)) (node (lf 51133398212635) (lf 828747002958528520) (lf 51133398212635) (lf 51133398212635)) (node (lf 3195139) (lf 1071957877524906022) (lf 3195139) (lf 3195139))) (node (node (lf 1515671) (lf 94563637493800) (lf 1515671) (lf 1515671)) (node (lf 141300197744817) (lf 128649974677576) (lf 141300197744817) (lf 141300197744817)) (node (lf 7181459523) (lf 7305577262904345001996) (lf 7181459523) (lf 7181459523)) (lf 3375413)) (node (node (lf 1297089471455674396) (lf 864785690750517292) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 44535120453641) (lf 17046683732) (lf 44535120453641) (lf 44535120453641)) (node (lf 13355992207901063921738) (lf 7674638249566820237332) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3490145))) (node (node (node (lf 13221568645) (lf 100064618610742) (lf 13221568645) (lf 13221568645)) (node (lf 11879686285) (lf 119852807815220) (lf 11879686285) (lf 11879686285)) (node (lf 1712209) (lf 134704134553680) (lf 1712209) (lf 1712209)) (node (lf 8523800631) (lf 127555698163744) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805715085) (lf 85768349843484) (lf 10805715085) (lf 10805715085)) (node (lf 101717107859607) (lf 1053942375477051446) (lf 101717107859607) (lf 101717107859607)) (node (lf 990912328639266970) (lf 828752500516749320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 7674728336952530599984) (lf 3293449) (lf 3293449))) (node (node (lf 14698127515) (lf 8053489704) (lf 14698127515) (lf 14698127515)) (node (lf 5570617411) (lf 112156629172300) (lf 5570617411) (lf 5570617411)) (node (lf 107598678076771388835266596) (lf 7674566187574735667212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3440961)) (node (node (lf 1368227) (lf 100067101294636) (lf 1368227) (lf 1368227)) (node (lf 129207314784459) (lf 1144034160576233562) (lf 129207314784459) (lf 129207314784459)) (node (lf 15906726093) (lf 828747003898052630) (lf 15906726093) (lf 15906726093)) (lf 3309935))) (node (node (node (lf 1630343) (lf 688139) (lf 1630343) (lf 1630343)) (node (lf 1450159) (lf 126450682986548) (lf 1450159) (lf 1450159)) (node (lf 5704933395) (lf 134706148212846) (lf 5704933395) (lf 5704933395)) (node (lf 1007709) (lf 828753601907441700) (lf 1007709) (lf 1007709))) (node (node (lf 10134659219) (lf 1053928081825792028) (lf 10134659219) (lf 10134659219)) (node (lf 12752142490) (lf 9371972910223507357750) (lf 12752142490) (lf 12752142490)) (node (lf 121510666272924) (lf 855785093397463048) (lf 121510666272924) (lf 121510666272924)) (node (lf 3211543) (lf 936857586492899398) (lf 3211543) (lf 3211543))) (node (node (lf 720662262378037388) (lf 981896874993221672) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 55531042021443) (lf 8634103159368411021388) (lf 55531042021443) (lf 55531042021443)) (node (lf 13208400242012121219110) (lf 7305793435686459179020) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3195211)) (node (node (lf 94569074278532) (lf 9371864818334892130348) (lf 94569074278532) (lf 94569074278532)) (node (lf 59928551710733) (lf 15301804132) (lf 59928551710733) (lf 59928551710733)) (node (lf 13503584176538181550126) (lf 891813891356016662) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3375485)))) (node (node (node (node (lf 548883) (lf 85770967646236) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 125355869110316) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 134705744805900) (lf 130305886822541) (lf 130305886822541)) (node (lf 1007715) (lf 7231844337501482516506) (lf 1007715) (lf 1007715))) (node (node (lf 112710479126669) (lf 15704342539) (lf 112710479126669) (lf 112710479126669)) (node (lf 864788446912544912) (lf 15435874356) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 2023647) (lf 7674512142180183867400) (lf 2023647) (lf 2023647)) (node (lf 140204310388927) (lf 1071984265669754916) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1252017190627065862) (lf 10469769244) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 17114325151) (lf 12885688384) (lf 17114325151) (lf 17114325151)) (node (lf 53332690051105) (lf 8781587002582412951560) (lf 53332690051105) (lf 53332690051105)) (node (lf 3162407) (lf 1044957172494745668) (lf 3162407) (lf 3162407))) (node (node (lf 10671579287) (lf 8053850152) (lf 10671579287) (lf 10671579287)) (node (lf 56629748359235) (lf 8053850196) (lf 56629748359235) (lf 56629748359235)) (node (lf 9076870067985174806694) (lf 7674566191972782178324) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3391835))) (node (node (node (lf 1409359877) (lf 11543085067) (lf 1409359877) (lf 1409359877)) (node (lf 1925283) (lf 1035927976698888244) (lf 1925283) (lf 1925283)) (node (lf 7449731143) (lf 101166210785318) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 7674584212968361459744) (lf 1728691) (lf 1728691))) (node (node (lf 1187975) (lf 774704901304713244) (lf 1187975) (lf 1187975)) (node (lf 11363716796102272647188) (lf 918834385179476022) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 104576584825608357357961242) (lf 6051252706886319079432) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3318163) (lf 7453376409769309945894) (lf 3318163) (lf 3318163))) (node (node (lf 1515669) (lf 1053936877918584872) (lf 1515669) (lf 1515669)) (node (lf 141300197630113) (lf 14630469704) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789635) (lf 1044916486805815308) (lf 15369789635) (lf 15369789635)) (lf 3506485)) (node (node (lf 12953329823) (lf 94564442865708) (lf 12953329823) (lf 12953329823)) (node (lf 50033081294923) (lf 14630518874) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040943843) (lf 127555698065428) (lf 16040943843) (lf 16040943843)) (lf 3424613))) (node (node (node (lf 11074183301) (lf 9060384840) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 8053653556) (lf 97318390243469) (lf 97318390243469)) (node (lf 1513254010252525640) (lf 134705745215550) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17114783927) (lf 7305793446681575456800) (lf 17114783927) (lf 17114783927))) (node (node (lf 11879456905) (lf 7527091322972686172188) (lf 11879456905) (lf 11879456905)) (node (lf 7010591510958326464662) (lf 981884780768084022) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6241869909) (lf 828753600028393480) (lf 6241869909) (lf 6241869909)) (node (lf 3244301) (lf 1044949474571059248) (lf 3244301) (lf 3244301))) (node (node (lf 1286173) (lf 1053942375476805672) (lf 1286173) (lf 1286173)) (node (lf 14161584323) (lf 112158239785036) (lf 14161584323) (lf 14161584323)) (node (lf 125909316706469) (lf 1044925282898968588) (lf 125909316706469) (lf 125909316706469)) (lf 3178821)) (node (node (lf 1859747) (lf 864785692898099244) (lf 1859747) (lf 1859747)) (node (lf 981897982156300482) (lf 1144039658134208608) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 15906480301) (lf 7674566193072293806102) (lf 15906480301) (lf 15906480301)) (lf 3391859))) (node (node (node (lf 9740205152082650513412) (lf 119854821228551) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1433767) (lf 139646433132596) (lf 1433767) (lf 1433767)) (node (lf 1728707) (lf 6124949611188743929864) (lf 1728707) (lf 1728707)) (node (lf 2105581) (lf 828759099465662500) (lf 2105581) (lf 2105581))) (node (node (lf 10403111059) (lf 8043699236229295472668) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 9371999931821271629878) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690034719) (lf 936849886690279432) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326231) (lf 936859785516154954) (lf 3326231) (lf 3326231))) (node (node (lf 990879889489035404) (lf 13690830888) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 46734143692805) (lf 126457528238156) (lf 46734143692805) (lf 46734143692805)) (node (lf 135805726957799) (lf 1044943974596919308) (lf 135805726957799) (lf 135805726957799)) (lf 3391821)) (node (node (lf 1026915284114751620) (lf 1035922479140995116) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 15436021862) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 140203773485263) (lf 1071957876451164182) (lf 140203773485263) (lf 140203773485263)) (lf 3473789)))) (node (node (node (node (lf 1204357) (lf 9060384808) (lf 1204357) (lf 1204357)) (node (lf 22542605918217) (lf 128654404042796) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132620) (lf 127553281941524) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811059) (lf 7305658335394219212826) (lf 811059) (lf 811059))) (node (node (lf 112711552835717) (lf 17046757502) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995944592) (lf 1144042956669141044) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023575) (lf 828744803935240200) (lf 2023575) (lf 2023575)) (node (lf 1153061708850118846) (lf 1044931881713664038) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 12282224791) (lf 128653330300956) (lf 12282224791) (lf 12282224791)) (node (lf 35738356162593) (lf 128655746220096) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 5682263784414951669772) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457321) (lf 1044957173300052048) (lf 3457321) (lf 3457321))) (node (node (lf 14966579351) (lf 1144039658134208552) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106405347334) (lf 125352379449428) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1908966) (lf 1044925283435839508) (lf 1908966) (lf 1908966)) (lf 3162463))) (node (node (node (lf 2483134469) (lf 128649974415367) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416805) (lf 1144014369366392884) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966989007) (lf 134705745018918) (lf 14966989007) (lf 14966989007)) (node (lf 958549) (lf 7674593220167616217120) (lf 958549) (lf 958549))) (node (node (lf 1302663) (lf 8412490002516081475612) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 8633995060882726027318) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510733439131) (lf 7010483398720960593928) (lf 121510733439131) (lf 121510733439131)) (node (lf 3449251) (lf 1071984265803972646) (lf 3449251) (lf 3449251))) (node (node (lf 828750302433935496) (lf 100059182432296) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1153027620231053472) (lf 15301640264) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15504007331) (lf 6125012663782550487052) (lf 15504007331) (lf 15504007331)) (lf 3522871)) (node (node (lf 12953329809) (lf 94566053478444) (lf 12953329809) (lf 12953329809)) (node (lf 99739700883462732043010058) (lf 125358956118106) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1941613) (lf 8781532965983954173972) (lf 1941613) (lf 1941613)) (lf 3457383))) (node (node (node (lf 1105927) (lf 8053653515) (lf 1105927) (lf 1105927)) (node (lf 1062946280693858444) (lf 1026932871938015284) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912791199888) (lf 127556503167044) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161204) (lf 7453376406470775062560) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 14027202705) (lf 8412535038512355262492) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651826838) (lf 981884782378696758) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510321741) (lf 7453232278088559411208) (lf 6510321741) (lf 6510321741)) (node (lf 3211535) (lf 936853188446388286) (lf 3211535) (lf 3211535))) (node (node (lf 18143888187405) (lf 105559559241768) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235342531) (lf 8634058123372137234508) (lf 15235342531) (lf 15235342531)) (node (lf 9003074085041039229124) (lf 7010555458514021908492) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3162439)) (node (node (lf 29140078370853) (lf 11543314476) (lf 29140078370853) (lf 29140078370853)) (node (lf 1053962173398212802) (lf 1144042956669141088) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 61030076833839) (lf 1044925283570057238) (lf 61030076833839) (lf 61030076833839)) (lf 3408249))) (node (node (node (lf 79174032212100) (lf 128651921014880) (lf 79174032212100) (lf 79174032212100)) (node (lf 16040452263) (lf 1053962166686400564) (lf 16040452263) (lf 16040452263)) (node (lf 51132995625029) (lf 7305541231908302716936) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941725) (lf 891813892295540772) (lf 1941725) (lf 1941725))) (node (node (lf 1220629) (lf 112160655638556) (lf 1220629) (lf 1220629)) (node (lf 96114251527134608588390430) (lf 12885491776) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825364451359) (lf 7231979435594699227144) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277083) (lf 127558248497246) (lf 3277083) (lf 3277083))) (node (node (lf 4228128799) (lf 126450682986536) (lf 4228128799) (lf 4228128799)) (node (lf 97926681079912863791333380) (lf 13691191372) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 7305586274501646270484) (lf 135805324288167) (lf 135805324288167)) (lf 3211601)) (node (node (lf 56628003282983) (lf 981879283209945132) (lf 56628003282983) (lf 56628003282983)) (node (lf 114912724082885) (lf 1144042956669255786) (lf 114912724082885) (lf 114912724082885)) (node (lf 1144045712696983758) (lf 7674728322658879438870) (lf 1144045712696983758) (lf 1144045712696983758)) (lf 3383707))))) (node (node (node (node (node (lf 155653) (lf 9060483083) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 9371927868729675431980) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 112713566560397) (lf 134702523547656) (lf 112713566560397) (lf 112713566560397)) (node (lf 9372022478413690945710) (lf 8781541974282720559126) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 42334217805837) (lf 8053850123) (lf 42334217805837) (lf 42334217805837)) (node (lf 35737416622121) (lf 786484) (lf 35737416622121) (lf 35737416622121)) (node (lf 12544308434414017740820) (lf 6124985639985762959368) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 7305793448880598712356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 46732801122309) (lf 1026906483659014172) (lf 46732801122309) (lf 46732801122309)) (node (lf 17114341567) (lf 981890277923520576) (lf 17114341567) (lf 17114341567)) (node (lf 17114587355) (lf 8191246156226359771144) (lf 17114587355) (lf 17114587355)) (node (lf 3522845) (lf 7674737351848366751806) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 119853210615848) (lf 4228112407) (lf 4228112407)) (node (lf 125358017388738) (lf 1053962166686400596) (lf 125358017388738) (lf 125358017388738)) (node (lf 135805726941383) (lf 7231817312605183361044) (lf 135805726941383) (lf 135805726941383)) (lf 3277139))) (node (node (node (lf 1597575) (lf 819749693805658123) (lf 1597575) (lf 1597575)) (node (lf 1333091880732491784) (lf 1144008871808794668) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 5436465223) (lf 1103490770692259866) (lf 5436465223) (lf 5436465223)) (node (lf 2007251) (lf 999900282681540634) (lf 2007251) (lf 2007251))) (node (node (lf 918828892453707908) (lf 918820090991149084) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1499315) (lf 105565330604086) (lf 1499315) (lf 1499315)) (node (lf 1108007568218308758) (lf 1044917586049024008) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 17249059008) (lf 936849888703545382) (lf 17249059008) (lf 17249059008))) (node (node (lf 12416458903) (lf 819749693805658152) (lf 12416458903) (lf 12416458903)) (node (lf 106115691389105) (lf 112156629106760) (lf 106115691389105) (lf 106115691389105)) (node (lf 6778806339) (lf 828743704692031500) (lf 6778806339) (lf 6778806339)) (lf 3178801)) (node (node (lf 53330676293663) (lf 983080) (lf 53330676293663) (lf 53330676293663)) (node (lf 1035941177349128326) (lf 128650914381908) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 61030076801099) (lf 7010555462912068419604) (lf 61030076801099) (lf 61030076801099)) (lf 3375457))) (node (node (node (lf 9463472261) (lf 100060390408199) (lf 9463472261) (lf 9463472261)) (node (lf 1351139264859242508) (lf 1144019866924613684) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 14966972615) (lf 134703329247300) (lf 14966972615) (lf 14966972615)) (node (lf 8121147495) (lf 882806692772347936) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695919) (lf 918820090991247388) (lf 1695919) (lf 1695919)) (node (lf 105015777091763) (lf 100062001266742) (lf 105015777091763) (lf 105015777091763)) (node (lf 999920078253867210) (lf 8191075019440519381000) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3211529) (lf 127555698294832) (lf 3211529) (lf 3211529))) (node (node (lf 10671595675) (lf 6442876968) (lf 10671595675) (lf 10671595675)) (node (lf 5570601027) (lf 17046683720) (lf 5570601027) (lf 5570601027)) (node (lf 13134604257418382426180) (lf 6493974566855176880140) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3350935)) (node (node (lf 1351843) (lf 819749696624312364) (lf 1351843) (lf 1351843)) (node (lf 129206509478091) (lf 9371999951612480929882) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315693613) (lf 7674755343157132083220) (lf 7315693613) (lf 7315693613)) (lf 3162479))) (node (node (node (lf 1122439) (lf 125351037141003) (lf 1122439) (lf 1122439)) (node (lf 4228243495) (lf 119852807913524) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 127557308473424) (lf 1728595) (lf 1728595)) (node (lf 1007723) (lf 7674755349754201849888) (lf 1007723) (lf 1007723))) (node (node (lf 5570207763) (lf 9371810766343270563868) (lf 5570207763) (lf 5570207763)) (node (lf 12819259547) (lf 1144014369366736950) (lf 12819259547) (lf 12819259547)) (node (lf 14832853197) (lf 7305703361494888349704) (lf 14832853197) (lf 14832853197)) (node (lf 3195157) (lf 127556503666756) (lf 3195157) (lf 3195157))) (node (node (lf 10478164982626875768844) (lf 125351037042728) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 42336097181763) (lf 13690994764) (lf 42336097181763) (lf 42336097181763)) (node (lf 1892455) (lf 909828289194442764) (lf 1892455) (lf 1892455)) (lf 3342663)) (node (node (lf 88255274378863047984037892) (lf 8633995055385167888428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 59928551710789) (lf 128658162139236) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538450182190) (lf 7305703369191469744150) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539321)))) (node (node (node (node (lf 286731) (lf 85768349646855) (lf 286731) (lf 286731)) (node (lf 127005875364007) (lf 94566053838892) (lf 127005875364007) (lf 127005875364007)) (node (lf 114912724033677) (lf 1103463281961631756) (lf 114912724033677) (lf 114912724033677)) (node (lf 974947) (lf 8781587010278994346006) (lf 974947) (lf 974947))) (node (node (lf 9887797121271134789642) (lf 15301640199) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 1369129474381430824) (lf 15301640244) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1728711) (lf 7231790284410349322248) (lf 1728711) (lf 1728711)) (node (lf 141304358887615) (lf 1044943976207532068) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10537312389) (lf 8634058096983858167836) (lf 10537312389) (lf 10537312389)) (node (lf 12819292319) (lf 1144019866924777536) (lf 12819292319) (lf 12819292319)) (node (lf 17114587343) (lf 1044946173351772168) (lf 17114587343) (lf 17114587343)) (node (lf 3277089) (lf 8781541999571487998020) (lf 3277089) (lf 3277089))) (node (node (lf 10805829783) (lf 125351037239336) (lf 10805829783) (lf 10805829783)) (node (lf 1026932878448541828) (lf 125351037239380) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 9076870068535266394310) (lf 6493974571253223391252) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3490133))) (node (node (node (lf 873787397950718084) (lf 1053936877918584839) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1925293) (lf 981884780365135924) (lf 1925293) (lf 1925293)) (node (lf 6375989323) (lf 134702523777060) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 7453376403172240179226) (lf 2023603) (lf 2023603))) (node (node (lf 647199) (lf 1026906483658653724) (lf 647199) (lf 647199)) (node (lf 1466515) (lf 12214403126) (lf 1466515) (lf 1466515)) (node (lf 52232909840411) (lf 7305604282303086018568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 7305766428382346068006) (lf 3227907) (lf 3227907))) (node (node (lf 1319061) (lf 981879282806915112) (lf 1319061) (lf 1319061)) (node (lf 141300197744801) (lf 688200) (lf 141300197744801) (lf 141300197744801)) (node (lf 7181459491) (lf 7453151215494289850380) (lf 7181459491) (lf 7181459491)) (lf 3391797)) (node (node (lf 1297089473536073758) (lf 918828887084269612) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 44535120437257) (lf 139646433427540) (lf 44535120437257) (lf 44535120437257)) (node (lf 13355992209000575549514) (lf 882806691967041556) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3514795))) (node (node (node (lf 10000375941) (lf 12214255627) (lf 10000375941) (lf 10000375941)) (node (lf 15906250925) (lf 6443040820) (lf 15906250925) (lf 15906250925)) (node (lf 53331750412361) (lf 134705074077790) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 7231979448788838760480) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879456909) (lf 1026906483658752028) (lf 11879456909) (lf 11879456909)) (node (lf 135802102669479) (lf 12214501430) (lf 135802102669479) (lf 135802102669479)) (node (lf 999919527894007962) (lf 7305649318299359805448) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 7453376415266868084784) (lf 3326217) (lf 3326217))) (node (node (lf 14698143899) (lf 139646432870440) (lf 14698143899) (lf 14698143899)) (node (lf 6644359235) (lf 1026932871938080844) (lf 6644359235) (lf 6644359235)) (node (lf 13134604257418382180388) (lf 8781370831999322030092) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3506497)) (node (node (lf 12013854883) (lf 819749698234925100) (lf 12013854883) (lf 12013854883)) (node (lf 129206509461699) (lf 1053967664244621408) (lf 129206509461699) (lf 129206509461699)) (node (lf 15906726061) (lf 7305604289999667413014) (lf 15906726061) (lf 15906726061)) (lf 3342703))) (node (node (node (lf 1122313) (lf 119855827910746) (lf 1122313) (lf 1122313)) (node (lf 11879702695) (lf 128649974677556) (lf 11879702695) (lf 11879702695)) (node (lf 6107586627) (lf 5460866824533992112136) (lf 6107586627) (lf 6107586627)) (node (lf 893021) (lf 7305658340891777351716) (lf 893021) (lf 893021))) (node (node (lf 10403094675) (lf 10469572636) (lf 10403094675) (lf 10403094675)) (node (lf 1564735) (lf 9371981917422762115126) (lf 1564735) (lf 1564735)) (node (lf 1826911) (lf 882806691161735176) (lf 1826911) (lf 1826911)) (node (lf 3227927) (lf 999907981276201030) (lf 3227927) (lf 3227927))) (node (node (lf 990879889489084564) (lf 112156629106728) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 46734412161093) (lf 125358016593996) (lf 46734412161093) (lf 46734412161093)) (node (lf 131407277777123) (lf 7674728317161321299980) (lf 131407277777123) (lf 131407277777123)) (lf 3244363)) (node (node (lf 125355869642914) (lf 981879282807242796) (lf 125355869642914) (lf 125355869642914)) (node (lf 59928820162629) (lf 139653278580836) (lf 59928820162629) (lf 59928820162629)) (node (lf 140203773485287) (lf 936849887629803542) (lf 140203773485287) (lf 140203773485287)) (lf 3391869)))) (node (node (node (node (lf 548899) (lf 3489988619) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 1026915281094344748) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8707854109071898132676) (lf 134702523645972) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1007699) (lf 7305631313796454940698) (lf 1007699) (lf 1007699))) (node (node (lf 112711552868493) (lf 983047) (lf 112711552868493) (lf 112711552868493)) (node (lf 105564995961004) (lf 126451891093556) (lf 105564995961004) (lf 105564995961004)) (node (lf 1826967) (lf 1044916486537379848) (lf 1826967) (lf 1826967)) (node (lf 140204310257855) (lf 828759099599880230) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1252030385236402182) (lf 1144000075715575836) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 140200551833775) (lf 105561170116672) (lf 140200551833775) (lf 140200551833775)) (node (lf 53332689952801) (lf 1044957168468213768) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227943) (lf 1044949476047454278) (lf 3227943) (lf 3227943))) (node (node (lf 12819095707) (lf 1053967664244621352) (lf 12819095707) (lf 12819095707)) (node (lf 56630151028807) (lf 139646433230932) (lf 56630151028807) (lf 56630151028807)) (node (lf 15638249700) (lf 8781370836397368541204) (lf 15638249700) (lf 15638249700)) (lf 3440987))) (node (node (node (lf 2483101701) (lf 9060286516) (lf 2483101701) (lf 2483101701)) (node (lf 128654538801314) (lf 1053942375476805684) (lf 128654538801314) (lf 128654538801314)) (node (lf 7449862223) (lf 134702523793446) (lf 7449862223) (lf 7449862223)) (node (lf 1108019663920054450) (lf 1044925284241145888) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1302673) (lf 7527046286976412385308) (lf 1302673) (lf 1302673)) (node (lf 1387172460461588500) (lf 8043699250522946633782) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 104576584825608357357895706) (lf 6125039683181291503624) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3326211) (lf 7674737338654227218470) (lf 3326211) (lf 3326211))) (node (node (lf 1319049) (lf 11543085096) (lf 1319049) (lf 1319049)) (node (lf 869299194036617376) (lf 119854821228616) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15369789603) (lf 8781316788803793485836) (lf 15369789603) (lf 15369789603)) (lf 3522869)) (node (node (lf 10805813393) (lf 1026915279751774252) (lf 10805813393) (lf 10805813393)) (node (lf 58829174317131) (lf 119854821277786) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943819) (lf 7305766418486741418004) (lf 16040943819) (lf 16040943819)) (lf 3457381))) (node (node (node (lf 13221666949) (lf 128651921014856) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577765) (lf 112155823800372) (lf 130304007577765) (lf 130304007577765)) (node (lf 1513262256791076940) (lf 1103490773510832196) (lf 1513262256791076940) (lf 1513262256791076940)) (node (lf 2023655) (lf 7674728328156437577760) (lf 2023655) (lf 2023655))) (node (node (lf 14026940553) (lf 819740899725983772) (lf 14026940553) (lf 14026940553)) (node (lf 9076653869361651925158) (lf 8412697182392592056374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6241869901) (lf 7010510420318724866056) (lf 6241869901) (lf 6241869901)) (node (lf 3260685) (lf 1071984266475061296) (lf 3260685) (lf 3260685))) (node (node (lf 18143888236565) (lf 12214255656) (lf 18143888236565) (lf 18143888236565)) (node (lf 15235326147) (lf 1144026463994544204) (lf 15235326147) (lf 15235326147)) (node (lf 130307766132901) (lf 828753600296828940) (lf 130307766132901) (lf 130307766132901)) (lf 3195205)) (node (node (lf 1351717) (lf 8412580083304722071596) (lf 1351717) (lf 1351717)) (node (lf 1053955576194228418) (lf 15435874400) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1067481769849749676) (lf 1044923084546768918) (lf 1067481769849749676) (lf 1067481769849749676)) (lf 3424627))) (node (node (node (lf 9740205152082650513412) (lf 119854821228555) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1564847) (lf 119853210615860) (lf 1564847) (lf 1564847)) (node (lf 1728659) (lf 6493884492663606050824) (lf 1728659) (lf 1728659)) (node (lf 2105565) (lf 7305703376888051138596) (lf 2105565) (lf 2105565))) (node (node (lf 12013756563) (lf 918820092333621276) (lf 12013756563) (lf 12013756563)) (node (lf 69823216672815) (lf 12214796342) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825498701903) (lf 999900281473581064) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162395) (lf 127556906319946) (lf 3162395) (lf 3162395))) (node (node (lf 1302559) (lf 119852807913512) (lf 1302559) (lf 1302559)) (node (lf 55531042086981) (lf 128656551526476) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407277777095) (lf 8781541968785162420236) (lf 131407277777095) (lf 131407277777095)) (lf 3457357)) (node (node (lf 125355869642884) (lf 1053936877918912556) (lf 125355869642884) (lf 125355869642884)) (node (lf 100344827939109294114947084) (lf 139653412798566) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 140203773485231) (lf 7305766419586253045782) (lf 140203773485231) (lf 140203773485231)) (lf 3506557)))) (node (node (node (node (lf 1335429) (lf 5637472267) (lf 1335429) (lf 1335429)) (node (lf 26940786663433) (lf 1053936878858616876) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854107422429315212) (lf 134702523662358) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 679987) (lf 7305703371390492999706) (lf 679987) (lf 679987))) (node (node (lf 112711552966797) (lf 17046683659) (lf 112711552966797) (lf 112711552966797)) (node (lf 1466419) (lf 983092) (lf 1466419) (lf 1466419)) (node (lf 14967005383) (lf 7231799291609604079624) (lf 14967005383) (lf 14967005383)) (node (lf 1153061708849987774) (lf 855785095410728998) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 1302679) (lf 9371999917527620468764) (lf 1302679) (lf 1302679)) (node (lf 175926223028272) (lf 1053947873974894656) (lf 175926223028272) (lf 175926223028272)) (node (lf 1585320401323032608) (lf 5903624713299868942348) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3391789) (lf 1071984268622544976) (lf 3391789) (lf 3391789))) (node (node (lf 14966841503) (lf 1053968763756265512) (lf 14966841503) (lf 14966841503)) (node (lf 12027736546106338197510) (lf 1144039658134208596) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1908964) (lf 828753600833699860) (lf 1908964) (lf 1908964)) (lf 3244383))) (node (node (node (lf 4630618117) (lf 128651921014836) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416781) (lf 105558753935412) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040730831) (lf 1103490772168654896) (lf 16040730831) (lf 16040730831)) (node (lf 958517) (lf 7010555469509138186272) (lf 958517) (lf 958517))) (node (node (lf 1433735) (lf 8633850931400998748188) (lf 1433735) (lf 1433735)) (node (lf 65424633159703) (lf 112162400469046) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245066955) (lf 7231844327605877866504) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 882806693846089776) (lf 3514795) (lf 3514795))) (node (node (lf 1269787) (lf 105557411659816) (lf 1269787) (lf 1269787)) (node (lf 1153027619828400288) (lf 15435874376) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 15772442819) (lf 7231817308207136849932) (lf 15772442819) (lf 15772442819)) (lf 3162431)) (node (node (lf 864779649745649808) (lf 1144008871808237612) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 99740291179273090748661770) (lf 126458467762266) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7315742821) (lf 7453376399873705295892) (lf 7315742821) (lf 7315742821)) (lf 3359083))) (node (node (node (lf 73735) (lf 1026932871938015239) (lf 73735) (lf 73735)) (node (lf 1433647) (lf 1053954470104891444) (lf 1433647) (lf 1433647)) (node (lf 114912791199888) (lf 1103496271203270726) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161204) (lf 7674737335355692335136) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 7674638256168252833928) (lf 100066027552796) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 9076653868811560468630) (lf 9371927874227233570870) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321693) (lf 7674593206973476683784) (lf 6510321693) (lf 6510321693)) (node (lf 3244303) (lf 127556101013566) (lf 3244303) (lf 3244303))) (node (node (lf 51129237020685) (lf 1026926274868150312) (lf 51129237020685) (lf 51129237020685)) (node (lf 14161633475) (lf 119860458373196) (lf 14161633475) (lf 14161633475)) (node (lf 9003074085041039229092) (lf 7231916387398939181068) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3211591)) (node (node (lf 55528357437477) (lf 94566053642284) (lf 55528357437477) (lf 55528357437477)) (node (lf 1679437) (lf 983136) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 828753600967917590) (lf 69826438324303) (lf 69826438324303)) (lf 3424633))) (node (node (node (lf 106507) (lf 1106016) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 14630469684) (lf 16040583343) (lf 16040583343)) (node (lf 51132995624981) (lf 7674476113383164837896) (lf 51132995624981) (lf 51132995624981)) (node (lf 140753864851676) (lf 936849888569327652) (lf 140753864851676) (lf 140753864851676))) (node (node (lf 46731190509587) (lf 918820093944234012) (lf 46731190509587) (lf 46731190509587)) (node (lf 11732696719070564040734) (lf 918839882737614912) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 12913153249393756454942) (lf 7305766411889671651336) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3326235) (lf 130857454469230) (lf 3326235) (lf 3326235))) (node (node (lf 6375612447) (lf 128649974677544) (lf 6375612447) (lf 6375612447)) (node (lf 97926681115941660810297348) (lf 139651667968076) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608413863) (lf 7674521155976508391444) (lf 128108608413863) (lf 128108608413863)) (lf 3244369)) (node (node (lf 56628540153895) (lf 8412697176895033917484) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510062301387) (lf 17046683768) (lf 121510062301387) (lf 121510062301387)) (node (lf 1144045712696983726) (lf 7453376400973216923670) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 3408255))))) (node (node (node (node (node (lf 286725) (lf 1105931) (lf 286725) (lf 286725)) (node (lf 88859811120685952419553286) (lf 1026915279752134700) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849485) (lf 101164197568520) (lf 121509793849485) (lf 121509793849485)) (node (lf 958563) (lf 7674755344256643710998) (lf 958563) (lf 958563))) (node (node (lf 9887652997285959254020) (lf 139647037456480) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 35737416605737) (lf 8053850164) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726246480931749908) (lf 6493920521460625080328) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 14093884496544902398014) (lf 7453376408669798318116) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10182836931262867980292) (lf 1053928081825890332) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 140200686117047) (lf 105559559405632) (lf 140200686117047) (lf 140200686117047)) (node (lf 14967070879) (lf 1044943974328483848) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 1044943977952362558) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 14630469672) (lf 6375596055) (lf 6375596055)) (node (lf 112163408068740) (lf 14630469716) (lf 112163408068740) (lf 112163408068740)) (node (lf 135805726941351) (lf 7305604288900155785236) (lf 135805726941351) (lf 135805726941351)) (lf 3391829))) (node (node (node (lf 1335443) (lf 918828887084204043) (lf 1335443) (lf 1335443)) (node (lf 1433773) (lf 100060390408244) (lf 1433773) (lf 1433773)) (node (lf 6376005711) (lf 134702523744288) (lf 6376005711) (lf 6376005711)) (node (lf 2007219) (lf 127555698114586) (lf 2007219) (lf 2007219))) (node (node (lf 385035) (lf 85767544438812) (lf 385035) (lf 385035)) (node (lf 12282388643) (lf 981884780365283382) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 5903651732698609958920) (lf 1794139) (lf 1794139)) (node (lf 3162371) (lf 999900283486847014) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 864785690750451752) (lf 1319063) (lf 1319063)) (node (lf 141300197744825) (lf 13690830920) (lf 141300197744825) (lf 141300197744825)) (node (lf 6778806307) (lf 7010429357724455305228) (lf 6778806307) (lf 6778806307)) (lf 3244337)) (node (node (lf 53330676293661) (lf 17046683688) (lf 53330676293661) (lf 53330676293661)) (node (lf 44535120453701) (lf 1144042956669141076) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176133265261609034) (lf 7231916391796985692180) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3408225))) (node (node (node (lf 10000343173) (lf 100060390408203) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 112155286896692) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 16040714439) (lf 134703463465030) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 891813892027105312) (lf 8121147447) (lf 8121147447))) (node (node (lf 927837191354318982) (lf 85767544537116) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 101717107957927) (lf 1026920777310175286) (lf 101717107957927) (lf 101717107957927)) (node (lf 999920078253867162) (lf 1044923083607244808) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3227913) (lf 7305766433879904206896) (lf 3227913) (lf 3227913))) (node (node (lf 10537361555) (lf 125351036878888) (lf 10537361555) (lf 10537361555)) (node (lf 6644342851) (lf 139646433427528) (lf 6644342851) (lf 6644342851)) (node (lf 13134604257418382426148) (lf 7231844329804901122060) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375425)) (node (node (lf 12013838499) (lf 8412535047308448284716) (lf 12013838499) (lf 12013838499)) (node (lf 120410282221763) (lf 14630715482) (lf 120410282221763) (lf 120410282221763)) (node (lf 7315497005) (lf 1044949472692011028) (lf 7315497005) (lf 7315497005)) (lf 3244399))) (node (node (node (lf 1237127) (lf 688135) (lf 1237127) (lf 1237127)) (node (lf 7449468967) (lf 6443139124) (lf 7449468967) (lf 7449468967)) (node (lf 6107603027) (lf 134705745477726) (lf 6107603027) (lf 6107603027)) (node (lf 1007707) (lf 1044949473497317408) (lf 1007707) (lf 1007707))) (node (node (lf 1812127763) (lf 918820090991411228) (lf 1812127763) (lf 1812127763)) (node (lf 1564827) (lf 8634103147273783115830) (lf 1564827) (lf 1564827)) (node (lf 14832853149) (lf 7674638242969750470664) (lf 14832853149) (lf 14832853149)) (node (lf 3227925) (lf 1071964475802632260) (lf 3227925) (lf 3227925))) (node (node (lf 88521223397525) (lf 589864) (lf 88521223397525) (lf 88521223397525)) (node (lf 46734143692867) (lf 112158239883340) (lf 46734143692867) (lf 46734143692867)) (node (lf 61029808136231) (lf 936849886958714892) (lf 61029808136231) (lf 61029808136231)) (lf 3457353)) (node (node (lf 125905692565667) (lf 112161729380396) (lf 125905692565667) (lf 125905692565667)) (node (lf 42336231399437) (lf 1053967665184194660) (lf 42336231399437) (lf 42336231399437)) (node (lf 13503516619794991923246) (lf 7674638250666331865110) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3187075)))) (node (node (node (node (lf 548875) (lf 85770967449628) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 1144008871808598060) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121510062301325) (lf 134702523580428) (lf 121510062301325) (lf 121510062301325)) (node (lf 974931) (lf 6125039693076896153626) (lf 974931) (lf 974931))) (node (node (lf 86321394720901) (lf 15301640203) (lf 86321394720901) (lf 86321394720901)) (node (lf 106114751783085) (lf 125352379449396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1728663) (lf 7305577260705321746440) (lf 1728663) (lf 1728663)) (node (lf 141304358756543) (lf 1044946175230820388) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 85771907383428) (lf 119857237147676) (lf 85771907383428) (lf 85771907383428)) (node (lf 17114325175) (lf 981890278326222912) (lf 17114325175) (lf 17114325175)) (node (lf 17114587295) (lf 8191291192222633558024) (lf 17114587295) (lf 17114587295)) (node (lf 3326241) (lf 7674755369545411149892) (lf 3326241) (lf 3326241))) (node (node (lf 12819112095) (lf 128649974775848) (lf 12819112095) (lf 12819112095)) (node (lf 125358017388676) (lf 128649974775892) (lf 125358017388676) (lf 125358017388676)) (node (lf 9076870068535266394278) (lf 7231844334202947633172) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539285))) (node (node (node (lf 1089541) (lf 1053936879865249836) (lf 1089541) (lf 1089541)) (node (lf 1433763) (lf 100062001020980) (lf 1433763) (lf 1433763)) (node (lf 7449731147) (lf 134705745002532) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 7674737332057157451802) (lf 1859795) (lf 1859795))) (node (node (lf 647215) (lf 1053928081825529884) (lf 647215) (lf 647215)) (node (lf 1387172460461703204) (lf 100063611781174) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 50033349713947) (lf 7674539163777948139528) (lf 50033349713947) (lf 50033349713947)) (node (lf 3252619) (lf 7305793449980110340134) (lf 3252619) (lf 3252619))) (node (node (lf 12416360585) (lf 94564442800168) (lf 12416360585) (lf 12416360585)) (node (lf 106115288670369) (lf 8053751880) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 7674512144379207122956) (lf 15504023779) (lf 15504023779)) (lf 3424565)) (node (node (lf 10805829789) (lf 94563637559340) (lf 10805829789) (lf 10805829789)) (node (lf 1477224663142154248) (lf 1026940568519573594) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 131407546245347) (lf 891813891221798932) (lf 131407546245347) (lf 131407546245347)) (lf 3375461))) (node (node (node (lf 11074117765) (lf 105562176749632) (lf 11074117765) (lf 11074117765)) (node (lf 11611185293) (lf 125351037042740) (lf 11611185293) (lf 11611185293)) (node (lf 53331750395977) (lf 16443572408) (lf 53331750395977) (lf 53331750395977)) (node (lf 17114783975) (lf 7305766425083811184672) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940557) (lf 10469408796) (lf 14026940557) (lf 14026940557)) (node (lf 105015642841255) (lf 100063611879478) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810525) (lf 1044925282630533128) (lf 1810525) (lf 1810525)) (node (lf 3178765) (lf 7674737344151785357360) (lf 3178765) (lf 3178765))) (node (node (lf 14698111123) (lf 1026920777309929512) (lf 14698111123) (lf 14698111123)) (node (lf 13356277955) (lf 1053954470104957004) (lf 13356277955) (lf 13356277955)) (node (lf 128108474425541) (lf 7305649320498383061004) (lf 128108474425541) (lf 128108474425541)) (lf 3522881)) (node (node (lf 15235080355) (lf 9371765739143089799212) (lf 15235080355) (lf 15235080355)) (node (lf 129207314800843) (lf 15301640288) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906676941) (lf 7674539171474529533974) (lf 15906676941) (lf 15906676941)) (lf 3482023))) (node (node (node (lf 1188972292462395396) (lf 14630838362) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 12819243183) (lf 688180) (lf 12819243183) (lf 12819243183)) (node (lf 12470404363979179180050) (lf 5682227753418909384712) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1711434936395595868) (lf 7674593222366639472676) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 12013707411) (lf 85769960620060) (lf 12013707411) (lf 12013707411)) (node (lf 35738356211759) (lf 128655075131446) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034767) (lf 891813890416492552) (lf 53332690034767) (lf 53332690034767)) (node (lf 3277079) (lf 127556637884486) (lf 3277079) (lf 3277079))) (node (node (lf 990879889489084556) (lf 1026932871938015272) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 55530505183301) (lf 1026932873280389196) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108608643271) (lf 8781532961585907662860) (lf 128108608643271) (lf 128108608643271)) (lf 3342667)) (node (node (lf 1026915284114751620) (lf 94564443127852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535388872717) (lf 1144039658134372452) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411994831) (lf 999900282413105174) (lf 131407411994831) (lf 131407411994831)) (lf 3416479)))) (node (node (node (node (lf 77978150488493595035746308) (lf 100059182333963) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 9371972904725949218860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8117504253868195217548) (lf 101165002874900) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1007667) (lf 7674566195271317061658) (lf 1007667) (lf 1007667))) (node (node (lf 95118293049477) (lf 1106040) (lf 95118293049477) (lf 95118293049477)) (node (lf 97318457409680) (lf 15704342580) (lf 97318457409680) (lf 97318457409680)) (node (lf 2023623) (lf 5903633718300100444168) (lf 2023623) (lf 2023623)) (node (lf 140203773386943) (lf 7305703377987562766374) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10256632915856606773254) (lf 125354795368476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9371810785588483047582) (lf 8634103152771341254720) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1585320401457348688) (lf 1071984263790706696) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3260711) (lf 1044957172628963398) (lf 3260711) (lf 3260711))) (node (node (lf 14966579355) (lf 15301640232) (lf 14966579355) (lf 14966579355)) (node (lf 12027628456416746422278) (lf 1053967664244621396) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 15638249700) (lf 7305649324896429572116) (lf 15638249700) (lf 15638249700)) (lf 3473755))) (node (node (node (lf 4630585349) (lf 5637570571) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 12214255668) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 101166210834470) (lf 14027448523) (lf 14027448523)) (node (lf 991349) (lf 828753601639006240) (lf 991349) (lf 991349))) (node (node (lf 1433745) (lf 774704903452196892) (lf 1433745) (lf 1433745)) (node (lf 1499191) (lf 918834385984782390) (lf 1499191) (lf 1499191)) (node (lf 104576584816600607743361050) (lf 6493974564656153624584) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3350935) (lf 1044943976341749798) (lf 3350935) (lf 3350935))) (node (node (lf 1515681) (lf 94566053412904) (lf 1515681) (lf 1515681)) (node (lf 1153027620231119024) (lf 786504) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15772475619) (lf 7305586270103599759372) (lf 15772475619) (lf 15772475619)) (lf 3359031)) (node (node (lf 12953329821) (lf 1053936877918650412) (lf 12953329821) (lf 12953329821)) (node (lf 50032947060803) (lf 1144034160576036954) (lf 50032947060803) (lf 50032947060803)) (node (lf 15772442827) (lf 7305793440084505690132) (lf 15772442827) (lf 15772442827)) (lf 3506533))) (node (node (node (lf 13221798021) (lf 1105992) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577741) (lf 981896874993221684) (lf 130304007577741) (lf 130304007577741)) (node (lf 1513262256791076936) (lf 1103496271069052996) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16577781943) (lf 8191237162221244547104) (lf 16577781943) (lf 16577781943))) (node (node (lf 11879587985) (lf 8043600157037493141532) (lf 11879587985) (lf 11879587985)) (node (lf 9076653869361651925142) (lf 8634058111277509328950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6241869853) (lf 7231871349203642138632) (lf 6241869853) (lf 6241869853)) (node (lf 3326221) (lf 882809992917844030) (lf 3326221) (lf 3326221))) (node (node (lf 18143888236557) (lf 100063611633704) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624729795) (lf 981896875395989580) (lf 13624729795) (lf 13624729795)) (node (lf 128108474179749) (lf 7305658327697637818380) (lf 128108474179749) (lf 128108474179749)) (lf 3227973)) (node (node (lf 29140078338083) (lf 105564659515436) (lf 29140078338083) (lf 29140078338083)) (node (lf 1053962173398221003) (lf 15704342624) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1957999) (lf 7305649325995941199894) (lf 1957999) (lf 1957999)) (lf 3252619))) (node (node (node (lf 1188989886728839174) (lf 125353386082400) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 1958063) (lf 1026940568519524404) (lf 1958063) (lf 1958063)) (node (lf 14698569923) (lf 828739306377019400) (lf 14698569923) (lf 14698569923)) (node (lf 2007277) (lf 7674638258362913259556) (lf 2007277) (lf 2007277))) (node (node (lf 14161240211) (lf 8412634117704157593628) (lf 14161240211) (lf 14161240211)) (node (lf 69823216672799) (lf 139650191573046) (lf 69823216672799) (lf 69823216672799)) (node (lf 69825498701855) (lf 127555697967112) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195163) (lf 999913478834339920) (lf 3195163) (lf 3195163))) (node (node (lf 2214846491) (lf 6443139112) (lf 2214846491) (lf 2214846491)) (node (lf 46734412128261) (lf 1053954471044661324) (lf 46734412128261) (lf 46734412128261)) (node (lf 131407277777063) (lf 1044949472155140108) (lf 131407277777063) (lf 131407277777063)) (lf 3490125)) (node (node (lf 1368103) (lf 11543412780) (lf 1368103) (lf 1368103)) (node (lf 100344827939107644646129676) (lf 15704457322) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 140203773452495) (lf 7674701301061115166742) (lf 140203773452495) (lf 140203773452495)) (lf 3539325)))) (node (node (node (node (lf 1597573) (lf 9060483112) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 9371999926323713490988) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854109071898083468) (lf 1103489670912180246) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 111830139851395718072385586) (lf 882806692369694746) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 774704907479523460) (lf 774704900767809564) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3691421747) (lf 17046683700) (lf 3691421747) (lf 3691421747)) (node (lf 16577716423) (lf 7305586267904576503816) (lf 16577716423) (lf 16577716423)) (node (lf 1153061708313116862) (lf 882806693175001126) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 1499287) (lf 10469965852) (lf 1499287) (lf 1499287)) (node (lf 175926223028256) (lf 12885884992) (lf 175926223028256) (lf 175926223028256)) (node (lf 1859683) (lf 6051198665889813790732) (lf 1859683) (lf 1859683)) (lf 3440941)) (node (node (lf 8191210140627843104918) (lf 15435874344) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13893165251) (lf 1053968763756265556) (lf 13893165251) (lf 13893165251)) (node (lf 1925227) (lf 7305658332095684329492) (lf 1925227) (lf 1925227)) (lf 3277151))) (node (node (node (lf 2483200005) (lf 128649974415371) (lf 2483200005) (lf 2483200005)) (node (lf 59926403915789) (lf 105559559241780) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198023) (lf 1103496269726875696) (lf 13893198023) (lf 13893198023)) (node (lf 2007269) (lf 7231916398394055458848) (lf 2007269) (lf 2007269))) (node (node (lf 1695879) (lf 94568469331996) (lf 1695879) (lf 1695879)) (node (lf 11437512784544503578662) (lf 918834387595395126) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245066907) (lf 7305631303900850290696) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 891813893100847152) (lf 3547567) (lf 3547567))) (node (node (lf 10404098780955983101962) (lf 112155286732840) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1597507) (lf 15704342600) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 7305604284502109274124) (lf 15772442787) (lf 15772442787)) (lf 3244351)) (node (node (lf 2617548835) (lf 819749695013699628) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 1035947769116541018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7315742797) (lf 7674737328758622568468) (lf 7315742797) (lf 7315742797)) (lf 3391851))) (node (node (node (lf 188423) (lf 1026932871938015243) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 13690830900) (lf 3288719399) (lf 3288719399)) (node (lf 114912791199888) (lf 134705745281094) (lf 114912791199888) (lf 114912791199888)) (node (lf 206716307161204) (lf 8191246169420499304480) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1204243) (lf 9371765730346996776988) (lf 1204243) (lf 1204243)) (node (lf 12953526455) (lf 1026920777310273590) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 1044926382142177288) (lf 6241820749) (lf 6241820749)) (node (lf 3260687) (lf 891820490707484740) (lf 3260687) (lf 3260687))) (node (node (lf 10478164982626875818004) (lf 12885426216) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15235375299) (lf 981896877006602316) (lf 15235375299) (lf 15235375299)) (node (lf 9003056068993060733092) (lf 7305703363693911605260) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3227975)) (node (node (lf 55528894308389) (lf 918828887621337132) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388921925) (lf 17046683744) (lf 44535388921925) (lf 44535388921925)) (node (lf 69826438324271) (lf 7305658333195195957270) (lf 69826438324271) (lf 69826438324271)) (lf 3449251))) (node (node (node (lf 221195) (lf 786443) (lf 221195) (lf 221195)) (node (lf 1450033) (lf 119854821228596) (lf 1450033) (lf 1450033)) (node (lf 51132995510293) (lf 5534689829625983565832) (lf 51132995510293) (lf 51132995510293)) (node (lf 2089087) (lf 127555698196516) (lf 2089087) (lf 2089087))) (node (node (lf 46732801122323) (lf 9371864809538799108124) (lf 46732801122323) (lf 46732801122323)) (node (lf 12953575607) (lf 918839883542921280) (lf 12953575607) (lf 12953575607)) (node (lf 12913288357932668928030) (lf 7674701293364533772296) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3391773) (lf 7305793463174249873470) (lf 3391773) (lf 3391773))) (node (node (lf 2080595991) (lf 688168) (lf 2080595991) (lf 2080595991)) (node (lf 97926681115943859833552900) (lf 1144026463994839116) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407143526599) (lf 8191029990041315360788) (lf 131407143526599) (lf 131407143526599)) (lf 3260753)) (node (node (lf 56628003266595) (lf 8634058105779951190060) (lf 56628003266595) (lf 56628003266595)) (node (lf 114912724082829) (lf 16443572347) (lf 114912724082829) (lf 114912724082829)) (node (lf 1076488969238724782) (lf 7674737329858134196246) (lf 1076488969238724782) (lf 1076488969238724782)) (lf 9060024331))))) (node (node (node (node (node (lf 548869) (lf 774704900767711243) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 1053936877919010860) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130305886871693) (lf 1103496267042521096) (lf 130305886871693) (lf 130305886871693)) (node (lf 958547) (lf 8191291199919214952470) (lf 958547) (lf 958547))) (node (node (lf 9887797112474035109892) (lf 1053967664244621319) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 11215908654132681343016) (lf 139646433230900) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 12544308438262509764628) (lf 828743704423596040) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 141304358953183) (lf 7674737337554715590692) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10182981046450943836164) (lf 10469670940) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200686117039) (lf 12885590080) (lf 140200686117039) (lf 140200686117039)) (node (lf 140202699612367) (lf 8781541966586139164680) (lf 140202699612367) (lf 140202699612367)) (node (lf 3211553) (lf 8191246189211708604484) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 119854821228584) (lf 6375858207) (lf 6375858207)) (node (lf 1026932878448541828) (lf 119854821228628) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 7674539170375017906196) (lf 131407143297191) (lf 131407143297191)) (lf 3424597))) (node (node (node (lf 1597587) (lf 94563637493771) (lf 1597587) (lf 1597587)) (node (lf 1417379) (lf 918834384642424884) (lf 1417379) (lf 1417379)) (node (lf 7449747535) (lf 1103490771094913056) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7305793443383040573466) (lf 2023651) (lf 2023651))) (node (node (lf 385031) (lf 981870486713860124) (lf 385031) (lf 385031)) (node (lf 12282388627) (lf 100062001168438) (lf 12282388627) (lf 12282388627)) (node (lf 51133398278219) (lf 6125012661583527231496) (lf 51133398278219) (lf 51133398278219)) (node (lf 3187075) (lf 127555698212902) (lf 3187075) (lf 3187075))) (node (node (lf 1237129) (lf 918828887084204072) (lf 1237129) (lf 1237129)) (node (lf 106115691323553) (lf 6443139144) (lf 106115691323553) (lf 106115691323553)) (node (lf 7181492323) (lf 7231790286609372577804) (lf 7181492323) (lf 7181492323)) (lf 3309873)) (node (node (lf 1297071879269629980) (lf 819749693805723692) (lf 1297071879269629980) (lf 1297071879269629980)) (node (lf 40136939708425) (lf 983124) (lf 40136939708425) (lf 40136939708425)) (node (lf 13355992209000642732130) (lf 7305703368091958116372) (lf 13355992209000642732130) (lf 13355992209000642732130)) (lf 3440993))) (node (node (node (lf 11074084997) (lf 100064618512438) (lf 11074084997) (lf 11074084997)) (node (lf 11879686309) (lf 5637734452) (lf 11879686309) (lf 11879686309)) (node (lf 16040845519) (lf 108864000188486) (lf 16040845519) (lf 16040845519)) (node (lf 8523800679) (lf 936849888300892192) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731940489) (lf 981870486713958428) (lf 9731940489) (lf 9731940489)) (node (lf 105015777091751) (lf 1035927976699134006) (lf 105015777091751) (lf 105015777091751)) (node (lf 999920078253801626) (lf 8781370829800298774536) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3260681) (lf 7305793455477668479024) (lf 3260681) (lf 3260681))) (node (node (lf 120407060603027) (lf 426024) (lf 120407060603027) (lf 120407060603027)) (node (lf 5033746499) (lf 981896874993287244) (lf 5033746499) (lf 5033746499)) (node (lf 13134604253569890156580) (lf 7305631306099873546252) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408193)) (node (node (lf 15235063971) (lf 8633895976193365557292) (lf 15235063971) (lf 15235063971)) (node (lf 129206375243971) (lf 139652607492186) (lf 129206375243971) (lf 129206375243971)) (node (lf 15906726117) (lf 8781587009179482718228) (lf 15906726117) (lf 15906726117)) (lf 3285391))) (node (node (node (lf 1368199) (lf 1106004) (lf 1368199) (lf 1368199)) (node (lf 7449600047) (lf 125351037141044) (lf 7449600047) (lf 7449600047)) (node (lf 5704933443) (lf 127558247997534) (lf 5704933443) (lf 5704933443)) (node (lf 1007725) (lf 8781587015776552484896) (lf 1007725) (lf 1007725))) (node (node (lf 5570224147) (lf 85768350007324) (lf 5570224147) (lf 5570224147)) (node (lf 1466523) (lf 125356540198966) (lf 1466523) (lf 1466523)) (node (lf 14832738461) (lf 1044931879700398088) (lf 14832738461) (lf 14832738461)) (node (lf 3162391) (lf 909835988728627270) (lf 3162391) (lf 3162391))) (node (node (lf 88521223397517) (lf 112155823800360) (lf 88521223397517) (lf 88521223397517)) (node (lf 46734412128323) (lf 1144026463994642508) (lf 46734412128323) (lf 46734412128323)) (node (lf 13208400242012121219142) (lf 127555697999884) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3162443)) (node (node (lf 125905692565637) (lf 918828890037256236) (lf 125905692565637) (lf 125905692565637)) (node (lf 51132458688525) (lf 9371999957110039068772) (lf 51132458688525) (lf 51132458688525)) (node (lf 13503584176538449985582) (lf 882806692101259286) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3219847)))) (node (node (node (node (lf 286739) (lf 10469212171) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 8634103141776224976940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121509793800333) (lf 1103490769752735756) (lf 121509793800333) (lf 121509793800333)) (node (lf 974899) (lf 6493974574551758274586) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 15435874315) (lf 95118293082253) (lf 95118293082253)) (node (lf 106114751766673) (lf 1144039658134208564) (lf 106114751766673) (lf 106114751766673)) (node (lf 1827015) (lf 7453151213295266594824) (lf 1827015) (lf 1827015)) (node (lf 140204310388959) (lf 1044949473765752868) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10256632915856606773254) (lf 1026906483659112476) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 17114325167) (lf 119859653066816) (lf 17114325167) (lf 17114325167)) (node (lf 1144036915530023070) (lf 1044949471886704648) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195173) (lf 1044949475913236548) (lf 3195173) (lf 3195173))) (node (node (lf 14966595743) (lf 786472) (lf 14966595743) (lf 14966595743)) (node (lf 1630279) (lf 786516) (lf 1630279) (lf 1630279)) (node (lf 9076843046387410583718) (lf 7305631310497920057364) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3359067))) (node (node (node (lf 872488965) (lf 1053936877918584843) (lf 872488965) (lf 872488965)) (node (lf 1925295) (lf 1026920777309929524) (lf 1925295) (lf 1925295)) (node (lf 6375989319) (lf 127554355683364) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 7305649331493499338784) (lf 1859763) (lf 1859763))) (node (node (lf 9961593105864873558022) (lf 10469310492) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 1387172460461703188) (lf 1144014369366540342) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 104576584825608357357961290) (lf 1044919785072312328) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3260675) (lf 7674728331454972461094) (lf 3260675) (lf 3260675))) (node (node (lf 1220745) (lf 1026915279751708712) (lf 1220745) (lf 1220745)) (node (lf 141300197695665) (lf 1053962166686400584) (lf 141300197695665) (lf 141300197695665)) (node (lf 15772459235) (lf 8191020978444014092300) (lf 15772459235) (lf 15772459235)) (lf 3473717)) (node (node (lf 106113677910173) (lf 981879282806980652) (lf 106113677910173) (lf 106113677910173)) (node (lf 1663051) (lf 1053962166686449754) (lf 1663051) (lf 1663051)) (node (lf 131407411962059) (lf 936849887495585812) (lf 131407411962059) (lf 131407411962059)) (lf 3391845))) (node (node (node (lf 13221601413) (lf 12885426187) (lf 13221601413) (lf 13221601413)) (node (lf 15906218125) (lf 589876) (lf 15906218125) (lf 15906218125)) (node (lf 12396644407632502292552) (lf 15570763899) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 2089207) (lf 7674701306558673305632) (lf 2089207) (lf 2089207))) (node (node (lf 10805715081) (lf 1144000075715215388) (lf 10805715081) (lf 10805715081)) (node (lf 105015642742935) (lf 1144014369366638646) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510321755) (lf 6494001586253917896712) (lf 6510321755) (lf 6510321755)) (node (lf 3195149) (lf 1044943977012838448) (lf 3195149) (lf 3195149))) (node (node (lf 981871590655615122) (lf 1035927976698888232) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 13624713411) (lf 13690896460) (lf 13624713411) (lf 13624713411)) (node (lf 128108474425509) (lf 7674584201973245181964) (lf 128108474425509) (lf 128108474425509)) (lf 3547567)) (node (node (lf 1466531) (lf 864785692092792876) (lf 1466531) (lf 1466531)) (node (lf 129207314768067) (lf 125352379449440) (lf 129207314768067) (lf 129207314768067)) (node (lf 15906676909) (lf 7305631311597431685142) (lf 15906676909) (lf 15906676909)) (lf 3359091))) (node (node (node (lf 1188989884648439812) (lf 14630469643) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 16040468655) (lf 8053751860) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 5903588682303826657288) (lf 1794259) (lf 1794259)) (node (lf 2105589) (lf 1044926384021225508) (lf 2105589) (lf 2105589))) (node (node (lf 14161191059) (lf 918820091528314908) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211743) (lf 1053942376416755766) (lf 35738356211743) (lf 35738356211743)) (node (lf 69825498701915) (lf 909828288926007304) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293463) (lf 1071965575314260038) (lf 3293463) (lf 3293463))) (node (node (lf 990878240020267148) (lf 1053954470104891432) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 55531042054213) (lf 9371972922318135263308) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108608643239) (lf 7674737324360576057356) (lf 128108608643239) (lf 128108608643239)) (lf 3375437)) (node (node (lf 125355399856260) (lf 1026915279752036396) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132458639373) (lf 128658296356966) (lf 51132458639373) (lf 51132458639373)) (node (lf 131407411994799) (lf 127555698081814) (lf 131407411994799) (lf 131407411994799)) (lf 3441021)))) (node (node (node (node (lf 1106053) (lf 112159246352424) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 1035922480349102124) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 134705744871444) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811091) (lf 828753601236353050) (lf 811091) (lf 811091))) (node (node (lf 112710479093893) (lf 983051) (lf 112710479093893) (lf 112710479093893)) (node (lf 105564995960976) (lf 128650914381876) (lf 105564995960976) (lf 105564995960976)) (node (lf 1630359) (lf 6124994647185017716744) (lf 1630359) (lf 1630359)) (node (lf 1153061708850118878) (lf 7674638259462424887334) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 1237139) (lf 126454307012636) (lf 1237139) (lf 1237139)) (node (lf 1581121) (lf 125357211287616) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348640) (lf 5534689831825006821388) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3309863) (lf 8191291228506517274698) (lf 3309863) (lf 3309863))) (node (node (lf 12819095703) (lf 125352379449384) (lf 12819095703) (lf 12819095703)) (node (lf 98531217785703672605851654) (lf 15301640276) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638249700) (lf 7674584206371291693076) (lf 15638249700) (lf 15638249700)) (lf 3490139))) (node (node (node (lf 1409392645) (lf 119855827861556) (lf 1409392645) (lf 1409392645)) (node (lf 26941055082509) (lf 100063611633716) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448519) (lf 1103490771497566246) (lf 14027448519) (lf 14027448519)) (node (lf 958565) (lf 7305658338692754096160) (lf 958565) (lf 958565))) (node (node (lf 1695889) (lf 8043555121041219354652) (lf 1695889) (lf 1695889)) (node (lf 30239992635415) (lf 8412634131997808754742) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610379350171) (lf 828750301493461000) (lf 122610379350171) (lf 122610379350171)) (node (lf 3416479) (lf 1044949473899970598) (lf 3416479) (lf 3416479))) (node (node (lf 1515657) (lf 1144008871808172072) (lf 1515657) (lf 1515657)) (node (lf 1153027620231119008) (lf 8053850184) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007363) (lf 7674521151578461880332) (lf 15504007363) (lf 15504007363)) (lf 3408183)) (node (node (lf 106113677893777) (lf 11543150636) (lf 106113677893777) (lf 106113677893777)) (node (lf 58829979623499) (lf 8634103167064992415834) (lf 58829979623499) (lf 58829979623499)) (node (lf 1071986469458690250) (lf 7674728321559367811092) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3539301))) (node (node (node (lf 7231862348606289805445) (lf 8053653511) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739076749) (lf 112156629106740) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027440332) (lf 134705745264708) (lf 14027440332) (lf 14027440332)) (node (lf 2023607) (lf 8781532972581023940640) (lf 2023607) (lf 2023607))) (node (node (lf 14027071633) (lf 819740900531290140) (lf 14027071633) (lf 14027071633)) (node (lf 9076626847213796245654) (lf 119858981978166) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510321749) (lf 7305658325498614562824) (lf 6510321749) (lf 6510321749)) (node (lf 3162383) (lf 891817192172601406) (lf 3162383) (lf 3162383))) (node (node (lf 15944730714125) (lf 105558753935400) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161600707) (lf 8412697194487219961932) (lf 14161600707) (lf 14161600707)) (node (lf 130307497435301) (lf 7674593209172499939340) (lf 130307497435301) (lf 130307497435301)) (lf 3342661)) (node (node (lf 55528894275619) (lf 864785694508711980) (lf 55528894275619) (lf 55528894275619)) (node (lf 1053962173263995074) (lf 128650914381920) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 69826438324327) (lf 7674584207470803320854) (lf 69826438324327) (lf 69826438324327)) (lf 3375481))) (node (node (node (lf 9731907717) (lf 126452897726560) (lf 9731907717) (lf 9731907717)) (node (lf 12819226791) (lf 1035947767908483124) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 7231754255613330292744) (lf 14698569875) (lf 14698569875)) (node (lf 2007261) (lf 1044931881579446308) (lf 2007261) (lf 2007261))) (node (node (lf 7748434236364146507923) (lf 8633995046589074866204) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11732417495893667069982) (lf 1144014369366933558) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 69825364451407) (lf 1071957875511640072) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244315) (lf 127557308973136) (lf 3244315) (lf 3244315))) (node (node (lf 2214846487) (lf 125351037141032) (lf 2214846487) (lf 2214846487)) (node (lf 55531042021381) (lf 9371999943915899535436) (lf 55531042021381) (lf 55531042021381)) (node (lf 135805324288199) (lf 8781587004781436207116) (lf 135805324288199) (lf 135805324288199)) (lf 3178833)) (node (node (lf 30239724216359) (lf 1144008871808499756) (lf 30239724216359) (lf 30239724216359)) (node (lf 100344827939109294114897932) (lf 139653681234026) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 140203773452463) (lf 7305793441184017317910) (lf 140203773452463) (lf 140203773452463)) (lf 3359103)))) (node (node (node (node (lf 1204359) (lf 9060679720) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508196) (lf 11543707692) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1695823) (lf 1103490770423824406) (lf 1695823) (lf 1695823)) (node (lf 2023669) (lf 891813891624452122) (lf 2023669) (lf 2023669))) (node (node (lf 918820095555379332) (lf 85765396955164) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 3557187619) (lf 139646433427508) (lf 3557187619) (lf 3557187619)) (node (lf 14966907031) (lf 7674521149379438624776) (lf 14966907031) (lf 14966907031)) (node (lf 1148553160883421374) (lf 891813892429758502) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 12416376981) (lf 139648446742556) (lf 12416376981) (lf 12416376981)) (node (lf 1441187619047604256) (lf 139650862661696) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 6913040483) (lf 6124985642184786214924) (lf 6913040483) (lf 6913040483)) (lf 3457325)) (node (node (lf 1318945) (lf 15704342568) (lf 1318945) (lf 1318945)) (node (lf 15503777987) (lf 15435874388) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084363) (lf 7674593213570546450452) (lf 61030211084363) (lf 61030211084363)) (lf 3318163))) (node (node (node (lf 4630683653) (lf 425991) (lf 4630683653) (lf 4630683653)) (node (lf 1351106279510409228) (lf 1026926274868150324) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14966972619) (lf 134705745100848) (lf 14966972619) (lf 14966972619)) (node (lf 2023543) (lf 7305703374689027883040) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 9371720694350722990108) (lf 1433759) (lf 1433759)) (node (lf 11437512784544503578646) (lf 9371864823832450269238) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610245001371) (lf 7453205256490795139080) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 936849889374634032) (lf 3383707) (lf 3383707))) (node (node (lf 85232590831888008332066826) (lf 5637570600) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4765294659) (lf 128650914381896) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (lf 3277119)) (node (node (lf 6644080675) (lf 7527091331768779194412) (lf 6644080675) (lf 6644080675)) (node (lf 113813212455107) (lf 128657491050586) (lf 113813212455107) (lf 113813212455107)) (node (lf 7315742765) (lf 1044943975133790228) (lf 7315742765) (lf 7315742765)) (lf 3441003))) (node (node (node (lf 319495) (lf 1053954470104891399) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 112158239719476) (lf 4228259887) (lf 4228259887)) (node (lf 14027440272) (lf 134705745313866) (lf 14027440272) (lf 14027440272)) (node (lf 25233924212) (lf 1044943975939096608) (lf 25233924212) (lf 25233924212))) (node (node (lf 1543675923) (lf 864776896805077020) (lf 1543675923) (lf 1543675923)) (node (lf 12886417590) (lf 12214599734) (lf 12886417590) (lf 12886417590)) (node (lf 6241820701) (lf 828759097586614280) (lf 6241820701) (lf 6241820701)) (node (lf 3293455) (lf 909834889216999492) (lf 3293455) (lf 3293455))) (node (node (lf 10478164982626875817996) (lf 112155286896680) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8338874188302428700867) (lf 1026932871938179148) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003074083391570215076) (lf 882806691430170636) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3260743)) (node (node (lf 55528894341157) (lf 918828888426643500) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928820162635) (lf 139646433427552) (lf 59928820162635) (lf 59928820162635)) (node (lf 69826438291535) (lf 7674593214670058078230) (lf 69826438291535) (lf 69826438291535)) (lf 3473785))) (node (node (node (lf 614411) (lf 8053850119) (lf 614411) (lf 614411)) (node (lf 26941189365801) (lf 1144034160575987764) (lf 26941189365801) (lf 26941189365801)) (node (lf 12544308438262509879364) (lf 5682263782215928414216) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 69826438225983) (lf 7305766427282834440228) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46731190509573) (lf 981870486714220572) (lf 46731190509573) (lf 46731190509573)) (node (lf 12953575599) (lf 112163071557696) (lf 12953575599) (lf 12953575599)) (node (lf 12913288357382577569822) (lf 1044942874816839688) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3440925) (lf 7674728344649111994430) (lf 3440925) (lf 3440925))) (node (node (lf 4228112411) (lf 8053751848) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 119853210615892) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 6125012668180596998164) (lf 131407143526567) (lf 131407143526567)) (lf 3293521)) (node (node (lf 56628540203047) (lf 119858310889516) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849541) (lf 1103478674856214536) (lf 121509793849541) (lf 121509793849541)) (node (lf 1144045712696787118) (lf 8191246163922941165590) (lf 1144045712696787118) (lf 1144045712696787118)) (lf 100064618266635))))))
set_option maxRecDepth 524288 in
private def p31650 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19ea7f1cfe300d941e611a81e8a0ef01f40708153027941d629d802aa0e71a8c33d471f8f9a1c7a82cc555070d1b5e82c84250a261b5c3f2877708a50456356811509ee1bbc17dc74105f541c6066845ea0df143c836c46f099141ae06b845a8e831e7c3a0476d8e861db2379c7e50de541a603d823700720212833c0df021d41960658296a0c70b7414b5061832a414282fc1dd1e6941761358294a0b707040f746dd838207b2057c0af0dba1f1c3ce84fa895b09d430144a9895a12a435f5059884a02ba82bc6dd015d415606c9053886e0312828c0d9209f10e40624fc99f920222826c3a908a1412e3ac86c08d6b016c03f86b5205941261ed845a840b0814057504781b2410a822c75b0ed31f9c3b4504384d203124cec99d133e175c4d2504180ce09ac062503f8756113a81ec17f00fa40f281ac0b70ebb030c14a46db815e1b6c3ea875d20691c5e15c8716a07b039481dc2b90d5940e61ed8450a06f168c35f4fd7815e1b6c3ea875d1fad40d62b2839aa05340a41ec5033805e022236fc0af0dbe1e7c3e485e8a06302dc14b502d8842016c1a3902ca05f016c816c3a9072d01c603880aea0571ddc228502980460312813c27b0bfd409613a85fe80e31b6c3628070a0470304059845e8dc31b8405750218cfe13fa088c05b0221407e05980bf05293d3e2898f4ea03b1b143bd501b8dae02ba80cc235051107ce0f982028fa31fb43e8861ca02f0d341c2501580b60864019806c8e4b1b143924fd38436097438b4fcb86320a2a7d6c51308a91c5e02d8fcb0f3e1c5c100800f000a3eb27e5c05b0d921bbc7e942059f960812809c05b02251cfe3e3873e9f6702bc7d981aaa02302cc05f8296a01f08d4148500d8dd61bda7dcc015015e3ee435447558faa1d523b1c7430ec5402e19182969f933f240575009809a0934803c1c303d11b6636c80ae9e9f02bc22a8f4f0dad3f8e7f181a69f8307047e0500580a23f92801c6c50da13fbe31a8feea0030a141904fff80b605dc0d3810f1ffb1bac3844ffb81aa0a5a7fcc7810e861b527fbc26b052d3fd63ed87488d631ac43c04ff384d6083232dc65b1fe319b43ec87ed0fd51c663e687188d771aec3c54fef8c82196a3c8c7ed0f211f6e3ee87da9fdb1b7c05747858fda1e1235bc6b70cd93fae21d85fe8fef1fe43fb8f8c9fd310ec0624fe7888e143a7f2c1c103d11c4e3ea87129fc71c24362c7d50d893e8602f821b1f413f8602e81108d5b01743564fdf8c760ab47c2865a9f4300c403646cf8fce1b3a79bcfa105111afe30e866d1e6e1f3a342c6bf0d093f76026809c9f973f2c3894fc98dae1f943664711808601140b746b58ec61ac605786b50dc11a9e38887170d4e1ac436087611f913f6e36d80ae9f933f240384fd98faa1d727ebc565068e0e6a7eac0e50d593f4e0368003021d3f460238f509f9f10d40624fcd9f9a02ba375c7d50dd53f363758fcb8faa1b6a356c0af0db61ab437581148e4f1ac43934fc9800e0e5a373c7e50dcd3f1e0ee89b69f6301747d84fc580ba00cc7e1c06d1f3f02bc7cf86c09f8309dc03382c704191be63e386f89f533ea43884fbf82fa043a7dec7e50e211bd63f386f48eb31f943ac4fbb815e1b6c356875d07293ee63f386d89f6f1c140d44fb5834e02bc7d9cf9f0e093ec60728faf815e1b6c35686eb02213eb6087806d1f571b9c7d4c7e50d811b8e3f386e29f4f1ac438b4fa58ff61ef63f687bc83e71c5c05786b10dbd07ae0f5801b03e53e8e1438fa1815e1c8c7cfc7e50dad3e760338277038208327cdc6410d063c9679286589f33007401481e89f2f01247a046bf8fee1afc3f4c7e90cd91ce606882948d7b1af439c4f95839607343194f7589ce3dd235dc6bb0fc13e4e08e82d69f23024420e4f8f8c8619627c6c6411f013e163ec872b8fda1caa35cc7db0d721d2418d45198cda14647c287ea9f17071c0154f898c921a127c3c31d057e1d1439ac7f90e693e163f687a49f07069418e4f818cc21a12396c72d063a1ae43a44f7f855e3d663368f590e591f4e3e9861c8f0f1f743c3478f8ff21e3a7bec2e9055208ca7bdc6ff1ef31f743964f7783a209d41194f75836e02440b64f7384e208ca7b8c5c909c60f242094f6f8a2a11863ed87dd0f4d115e22b80b708c10af632482f105793db600c802707093dae17481c31ed309cc1194f6786060ba27a5c3551e953d9621e835507b11cee3f2873a9ec71a8433d4f6180d2194c1d14f5f8ebe1bb63e386ec8aef0e8c2b685770c653d7605e802a9eb719b43d88f598fba1fba0e3c1c5038e18ca7abc42108a51e663f287989eab02c405c81ba9ea710e422f407980c6034403c4f5180c601e27a7c7e50eed3d3613786009e9710f41e84f498872117c059850e9e8f10dc7a2c069069a0e8a7a1c43708bd3d0603180d300f13c76336831b0fd61fb43a346b78fde1ae439687eb0d6e1f6478e4f3f89ce19ea79ec4d30cca0edc2de8f3b895e3ce6336878f1e6f1fe43f44f358c6a196c2a28f338fb21ebe3f687ae9e63199426985c51e5f0904336871f0f9a1fc2796c66509a60edc25a4f2b8b0e0852794c4cf09613c9e31a86410cc216442ea865b0d063c963eb8f238ff21fda790c0f5029d197e31a865e8cbb18d4322865c9e3f18d478ec65d0c1e0ab210ac1c904e2085232cc6350cb1) (ReplayFast.packedGroup 6 0x10f48b54d7d9afa123c6bc4fcd82ee3f3408947a789ae14543d287a70f0a44ca14cc60b0d010a4e14c80b505251d267bc8748a2df139c04d8170a2db09cc18a516b86aa0e8a1c6c63b0f050e0e1c1801d071945a6027840322cf0d3c1c25165853a1ccc15651638f161faa8b0c29d05e20c6c15e82170559457e27784cf0a2d45763ec8feea23316ec88c515b8f0a1ebc2a1861708fd456626e837307e9455e271809b22ab05240b7515189c6190429783c9098645442db5153823a195c25151518baa13ac34042bf853a0bc415f514f8f061f042d4514d8c5a156c2ac805506a20e128a5c657023a0b528a4c52f0b6d451e17582e8a28b138c1e484c2a28313948a051438e021faa8a0c149098944fe299802aa27b13bc259513b8f161f8432c51398f0e120289bc7d90cb144d6271863d20f544ce3ed84810c1a1962898c5330a6200aa88ac4db222944be2248514a25b120423f80f906c205c420e819f0892146a895c149225311bc262510d89a24432893cff5063905860808160a24b1f043c1512385d60c72890c13102d5447e281869aa23b1dcc3ca511b838608ca88cc07f221d445e34d869904ea111c2fe511580fa01ec0d2815ea2271e4c888c7db0cb1443e29085a8a21b119425a510b8c9e1a7a884c05f0ec23f647d38fdb0016080a883c07f085a1eaa882c0c90189440e00c81e8a2033dd406250ff89c61322383c1a70e0e021287ec04f013d43ee367875a872f0e5c82580729ab309841338d58a09f063c06b904ea1f300dc02e90f50fce43de37386cca1eb056404250f384be0c6417b50f18c7a07ba877c5350b6d43b612f83191fda1d0417b50eb87ca00ec3fc50e9806a0e9c1cb90e7a09601ba021c043013d439628090e388de130a870c5d10835437e25e8f20a1bb193c34c50db81a243660248f50a1af060c15c810ea1ab00ec1f68088a1a7036414a50758a7a41d2868c57d0b0618ca1acc35906ae18ca7d4cfa90405433e1368323218543361a9838486630cc433d50cb886e0e8a864c465095d431e070813ca18b06f480a8fa90401430e06c8296a18310943d550bf80a21f3c012810ca17b00bc1d583ed217701bc80180869f6f1b9c7db50b98a5e156285bc4cf0d6542d63508698a1670c0406250b1867e0e52383c6cf0e0d42be1a98388a157111c85550ad8a6a163a855c695212942a6017806ca14f40bc03650a587da021a851c43708b142862aa859aa13f158c2cc509d864a19ea84dc6950c0140be81786c0a1331eac37086c10ec601cc00383949ffb3ff47f050978f5640aa84ac27b0c01424e0a8810ca1233f84806813ea11f1e7c2f3508d818e010c7a8508b804207a2844c6c500e5421e2228f44a10b0cfc1cb508382fa03947f050678dda3f8282ac5c90cf540f634a827b062940ce0be8fe09f133e24366502f8dce0442810c34d0711406e3688fd38dd63f827e5c66d0e9a0c721a9c35306a218ca12bc04d04ae10440504fc983021eaa7e2c06d1f563efa7d6c7eb0f5214527cdc7750fd53e26379813c9e531c54376810e85b3195c16d42d185a218ac16c4115830e04523fcc07b1f9107ce02f81f2840b017c10246858cc21a122bbc0690aed1ad621486b48d4f018435347f582ee3f123f9c4251f591fc612f8fca8fdf10cc81047ed84c640f23f3c17720cd1f960349054822305dc08847dd82ee3f4a3eac423205d1f4e03d90328f9f01440f447cd8cc23e6a3e5c6611f1101b602d806c80e7016c039406f80b601ba03ac05b00e916ae33185aa8b53198c2d445a78cc6169a2d2c6630b4912ce33284b2895f199425745478c6e151a2a4c6370a9104f603e813c8403017c100408980f6022209fc07d027d050603e8140872f01841cb408580f602121ddc07f07750e560308394873701841cd439980c20e62103c05f040d080e02f820282270174089410f80ba043a1dcc07f0771021e03d8086811701ec04542b18c760ac2157c63b055d0ace31d82b2890718e424144878c72121a242c6390909120631c8480855b18ec15643bd80fe0ef2340c6610d0112d633284b48963199425847c98cca3ca223fc63908fd1a0e33086828a9718dc2a545438c6e150a2a2c6370a891f1e3ee87d28f631f743d847c38fda1f3a3b8c7ed0ee11c6e3f6871a8dfb1fb437e46ab8faa1aaa372c7d50dc91eae3f2901a8d4b1f9435247678fca1f0a3a7c7e50ecd1d363a7874c8e671d3c39947218e9e1c82381c74f0e051ea63d587a88f2f1eac3cb478b8f561e2a3bac7ab0ee91c063d587008f831f343e047b98f9a1ee23b9c7cd0ee51d963e687648f671f343d9461d8ff218723ddc7f90f751d0e3a187ca8f431d0c3d047818e861e023abc7430ead1e7e3cf87c888db1f1c236479d8f8e1e72385c7c70e151aa63f386a88ea71f9c3a9470f8fce1c3a336c7f50cd91fae3f9866c8f9f1fac33647838fe219b2359c7ef0cd918763e7861c88db1e0c23640158d660052357c6af00291aae35580148d531aa400a46a58d4a00527f1c05b1fc53efe072805d1f7d41de0ba90769fe7019c7f9508181a63d0a83fc0d71ea5156e31e855a9e57019c795420d80ce0832108c0670421083e033820e8427019c10943a380d20e8a2acc63d0ab1158631e85608abb18f42ae455f8c7a157a03cc04700f141f60698fd0842b019c10a507b8b9a)) (q (ReplayFast.packedGroup 6 0x1ffc1c24ca1875601a40338065002e00849378df71d5a04d406f8e5102221ba437686cf0d8e40547d08e831d8e07a464bc23504a21f4c6b447ff80d2019c032801700421ffc75a8e011b7e04d406f8e5f02221ba437686cf0d8e40547d08e8b1d9e07a411a82510fa635c23ffc5cd0c7a02ec058806900ce01942aa81350ffe377471b8d9d0062037c08886e90dda1bd4363806d1d2e418c034806720ee0b7c70c832f0cf6138c94047ff826a15542a6863d00d201943ff8d7d1b9e37fc6ea84910912086480a86330d821bcc64b8df305c641dc6e54c9780b205e413187fd0f551ffe09a863d0a7e01a402c8c970ffe08d465090151d1238bc6ca84910912037c7d08633022239cc37486cf0fa632ac6a68e7f22d2225403f8e8499570b0c19182de994301a402c86c10d861b9c3878fe102260024001800f01be1eac6ca81f703c51ffe05d80b100d2328436090151c5e36547d08e7305220b7419187ff1cfd328603486e71fc2044c06f80e5057236141728db2992f04d4034818302fa05dc7268e131cba124424482e30c65324e320868091330f242db48958572098c7e6486d8db6018c0348d03100a112c0988135191a32f4031806900ca32740bb80df00ce335c05e80b91f5e09941318d0719f61a5428784a505ca424465548678ba2026c20e46db88960ea41d288950cbe1f643eb87e10f0a3c8c3d48c9310ce135c23f85170c1a11a4233846510da32bc402806700ca018c02c8ca1192e140c44c8f810d0205e413186da995f05dc7f086f10ec6328e84f839a9927225432f87d90f0a0ea40318cf5074a112c226886709ae11fc649846510d9324e1d480630262324c6518f15195e04d46624caf82ee129406f90911fc232bc37484bf0ed2342c941c34707713ec60be8fb0a50302e400f8f3f029d49d63f087a924e91ffe02c82b904c61ffc7e6527f8fb249f639582ac98ff31b46408c6b02aa31fa636cc6d18de055c6524c6d82b2054c636527b80c601ec03f880118ea100c6775279a4da33b293bc06319e949d626b8516872f004c0028396994701940318ca2998b018c6625273806a01bc1bc87530d8547ce2e191f2a4df01a4937927187520eac6da526f80d2018c645cc8d074a322a936c3a907563b72935c6c10eb20e5278ac06900c63c541d48d12a4d3173c33d5267a02a1b040ff87aaa1d30cfc8744e9780d2019c0318cd71cd6087474a4e6d80ce018c66d8e6d043a3a5a932c72f0559498e39282889e533ca41035261862e495a673c21719cd497e272814902d5497639582aea4b7037c7d7525989ce0e1292bc0bb01620a5a92ac3030671494e272867aa4a30a8c16d524f80ce018c6878eb704323a3a926c21b043239c2925c52d0b1d4926034806319da086c75e5247802e00840f75245817a02c422f52438d8e1d7c1d48395000e01ba879c17921e549067d58112a47f09740f946a78d4e080a7c3c17d02fe3e1a91ec2a305d148ee2728170a47306f41328202a113113c844877aa46f11141d152358af646ba919c5ed0a6a162a918c0b7016a180e34a8602a45f100c916c34f07a148ae06a8327037548a63288698a44f09847ed52259f2a0832911c4ab0281488602e81851fd9487e238835d0c65487625f8f4aa437060c087521989c60f04872509182fa03940a99090a42f449c32f47958f821e5290ac7bb0e51484e3ec87af0a8548463268696a41f195c31952038b82480a906c6190561482e1b792098a42150a903c11d0cae48128eec60d0c1e47728ecc651060a4762902c46f098645ac251520386da150a900c36f22b547fe0b6816b009602828fec3c9083547ee2ad855900aa459a8fcc4cf09de12ba122c5c303b60a141224eef85e20c72772cee519ee0e9c77751f799a23a741d38e9ea3eb1acc7bc82ac9f533ea403951f383b6152a8f8c0f9090147be8c48516a3db1e2c23f51eb89ce10628f4cffd0355479e8de82aea26703e4899472f8f661cba8f2c29d055d0ed607c816e87630ec41da8fb8a3c714842a2513389ae18d43f586b30f1644ca8f0c3b70b49477e2328480a3bb12048edc2af0f1b1ccc3c651d98d421a6a8ebc56b0c6547563c187b30a85474e3e085a6a3a314b43195125a24a169a8dec7332379473e1a3917ea39b1f8432e51cb89de12c28e4c02f00de471e80187d2a38b1aec2404d3f82b2054c69f51c3a2c611fa8e0c6650f8546fe31a86590fb21ebc3e186110a8946f63f18658a37709c48dcc1c9041d46de7d5810ea36b09ac8d751b3809e02824b0c97712ce0db44b0423d8c761cac3e1823d056546c633781cf839e0744319509b888e426a8d7c1c1041d1a9602f81bd0d4946b621683470aca0e6a8d5c565073146a61e983d909c644a28d3c07f08561eaa8d2c263030e3f6a8d1c6470d05468606a818d0189467e06a919d831e03128cdc26905291fde3fb87d6a3333ccc32c45498a4215228cbc3e107ba349a8cac63523273fc432e50e7a1ce0e528c8c0d7019234b28c7c02f07c2021a8c6d01d08a1462e2328f3ca3131ea43f5518788423eba8c2c2730189460e13b820ca303037c0728d18a2ff1aa43614faf80ba3eba8bec05522f715540f74fd382fa3f4c37b813ca2f3015401551778a6e19543195175816e02d434a85fe8147157c2e685cf014545ce06180b7041e45c600d8f50a2d7) (ReplayFast.packedGroup 6 0x32740bb80df1fc21bbc39380b1002e027411a806700d2018c66b8db30492332c671821704ba0a226ddc159010d36ce0588017049a02726bcc037010d0e4e225887a83ef02f4058845f072607dc03480631af233b467583a519e136a60348063197732ec66083a51979367e03480631a0a33fc1d28d0e9af30e4c0fb81311af136761d28cda9b2f31ec1d28c769b2b33841d28ce49afb01940318c9b1af70e9464f4d7980c649bc64846d7856a044a1c9d2450dae0eac1c980691dd204c46de4c8f85721f7263ec65309451e9e11b80888daf0e4c0fb80691dba04c46da46b18fbe197a1c9c3a903ee02f405880690726117c683439383ee0e9c1d48131248a36da15bc4fb0f421bc20fbc023002e0e1415b813103ed0d2640c8c8c83ef0d243d386d7085e0adc805806700ca1ac463e92451af6367c0c281f71a5a103c20184111b8632346d4807f00b248aa0fbd00b248a0f6c1c98da9103207dc646d25719030cbc33d41f780ce367c0328d7b07b602e402c801f09ce138c09a814f1b2207dc6c34393805e019c6cf8059002e008410d825d07261fe46cb82350aaa07b263ec0bd016235f2358c0631cb90d263d386d7085e0adc03183a90692144c640434980c632341a4806518fa06141ed80590d61320609a8c808d631ac42294c8d80f601fc6358403191d1b5e15b87a700d2491473c8dbd0dae144c09a8d8e8daf01a40318c8d1b7e36cc0328d79030a10940338d9d00b21b5c7738fdb0d8a166c2aa92508daf01a40318c8d1b7e36cc21280651af2019c6ce8023002e491c6c786d7070e15544018d9504321fd236bc06900ca35e40318c8d1b6606140338d9d00b20f6c36b8d29080636ec8d386c11956494680a8d948daf01a40328d791b66061402c807b0dad491e25280691b6601946bc8185084a016492380aea4931e8427d5247816201a400b807b00fe01f46948dbb1b0a059c201809e9b67019c0348d9d04ba098c6d38db3245f0c8c92b4ee7817a01a403d807f1a5248bc6dd4e7982620ada35dc6bb0cbd300603480650c5a189c251486b8e660aca15bd24500c61e9c033806500b239e421782b71b5e33c46f58ea3030a3bdc655812b1cf6391c019821900da1b043ac86e702260444004801124ce0e6a15bc7a71cf221ac03183a9190e04ac65b851300c604ac65b8065193206140118017070a0f6c93d842f1d0a402c33d806300ca32646028c0100ce334402c8881056e225467b87cd19d21a2c4424e798f4e01a46d68ee902563914289806300d233b473c8e4490d7402c3d380690046005c33c8673070a102427183ff250249249238dad1dd23b9c70f84ab025621ac2898e44a493018c33c8023002e0e14339900b09c64a041ff840919e2321c6778ca9095604ac4358513196d491e0118017070a139c204801f075204346d7523f8d7611fa0fbc0e503ed3e167c282aea457086c12e8c5b8f563ebc360800300d9314e62d83ab18a5431610c90c4a37b09f410d8e968fef1fdc7f7439384ba06f411b87f901120e4c36887130405427e10b923ea06746f48f2500b8046005c31e83889e2b02ec05882949d17052491e4e8989a2477a73cc01700d2019c032801f075237a47768e9f02ee32ac73c90150d8e1c2c84981a89d0b008c00b83890b9a0e12729ce510752394a741c65724a11e9e3d3887a9bab183c1574c898fb21cac8f24c8585723c0a641c21b103907de0aa81f6869740bc80a434980c6019c64180bb0162098c12e8c892016321215bc56504ca3f6c7ec839b00220d2c1a486ad05760adc43cc6590c3a1f5a43ac3610a3a153429a887510f216ec2a147a780c61ffc3d38dd51cbb49146484e138ebe3f643768fdb00123f826ffc5210b7615126eac7a7017a02c422f8dd49be714b42ad4ce799ce33726eac0630ffe04c46784dc58b361664296855e903302ec058859b0b9e0a523d3c81902621ffc05e80b10f4e35f622f8dc49a9b1cac15947a78ffe02f405880690f4e117c6de47a78ffe0e9c9228db700ce367c6558d9704321e9a40cc7ff017a02c440c845f1b5d206609588189a7b3b8c1d38eec9a0f3ba440fc3a71dc120663ff806700ca008c00b8d07074e49146248ef51d4637ac7238ee11dee12442448177071232ac2a68e7b0c66405436086e70222044c07282b91c420b8c76c47a7903e1e9c40c4d07817a02c40348d0388be3ba23ffc06900ce01940318023002e1b6c3ff8c4519da3a7c6f48eeb24da3bb46818dad02560e2424884891c8a15342aa81770c6639e480a86c10dce044408980e50572387c1718ed69a071ffc03486db00c633b493680651bd2019c74f844b089a02e407c80df1a061b0436186c90dce1b3c39390d71dae341c6b08d3d027248ac0b390331c3d34f603280691bd2018c07c80671d3e02c402c80171d7a492412e8289046a028404e84031dce01fc3d5817d0272059c70f4d0780c601a46768031010e055c1728e1e9a07018c0348ced1dda019c74f8cafa02a39e4655c555248d32862aa825103d907de03d802f010e1b4436686c50dd61eac03681f7021d325e64b8e1302ae351a64bc15902a634f2436c6e7021d1ffe43683ab0db6112c226806900ce01940118017004204c43ff838924de37dc756813501be394408886e90dda1b3c36390151f423a0c7638c9703d91ffe6508023002e))) (q (q (ReplayFast.packedGroup 6 0x32ac66481bd0d520d1c67783ff08060cc463a900f0111212603182f7248a33c40f183a5072633aa36dc2f700c6078c9228cf1074a33ac93d83db07251a4e03180651932019c6688023002e09747d7927b05a30f6c1c242bb85ee018c0f1924519e20e94675927700ce3344034806519e61b6c44082bb10920b4417587f7110a1a543498cf705ae1594317859110ed0aee440806319e6019464c806719a201a415c82bb19d21fdc32c88850fb21a5434987af19ee159443b88750b21207617b806303c6491467883a519d649dc0fb80651932037c0338cd100d2435c674831f19e61b6c44087f7110a1a543498cf70aca21dc2c8862f10ea0b5c3d988490fbe0aec32c481782ee406c6dd48018046005c207838485ef078c1d4806900ce0bdc9228d071d463bdc80a88008fff0fe422c42f783c60ea40fb8031017a02ec058806900421b04361874f0d9e0bdc69e8ef708b20f6c1fc840b1de6359c2148347077602242ce823504650bde36086e70d86078c1d481f700ce019417b87ff248a37ac75180df21ae3b6440b81f703c60ea480586cf0062008c00b838507b610041ff84031aca021c0a88f55065619ea40bc1f703c60ea40328deb01be019c75186c100623bc403f83470d4a20066558e7a8fff49140fb80650d821b9c0f183a91c8e37ac38bc1770e1f037c7f0431f830a3f8217bc1e3074e0ea49228ee083c702f40588069197a0bdc0f1926d1a05078e03482f71dda0bdc0fb806500d237a406f81e31dd606147f08cbd05ee01a40338e9f0dda1b1c65741e385ee01a40f180651bd2491477480671d3e13ac3ff88810e1e0c7c17582b905a2212218fc0691d7a067c76b8327109a0c7c7fa865e8e1f32f403482f7248a3ba427587ff00ce320c74f43938046005c1c24363846e021217bc13503c5095678483ab1e25078e65e81f700d2019c1c98e451c6e078c71f82f71e2a09541288e2f043202c403480bd102e116440e844d1cb5095678a825500d2309c646840d081e1c3a17bc06900ca373c06f80671c6e00c402c8023002e351c03d82f70e2e1b440428087046a0f6c6808e2f202a06f436186a906c60e14728471780d201946e780df00ce38dc36286eb202a435c7178e4d1cbe32ac867870f9ca20eac72d42f780d201946e780df00ce38dc05d80b1192e0b94726818304c60ae486b87170dde08643a08e2f05ee0c5c123829083c707dc03480650726373c06f80671c6e32f47d086c10dce435c72681e30e1e0b9464b470f83ee32f41c9806903c605440338e371f421b24393825d043602c400b90190139078e03480651b9e037c07c80671c6e3e8436086e721ae3934361870f0dc61b3c018810703c6396c60f8e5106d60d940438d47201238bc352807f10020ff472c4c1f80d2008c00b838507b6102c0438d4683c7019c0348e37043602c4011801708920eac7298e5f19560e141c48e2f07b614fc0de808703c6351c11a840f013a0b940b5439383ee32f4034806700ca49141c98c1f184602ac0bb8ddd1bfa378c1d58dbf1f4237dc36587810046005c1c283db08a5308e65e81f700d2019c0328c231d6637f47668c3781be372a611ccbd03ee00c40348067075636fc0d487090d8a01b46e18c231f423ab46558eb4984701a47638cab1d9d307e73c8c851b7e32f41d58c23072607dc02c8c1f02ee30dc19181a90e121bac3f382b505bd30de0fb8cbd072632141d58c23186e307c06f92611a6930de03480670046005c61b8ead1aaa3ad260fc06900ca008c00b8c1f1bee38046aad259069134d6018806902ee3ffc7f182b904323bf47828cab1cfd32161c99245197a07dc034806700ca3ba47598dfd01be495c18b8323190a3ffa611c393248a32f40fb8e9700ca01a46fe80671d66005c01087f5202a3a1c607c24703d11fd606f902e8727491465e81f7016201a4032801702a205640a983931bfa35bc7168177013a092403280691bfa019c7598ecd1c32086c38b82e51e050e4e0fb815902a232f403480b100ce019402c80170756308c1c98c1f1bd2377469a8df71c02027c04e840f080608d41a48dfb1bc6386403f84211f42086c36086c90f561c9c0d082868727007c0a880b903ee32f41d58c23029e056403480b100ce005c1c98c371d3e35547568eb518a6027c1a484031d2a3ac403f84211b660b946e18e6b1d56097c3fa439383ee037c05c8151003e32f41d58c23029e056403483931ac235a46b88c0f18a60d246ae8dcba05e3e82629c023002e138c1c243938172007c0a79245197a018c0fb80f90162019400b809f013a17441c9813909c6314c8058c8c98a701a46298c8c87270e4c70c80b1002e027c05c801f029e0eac0348403097e3c1c28984251006372a1c9ce1902ee01a470d83931b95386e03f8ecb05ca086c38b8f009c3301a412e826305ca3b126e5c177006201643d586c100da36cc6e14c2382a6054403480b100ce019402c80171846325c70c8e1f1b96389c04f8177081e100c2088e2b191a01fc2108e1b1f4209747cf4e979b7e203273cc1f701f2019403181389ce7400c7d04e5d81be04426e1d1bd00d23a5c10c8e729a03005c8454ccb817602c46408290997b018c0348065193a07dc6768135197a05dc06f8fe10dd61c249228d011b7e06a40a88159199631e26dfc5130ffd332e031806900ca) (ReplayFast.packedGroup 6 0xd041ee83b88bf715cc91b45f98b6646a2208c1c91ee5103621f84bf0a1d0ffe2e4853b078e16da1a4c34907fe22c40ee88b887ff07640ed88ca8693227445581df113d0aee329858a83ef17e406185fa83c706d435083368173189c310862d1f2a09ac1074059a01a0502011c5c10a85005e14e86be802b019403180150576078c00b8023026a3252011c0bd0162117c1d48065026a374200bc065002a0aec0f181f700ce1bbc01883a707521aa400b83db004601649228ddf1c1234dc1a48dbb1ce6379202cc6a90cf219cc2719281248a0f6c03380650d26377c7048d371b9a0ffc655807b1b76038470287411bad008e00b8023100210343494023817a02c422f83db074e1aa41d48065017a02e403380590d26377c2088403191a19ec7028de500fe10a41a3825d1f421b043a787ab077205e40bd84a51bea381c346850e802f02f40588023002e11641c286928feb139c0b846ef80c600540329245193e36fc43d436382b20d8a354c06520163072349c0651afa0e9c1d48df884af095c32f409f82ce027a17bc4d108ca11fa12bc7d909a2119435442519e4a1a020fec1bd213d00560fb80df0576078c03380630046005c09a81fd04a2402c12b82f7002a01ec04080370d261bbc33c867318a60e14655928107b6139c6368e97010e32cc65f8cb10e831b341a386a48ddf07dc0f182bb03fa095c12882f7002a02042248023002e0e1474284188d27018c6628d0b07c20d2a00ac1e303ee0aec0fe825104ae0bdc211900b026a019c0318015196633646388cdd1b7e01fc40086930692333a349c06300ce04d4659817701be3f847d786eb04be1c2466981a902a60b94653401583c607dc15d81fd04a2095c17b8423026a037c02c801502ee36fc7f0880311021bac44a8faf0e1209740d586038d72197a00ac023002e0e141ed8e850846402c06f80bd0176018c02c8cbf18de331403f8347100232ac6468cb1196a00f40de825d002a3ebc3b1876d030a060c8d6839b0776330c65c8cc70ac6167430142f7826a018c011801705ee491466082d1069510068c4851a869700dc06f881685ef4914805813500c6330463d880105ee33941a48d0e85ef018c684842900fe019c1a58cda84af09440118017070a094480582bb07fe100464682510806095c0fe82bb026a018c17b807b18f631bc6df880285ef094420183ff07b6095c0fe82bb026a078c0fb80f90172018c00f82f7198232d46378423198a1a4c0c2817d1986329425f8171029d1a4e01b806300ce32cc12e80590ff208dc6558cb085ef094420183db04ae07f40fb80df03c6019c031869318f631c4639842305ed1b6e25f814e8d2705dc0fb80df0d25095e1fc82568d27056480d8d788727188c30f84a28697037c17bc17705ed0b0e0bb8fae84a349140f181fd00c609446ca82bb026a36a40bb81f701be0b0c1a58dbf23d10d2e1a581351b52037c1c990d7057215ae377874121e50e4e03181351b5233f40bb80df1ffa0e4c0d342c380c607f412881e31b2a367c15d81351b520c5c18c856b08460b0c67e456b80c607f412881e31b2a0aec0fb81351b520d2c12e8177100a496a1c9c06302a60b9465642c380c6301c05d80b9086210bc6888d0d213640f42b8856b05861224319425183fa0aec09a81e303ee018c9228da91b3e05dc40c8f1524ae371411a831704a2365c01b839182b21c1a1a5c06700c6367466a4257817a02c422c41fda48a078c1d483a703ee00c415d813500ce1a4c0fe83930696095c75b8eaf0fea01b41a48cab1cd9095e1d383a90d2630dc12b83910fea405436d4391875200c406f924f214d095e61b83a707521a4c05883911e1e095c768825119950e461d383a90d26037c65583491b963b221a5c3a707520d2c1c88d6b195635d21c8c1590062005c0108e5d0dd21b3c83c808486970ea401880df00ce0d2c4048eb707223a3a1a5c3a900ce355c1a58d4e90130e9c1d486930062037c40490a7069239b2404c3a707521a4c01880df07221fd47d086db869239d21c9c3a707521a4c01880df00d2019c7298e391cca0e4c6a48cab072238c21c9c393195638c21c9c0671c7200c402c81bd072610442018c8d1cc6390403f834722fe3e821c8c1bd043201ec80a86c10dce3ef43528fe1072202a410141fd83ee078c15d83a9074e00c409a80df00d2019c02c8023002e07f47298e391cca200465583851a9238c41ff807b202a06f48e78e6283fb078c1d481f701be07f440081110046005c1c283db0062019c37486ed0d9e1b1c6dd806d1aae35d410c8cab1a9d07f626681e307520e9c0fb80b9003e07f427384e3029e38a484881531022202432f8465247d1aa63c2847e83fb078c1d383a900ce3abc0bb84cd03ee00c406f80bd00b2008c36d84e507a23c3403f8429068e04447d786e90de21aa43b181fd07351b6e15d81e3074e0ea40338eaf02ee07dc0588059002e027c6b5807b02b22034408865f0fc21ea428a842f112a48ac77f922f1d911a4e8058c5485ef09747d742bb83c607dc0328063002e008417b8c9901be491467883a5084649dc67582bb030a1a4c66f86db006e00f463a8ca119911b6e42483db0db6018c17b81f700ca326406f924519e2078c21183a519d60aec0c2869319be207437486cf1cf249dc0338cd1180602ec05880591d0a)) (q (ReplayFast.packedGroup 6 0x232426a8a72918f133c26d88c69bab18d46ea517f8c6a464c5745177889a14528b2cb5f09a62eb28b1c1df1255454631a865aa29f06946bc5149a0be248a72fc0f923c92d9e0ec898a8a230bc432e8e5f0fae144479187ca9227244c26c84db11e9244e5af84e1121d23f647e8b6709c2244a47ec4d909b623f28a3d14714ae1384464514789b2136c461513f9f1a04ec8a34ed18c763b427d2c5d71dd63e948d1513d8b7a16ec5a54d559aaa08ca896cac1099e2b0a895c9eb099e27b284dc5bb2135449e31d87c2a24718ec562901b1381240689184cf09aa2402891cb7f09b623fa35cc6b90cb1443e2dd9199241143d613e8f08a1bf3bac7d29078a1af170c3e147b5a3da1ed2492c1df03ba2492484c4df12113e462738f90a16b134426e8a549aab14cc6aa46b7a14e18e45e18a99143a2fe433285c303be1ada853c4d109ae2eba84fc36f08fd242626884d71211426e29081dd0a89424602a8388a11716fc3f550798bae191c340505d88ca3e1243cc29d10f141661b9915aa09b076c79a503d89a2135c5394b5589a2137426b8b54976b134426b8bb48e5b0694396502f804a08ca80dc1df1cf5403e26f8ecaa01b07644bb500ba3b6121a7ffc1dd126d3fce00d8ff29ffb07644bd4ff582960c4426286290d353f9626b88d69fc7067c8914fdf853a192c30e4a318c8628c27e9c5610ab60e0489f4fcd8cc23e863208e949f3f195c8e84f858c72470a7bbcae11e0e282a7b9c1df1ceb39d432e4f5583be0a747ef4f258cb21f643d7872b0a9211f41594ee182923b8278ac091036605b2784c19f06412a4e54f85d715253c1e0ef8f05853a0ab2780c639198921ae435866c93c316ec4f04eeb8a4e175c2d24ee78b7e16f44d54ee1898a3b66311867a9da345943364ecf85460bf417449e39d9e170c2e089e29d9f283c2e28b6893c316fc2de89e09d97040466548f391e63b2c47784d912013b2e26d84e1169123ce26e84d709be23ca762c1a51f95332e8ee8cca8e5b0bc43964eb78b7a16ec5af4b6d8b7a16ec5b64eb5a42a16a2758c62b1ecd3aae39887330f1619b430984849d2f0c34328869a998f331c2424e958c76196a6d9c5bd1b653a1e15191769d0b0d5421e83d29cff16ec3e14e7b8cc614842dd8e799eb6151273ac29d24fd39ce29686530c6539b621a845e9a9b353432c4e6b853637ea732c3d9086a1072731c64f0c65397e1788d3c90a700544294e5d9b8a1582714ce290cbd396614e82b09ca3067c18e4e4188e200aa71cc27d064138de2dd910e97db18ec6628bec9c63186c1564e2f8c920bc43414e2d835a0312715c14302d9181e18686069c53139c3ec87e10f0a1ea48964e278d421a5a603c6530b21181e328869e8c0b301c30286070b521e5425a4c078fd2341c3c78c069c3719342c84e1983a2070c2ad4e098c82444c6d44e07832203c40a74ccb8cb21f643958785199538160e983610abd380606b845e9bf749fc32f472d8e5a4792679c30319e537d63ec865e9bab1f0c35987d91ef2375432c4de5820237760d281629baf04041594dd1a2c612123e3c13b05d61f1c6e7c29b05d1373618582d49b9724640808ba09b87175c59d4dbf8bae2f4a6ddc5d7173d36ce2938d069a9b35343ec4da988ca47e26cfc02b055636762398632921704044854d97a2b61f626cac47301ed35f627787f69af30c847fa86588f471e3c3d14d759ef21e4a6b8c01d03dd35ae30f867a9ad30a3c12c4cf38d4233ca6abc5270bae16aa6aac1c30abd353e02a841c9913322432e4d479f0a197269ed1270cb934de1c081e70abd34d648e8101174d344631a863914dd34360c480c49a170e0420e4d0980ba3f32683c663229d20ce00a88329a0709a414b4851802a2142680c637198933de0d2815c99e71a7434d864d0d4d33be075810c99d3069458e4cdd923233662dd891499a730a4632851318c1333e2dd8b96998b198c2dd8cc499971204663c61b055d3316290914e99871984660c6410cb532fe7f8865e997b3fbc65cc65d147132d63308663153132ce54585bb152932c602a9058995f17248a845f9888217e2656c07b244d32ae02f91a4994f109c82648198b76206212ac44904a91e9e01c87a6994b06049114ca18b76482a64fc4e323f9326621891aa992b09b48d04c8581ca3f4a641c03721e931ce267913c8fdf061c3f74c0389ca300a400c05510011a4e2108692881b06542064c71832a1b6a637c0371b75219e27388668a9316ec2a44c6d81a2417262ac2f10f95314e0cd903c986f139489547e780ba1f9a44ec6a11139309e2e39148817315bc05c4c23832a437a60fc5b11eed257e4af80a10036007411980c307a530762b28396980f185c25a4c038292131a4afc0b5016e08cc01483d291e309d406248cb83be090a45cc1c1041922c615182d2913f0c0c34c489d860a48a2442c26b0425220632790b490f700341ca48778a5e171c2ad4875808e3f92353c44104ea16cc2fe4397872e1a9a426c44703361a5428748498a0644a240ec05102192036268880c90330dcc2a4481790222f8c2e08b72902316f42dd8b6a901b137c26e88f084ab0ea412a458b8caa14b42c5480981a20a5a402c2471ed5200e1b9836f12bd010e06380429003091c3a0c5550ddf070c0f646a98c660d4c29cc5390055094632082508d27) (q (ReplayFast.packedGroup 6 0xedc5fc5261a55646a4944863b170e2e445d18b51076e493c5d59265246d48fe20882fd24fd472e2328f2ca203355411990a7803600a41c24f9f865628647cf8b550c7637d4354c7850f86199430986630d5211fa7fec6650cc62eba7cfca1917062dfc31d8cbe9eeb118c5974b7f96fe13642678b4696ff2d242698b7e9a1718347c24b2f8c7a3e7a586c3b71c111c7e331871e93bf11948e54987930e16f42df89de930f2d842e28a06906f2d242de8b8c906718ec95346a996b20dac59744838a0630da195c833153620cc4c384e706561aa442492e525aa4964350863d161a0d841bf92b9106e0bac2414b0d89ce0cac354884925ca4b5496f4833930e139c19586a910922c3494592ab1a160d844194d0b89ce4a2c31c884925564b4c3598f7925aa173493e855e961b261c273832b0d52212497292370b9a49643508d0b06c20dfc95c82eb1eea120c3098ffc8907197c24192451619342e96a92dc930f139c19586a9109248dc685485386fe157a41bc46308ca398c41b92ac8d772e842df89f48d530cac0a486bb18020d8468586a925164aac969883320ba29f2419d2d30c721acc7bc8f8520ba186c4c3926f14011aa60a4832b0b9a4b9435d837f1802342c963832b02924b9435d837f028a193c31e859910a640f41b088330d51214e195859902924b9435d837f18020d840a2864f0c7a214c3318f751ffb18e41b0865f0fb21f6c395878505ee4a347fe84d70d653ff64c1926f13f13dd630d860f053a19643ec87851e4f0bdc23f84d715a1214e1b08853214e1aa6354865f08c648fa685cba71706342c5364b838cca198c5c14d0b9a1618d46fd865f25a21f647fe87c29a170a745654c01823a4a7235dc14925ca173435d85590ac214cc0f446bb82924b942e690071b890cae96b8c011eea4b5427385cd24b21aec23792190992117c1e28851200e4ae42af832b22d205b2428c4e70b9a025c68546bb8b9a139c96b8c0125aa496497290070abe156c1b0837f0b324ae4329832b02d603e4793846310a24a2c9558ba70c721aea428c5cd18024b5497290070abe0dfc2ad85990ca63c9c231836125b6173460092d525ca401c2af92d706fe156c42885989e4f18f493092c290a34b9495c830105fe0bac32992d510a244041d084111e4d30062e6814925ca4b84600855906fe4b1a972c4e70b9a007404b83811cc94b8e17b8a7aa5c30b9460092df06fe0d840a281490b32194c961846325c229b481e847f0f161f8432f8a9aa5c30524600837f0ca60514961846306c24b8494592ab174e4b4c7c252e198020dfc2088653028a4b0c231836102924b6c0a492e10cbe1f643958ba90c762b2c14e82ad25a2330c7fecffd13e94b86318848d05b53c9e7938ba8a5bf173496ed0070abd4b6e32f87d90f0a11fc26b92af89a22ec235dd2d31ba1120e35d8482980305140a181490a6614c47ae8c01255d4b661d08c06a5af1a8c92c52d58c5e14cc7b452d389ae13445d94b0d8fb21f8c3c2874d08fe135c268831d16193ff62df8ffca5a344ac0ec8973099e25d295cc2e905524ae2967c28506354b365d9846517214b2e5d98b9109a21212964c4d7090d4b1e70c92b8a58b008411680c4a58718f494b86a91eba019c03480bb0bfe1642960c4cf170d4ae695c92ae9f23035c7c84aeb8c8219143218aeaa57f2a642778a78a57b18d43e147a3876e11343d14eb182763ac295dc6650cc629e23d1c4cf0a2a1e8c2594c018a1e300295cc0bb04654ade31a8cbea56b171452d52b389b2133c52a52b1a55a0ba2758c4eb1d614abe956802b028a3da2956c2a9055600aa8c3c07f230d4a86174862b25413dfe31d8f7e9d633ac494d52a58c760abc95687331ef218243f186b32352197495252ad8c760abc8f38f7923521acc955c6650cc62f02954c6650cc62b52953c65f0fb637ec30a86b2a54b13642678ab29ccb399420d52a384d208ca950c6a106063df494fc2750d314a76151830d0ca2104416d4c1f983e18ca94dc6a106061a6a94cc3b7249d4a5e31e82a90a6618ca94ad2950b7a16fc4f45295943a17145bb529397ee16fc5104a19943216f42df89e49fab01747ea5291889a2cc2947c5270bae169a946cbbf0b7e27fa945cbf50b7e287a944d2890b7a16fc4f35289943617145ba5287943216f45ad52858b7e2722940c1b7067149fe32b88b0a4fb074c7b5927b85360ab293bc13b05d149be0ec82aca4cf10ec22f526582761812930c2ab0c65496e05f819b1ef9496631e92518b9a3cfa927c4cf0cc61fa43c787830f82491e8fc86170b512f0e09d84b48e3f19843328bc2876b18ec35987831ef21c7c158824301020ed2922c0f9033e05aa91bc2a3061a0ba2917c1d91e09489e3228e94a0bb199482e52238e8e0c820b1c1a50e06058a90ac7db0cbd482e26b84cf17051aa601582a90d512dce11b82b294332dcc2e28a18a3fb19043228af0a3db2f8c2e18a18a3d33754304861523cd47767f791db9e6a1f6430c927ca3a3183c93251cf8f2e17043f551c3943a170c5f347038c761bfc3818f790cda18541574cf789b633da8dec4d9099e2d5a8d6c1df03ba24b28d5ca011e0e2b628d4d1a909a6133c5b251a9976613645ae51a589de41e28d1c1df1da146263249188a343077c8ccc1dd1269462617886849ed33da417448c7918e) (ReplayFast.packedGroup 6 0x133c5c04e0589ae133c5314bc986de2b2a5d1ca6d170f0dbc17b472f9e0a1cbc8f14b7f8cca198c4fe4b5d8cca198c5db4b558f0614848e94b538cca198c5df456983f615a23cad10d0f2a16925a2c1df23e9264e0ec8992966f0edc1f849e389062d624f0c9e113c52b6e31b8e7a9033198c31c8f5b10312b6613c92249573156402a81e89567198c845485588e2398a00ac01510a92ab631a8cc2955311c43194aa5875e0d842094a7f8f1e12c23c9c7930f0e0bda53bc44d165529ce93f8a51809e05ba525c481248a47ba513d16d05d1261e2678b8490af04d489048498502415a195c987171d08b642b8a9b045a052427288490655220e26c84d714a50cae441822d02920cac42b8d1109ca30dc2758cb5143229b45138a4a867719c419d4a4b996a29b426b91ee91072a0c42bc32b045a05244418ecf137a30dc275885717b6276c31d8a1902924b542728ba709ae1f0c3fd8bf517f62bcc3e590790c920bac5f8868105d2175420886310c56164474284c894671f0c3fd8680944f067c899816a937b0c0c950498789ba2d8a441c63b045a0524272885711062124195822d186e2c745d384d709d64a244c389bc944b0c547be49db8cc2198c5fc49bd97f64624579498782920a8c7b4846f0cae4a5a441c85717b521fe21f83d290af08b40a484e51092215a438c65923ce1f8c07c874d1e1205aa42bc22d186e13ac0a484e50656215c43884d7199603e40b5819f24ea197a439c6630f8521c642b898716c613747e68bdc90b313ac6014857906e2e3c4228fcd1751211626c8b4e9087330c53f4789a32628d23bac44909d6145232dccc3153112be14e8f7e8953286c15182e905d63e0430782ad03b22682200c60d0cb50fd60e192a287e718ec9138cc315c50dd65aa8b7e845b0cac1ba8ee7045a0fd4959840114be29445378a7d07e62a5a200c375065608b41fa8ee72576344420084a9095e28aa354c64f253512be959919289534acc77392bb1a2212a42579193144912be232836b07660bdc1db878b239a28ca254cee72326289a233c4af1d6212d2200c375065608b41fa92b31dce4aec6888ff10cba28a21faca57149628b45428a6510fe29ca1bac22d06560dd21f9c465076e0ece1b5844d08fe0fc43b9878886eb05441fa83f309522d5433e863b06ea4a2495587c30fd619b43d287750f161ccc4218b3315b22f04438887314022d741b5844d1f0a121c200851507e2119c234810302f60ecc27f86a90f35210e944863b0cda1ccc3f587970f1605445bc84650c76120482e80fd02060dac1b38aad10b2215c4ed8b3f1e7a3cb4278813d0dee1aa635581d51e090dd65aa863b11060dd494386a90fb2197431d92a9154a1fac1b5878b1e4e183474a43759106199453b84650cca18ec354905d0fd619b491387d906ea0dac1b3878b0f2e1ccc4228843155226f42408f2d1e7a03f4278813d0dee3c7c0ea86aa9107220c9438b5915662a9e3319226910719944418a778b722ae43228ada910719949138aba90ff0dac3d1c64510fd12a65ed8ffd130e2a9a1f9c4a9106e1e8c5968b51089a2e1c5bf863b17061fac5a88ba3076e1dd41f98081159a0a74200819f254a03e4302813b02d11e8e41b8b7f1706489c56544a9906e2dfc5c1863b1722464c56143f58f462d5425483f48bbb13d438344a98e3e18ec44192890fd619b43f487750f161ea439987bb09522ccc56c8bc110e221cc5008b5d17920dac226829d1f0a121c28a83f10c2e119c2348103085613d415681d50d56169c2ee8fda895318ec3f48f230fd61e5c93284a91f3e2d1453b8b3e895318ec5ba8b7d157a493c32484ef053a12a42d1868091071c7c44185b9252a4a1c3208adb15732ae42e285bd138d2b6e232863b053a19643ec872b0f0a1f4415682f70a3a381255ccab90b7e26fa441c71f0c76489c4418cc315b5220e31d922720ba220c1b58aaf161a2aa2441ccc3157d0fd63d18151130e0fd243fd13b05ed0fd65aa871f0c761fac3ba878b0f2e2d4c5708b65166e2f7c441887f259a2ecc5eb91a9053a0dac3248f3d0d7e0edc1fa92cb030214ac294803701fa3dae09e86f90d5d2d4e38f8aa796aa18ec3f5878b244e2ad45538ad114930dac17b47a38e3e18ec5bf87a3106e29245c48cc1170d292641b8a4894ab3dbc32c4a498c7629245d18b5125322eaa524c71f0c7629249138ac925322b3a524c63b19862d4a41bc8370b8a16f44f94837969a16fc4ee47a396fe1c7c31d8b91158620dc8c9422d865608b477392bb1a220a8c52a92370276440427587a3216a48fc7b58a7d1fe229227b5d0b51dce4aec79ccf3923e11e8e5298a4714c629ac3d18a6494ab08b41958a6d247e344452a4a77876e36a252ad0b51dce4aec15187eb0f861e2c3cb87d914aa292453e4a559dce1194930905d090204ec1b080f925aa3dac7b4855f003619e493f4a49a16a2954524836b1f1e3e147ba8a769dcf3b9c95a89b4a4c3277c8868a61076e2a6291fd0b514ae292c53989871f3f0dac82e422d86563e7c11651f188ca1f22880ce970c0e19c413a9100a3532d949668bb31e5a2f5a6aac2dd247d08b693092ab23524a2431d82a30fd61e2c208927d1ed2006c014822d070a355433c8bc508ca47c493fc16b02de0324050527d85460b9416cc11d05b149964ef910d16fa))))) (q (q (q (ReplayFast.packedGroup 6 0x135c1da863713b62d1454d41d183a22e9c26b83b50c6e068c4ed830b068a10045e084ef0f861fa43fd878f13be04ec76782e915de0bac3e54401876a0d144ed815115361a140ef863709ae1e0c3d9854906ee0da41b787e90f761e3c33687330e42148466285a71196176c04386cd0daa1bcc3a787810772114427789df0a3241dc159434589ae18dc4ed8a9f03be19b43908733036a3c1457b82fd05ba0ccc13e82408617135c1da89db02921394767830b08022a5c57781df068910060a482e905d6139426b83b50c6e2a6c3e18f3d198a1fec30783af10b23e02185ca9f1ffe2bda0e8cba709ae0ed431b81a313b610042548a231436275c50084ef25321f0c3f48f6f13ce1fec3c785d50bae139c62a89df142e194c4e5813b05460ba47b4830b0822074478a859107424b12254c40103462e9c26b83b50c6e276c336873309520a6c15184ed22c6135c89986370fd21e3c4ef813b08ca19b439985210c7e1afc27386491e7a28da276ca9f1e0e2bda254c3b50c6e068c4ed8ba709ae1fa43c7866d0e661f0c3fd840109da2fe454b8bc11e0e13bc4ef8aef027612a2276c63703460ed45d384d708022fec3428871174e0ed40d1840117f618dc4ed84d70fd21e0c3d9878f09da04ec4ef8a7d03be15241b78b3289db068c5d3840117f60ed44ed8f69082213b2342c4d70c6e4a6440c81df14f918fe8998f01224513b6290863709ae1fa43dd85a70baa0ba417581d1251e139c78a84ed06164b144d084ef0d0a18fc3078f3d130e2a4a4d0d2d91779261e1d0859089db0ba431b84d70cda1c845139133031a1194277816d1b9e02044658a3688032e9c26b8637029213942428401143633141d7906c890b13940a481a30c620a8c8a084c90a02141451280bb016a36fc1e9801d24fe0284095816c8803068c4ed8637076a2e9c26b866d0e42100454b8b1b1eea2682200c1491ed2006c17482eb076a18dc0d189db174e135c359878709ca08b420084ed186e49fc27580f9130e0dcc342860d0909261e31b8871a036297a276c1a302920ba47b484e51e2a13b41859219258913b62728149144e39ec92d86a31dc110060a48a9f03be2fb440c83af16fa11bc87f43b58b8616ec50d434589ca05241da41a3880208b40d18a0b17162a042418bad068a300456e4345845a2f2c3318635140a16fc2688bb48347282c200822d034626f409d814916ba0d146008f5b170218d4327929b09d613b43228f3915a513b65c089871d2a29d21a2c22d0802068c4de814917022d745058635172a27bc2df8a670d663de46008bb31589068e5058401045a3ddc26b81a313663d6c5078663244e30044e241a3941608b42008f77162a120c5ae8cbf1512221c4448bb70346300457241a388ca135c66580fd020618d4322865d053a464c43c87d90fc6278439587850f221d342738f0505ee08e40ea834506420c6c43886ab03460bb409d8fdb09da47c265fcb5d09ae18d42df8cbe962b135c51f8b150cc616fc9138c0115413dde7bb848317013dde5338f7718022b127bbc635172a198c4f785bf0d663de45d9d00d1e09282e2008789845a2fa2200ca0b0f12120c2008ffd0c6e2ecc50389b113f216ec29084d108ca30044e18645002d2ece2008a0b0f12120c9578a8316ff18dc2e18a2895673fe42274a0b88022e3a3c4c48308023ff43278b9117664b34969878917ae2a1450585210b7618dc3598f791eee48dc09d8ab30fd21e5c3dd84b1225a169a3c4c40117ae16ec5c8848325a63ff431b830d150a3d647bb4401890608b4200913b0f122dfc7ad918989ae18dc65f510188ca21e23c4c4012276135c31b85c30f1228a424192bb231248dc09d9101152946262e184d723111e262e184012276135c2418637061a28ac51486370cca170c26b8788a31318dc3c4516d8c5e0aea515c5c30c6e28a495d9193145544ee20084d7090618dc955913b1372286c2dd86b31ef230048b689caa277120c955840109ae18dc2e186b31ef2300489d516da3323c128b1ca971e0e2bba89dca9b1e0e2bca899c5c30c6e29f47ac91aaa247297c7838abca2271d3c36651018b86135c31b86631566464c3f487970f763c242ea910b09d647c46008ad68d631ecc35849c1a0b21f624c3d11323e11f2628586968803120c1168ba7138227d44c38b83220218dc3e4923702761fa43dd84010baa3c245358a2983be4a9a200c6370fd61e5c88584eb08022e123e4d1010f9228a48918ac893832e0c880830d13822b244f9920b0f912706899912b135a489c4e05133930e1f248918a288f9318dc3598f791e0e29b2200c4010f913cce799865ea25b13ac2ea869e90f3191443c5121899e47d2880c5c30b7627ca799cf3323c542d694080c4a1170dcc1b78b24a0f30dcc1b78b22976b0a743598f7924de262a5c9cbb517253ac604b87f49b7f13940a483c51d624ab25eecdbf17b9373e3e187fb0c921f2c35f82eb1b9d3e7e0ef8f9ea0bb07748b14fff83be0ed614e83b49713135c2678b889fe304ec0b54f9f9ffe26ea14cc2990b4d3dd60ef828504813c061db8f009edf13bc31c87c31ede1fec14c4f6f899e44927add1ed0b7e16ec5084f3d83be0ed2793c4d722593c7e26b912a9e1314842d34eb18216025c0b74e7b89ca052451381ad24b6131c203816c9cc7135c4c34b8189ae) (ReplayFast.packedGroup 6 0x5149584a1b822e03da35cc2f10d71285e32b8aa8941f063451347938f2636a2505c6531b39281e5038b9109b22d42503c4d709ba2d921d9c44d09ae0ecc1f886131f35280e0cd82e89403135c28d49fd854a27ea390c1470e4127ee237920e908f14bc2ad884713db01542ac49e7807642924f0c62f038a2ae24edc0252205275e1a7802a93970d6c1e849c38c7634424e0c2d302520b6a4dac277041d26ce22183a2857f192415f49a1878a104a4c9cce51d920e9c76649898caa0a94319482d905a33249268e68930f0764142823e92bf2e245c9493f93020bdc4c449318cae3672423c52f200e156a152c2a51261126624c848d0c6520b6423882c92630a9c015443988721162438c05f2455216626c844d0a35211e10e821719a1211667a8ec31087086c753483d8cae11cc1538632907713ac128419d8236067241cc6571f2520be04d91ea905b3a4c9268cde905703b40778632903306cc71647b3825605ba3c4c4e721c10d7e238835e86570cac26b88448f0f023c0b6472188ee131235fc2ff21651ade82f897c845b1194268822c8cb7194c2c6463f9bf2326c1d48df68bb719043228af48b4b077c8ee45a382921322288c3af0b51121605a80b306290fce29085a4876b09b418a43458cc2198c5d2430f85e20c6a185cff908a50a6638d8242845b29fc3f441d18622050c17441a3861e4a7a010c30b004208b45e64021861608b40e8802109ae2e52010c22d061607445f281a3172a2f9c320829915ca0a8c0108bb708ca0ed2010c2a300410a66116830b03a22f945078a89132639d20e8c1d109ae0c2c1168b9683a308b41a28f5b05460a6c0e8830b03460fcc2d18663090a144427784650531168e116830b03a2068c1a282a307e630dc27586410cb218c4272814909921f5c3f08f230f523e0428b82eb033e3df40b680bb0cb50a6632086350cc6196470487d90fae1ef43e88f230b460a62288ca67244e2b12242c66313f616fc569922714e90fce3318a150b7e45fa1a2c345061608b40108b80868b068c0e8830b045a00841a285bf13de28544fd84650c820ed627786b6868b198c31a8cc10c6a2a3c50a92a703b22662185c34517aa07440d1834506160a8c1da84850a42198c31b851103be0fcc73a8ac309a22b42288c9ed138644044fc4485876a07441a2830b054618c40a484e509920ebc24281df1cea2b7a242c48513850fce2dd866307e50ed6541834586160a8c0e88345034647f431b8151076a1afc31f871f0a2227f450e882f105627cc4e3846509de21e432c85230a4a1f643eb87850f223c8c17b848113be3e341bb80fd0bb5144638f85c323462bc42888ad48c7f0c2c151834503a2068c8fe83b50d7e08b47ad863e8d7f135c5648f5513e518fe318914109d6052427284c9054647f431f882d0cb21f843d48517033e05b432dcdbf12bd18fe31b81df1cea330c57843b586160a8c0e88345034647f414d863702a220f441c8a99136a29ac65a85c309ae0ed453c92bf08ca32f43ec87d70f0a1e443e8915b1e4612044ef85230a4a0ddc7c680e10bb705fc7b543b586160d1453584d703a2068c15189b50b8620ec318814909ca13246df8a5b138232f21a2c1a30bb60d140e8830b05460a6c31f8f1f076a1afa31fc5bb0cc618dc0ef8e751e4e47d22edc1a3068a074418582a3053626dc29086630c6e176c320865b128224fc23287d122b9176e51c86450cb6252a1a2c30b09060d140e885db029213942dd866305460a6c0da816b01f218fc6a386bf8a4216ec4e68641229118fe0a484e50c621324151829b0c6e077c73a82b10e6619b426b84d9108e36fc55845db82921394185863109920ebc0e882a30bb6269c242c4850cb9176e185848303a20a8c2ed8a390c82196c49c45db83a2191431f44858fb21ef471b43b58b762a9a1a2c30b090a07442dd86630546068c1da85db068a133c7d0918913ed0d161a28a028bb70ed40d1830b090a07442dd866305460a6c31b81df22420d145c48a2a876b0c2c2428e050346074415185bb0cc618dc6608663076915268e885448a73194c31985378a6e14e2254c2eb24ee12c2185c4a90616152450381df0b8607440d18bd90c8247722a4c30b095207440d185bb004215242dd85210c82417c8d689751e4a3f322a4c637141a2e4c51444a995060c2e2ed84a903a208b42a4830b1eb614442778641099e1964342861720be24c2288c4cf0c6e144235bc6850cb11ac623286858fb21f5c3c88f23227e12c232dc5210b76413231fc5210b7641344a345db8952133c0e886370a9226d42e181a30cb515262dd84a903a218dc18584cf1985146635885448a23170c66144ed89ae25ca254c1d103460c2c01084ed0952170c32086371986482c26b852120be25ca276c637135e38142e18842804305242378c3709ca0ba47b484c90a0a1404010802907a63c548c24345868a12a64fe89eb0b76135c7e643459456135c1a24401829230dc2828a26868b133c793851116050c2e0e881a306161c7c1a286b70b7646221dac6350b761f0c3ec8cb9244e2dfc4e64345971218d44fb8ba5203629c2185c1d10c6a068c1168ba909ae0c2c50e91c314522a62185c1d103462ea426b814909ca18d433185bb0d6633143c383af0992300c23184eb149507463c48bdb143e2e9c0d181d10536)) (q (ReplayFast.packedGroup 6 0x45ee0e0917aa50f10841a083baa50309e422285fca4fb002408752779a66109c2b1825b092e345c93a82711a3d49d60c1805d05723ca47ed86ad0e26003c1034f298012002c79452659a6602d421384331a5a498e7a98d2ea4c315d4698525b9f56404a7a7c4251e9d493e0078202a49b15ec8b983a2a48b018c06880c4a48705e412f87aaa08f09748238d20a2f30d4c8bc523f819e46446359225043a00cc03941cd8646348a0e5cc0b039a072c8d4522b865a348a912c3a9026631aa3e2d1ed1a3e1f147ec920b2447158c8dd520f8592348a905c3a9241310c41cc4ff39fe63d428fec8b91a393dde21f8f76a3eb38148f8c2c71a4547be2498d16842f085c10d8d1d18d647b483e8d2ca3db476c8f1cc6b23bb04dc69151db84ca086c60ec3a91839475e25f8f64a3a710c42198d2923a3123c69751cd80fa47161728d18893f345c24f8d2e9f5300040058fa8a387087468e51bf8252348a2b8c57123ad46b604781708e934b3c3a4926ea357170c2e089e8a353125424586329f2b126c24e8f94a347139c20951998da2464e3758716a0b718f482d517f803a0e8a8b1c0df0d594576025810ca293014c086506782fa419a89fcff908a144ee16f8c4ca2673ebc20b912d80220e52891ce7d1d4e086467a512185c218ca4adc4d709b6229249dc93b124a256a881c5c504853e260728f8899ff0ea41d28cfea203137474a4f8182023e0287fc5d11e7d3b1604183f69c1f136c7624d8b9b16350c0ab8e0e9b0b1b447ec8be69a83055c6a04c97992e3612876c15503513f4e2e68fd2a1cf17342ac4f7d8a5a3df286bc6630b7a13843e150b58cd63daa481c4db09ae240a859c2270056053495850ad85ce18ca852c4db0f8542561b98ad4950330245408c60a0db124c09c504d888242525b3c3a907562d9a7c6c3c30b6d2d9e7c68c5c95030ea462e49b192862a040ed89b0940b46b45b38a04a0971864156434982b20d22813c63d0b35406e0a48ece9fff2a4c85a4ffda0962f9a7fbc3fd019a10d422d4f758b863dd27c6cc5700aa3e327e6c1bd04ba080a593cb270202239a7d9c6c100d91d463ac87509f63102c87e4fa18a3e47527cdc0d504b123b608088ec9f2701248104f8d8c7a40827c3c65505b5192e2cd865a8ad3192c2b44f8189be3dfa7bdc59109123dec16686329efb38142c84f7b84ee48927bbc35b09760f620e7c1cf04653dd60ef85489edf456c89b43d78b3a0edc1eb8f0c9ed707742a4489d8bd622727b4c5cf0ab524c6498802a94f3111c53c4c038792300a74cc64f0a1a1a6a501c1951405339e32685eb0b19333674c8ce719993a6674c821b043239da74cce6f043a3a62392cecd043a1c922d2c6410b861692649c4ef19253d560ac8037010a17146374f3d888e409a2b0c5cd0ac13ce607580ef09893c9e13a8a7c9a7305640a98d38983b10c460e4f2582f21b8278ac1f70bfa111c34d4f0f9cfa3b0c10b8ea69c231a8453a869a9a8b18e426f87c29a7734ec0ab81531a8934ee69d81591c2136166c28d289aff35fc68f45ff8bfe42b43004d8182aa36026c4cd8302aa36326c2cd8f02aa36126bfcd7f02aa362249ac9971292077c49a4a8d83b2076c54649a7934e28bc0ec89c4934f07740ed89a69d9b00cc766471584361c52784c0e5027d3c1e21f84bf24593c0621f922c83e315540f847258e4a0a1a770c25f1f653b3610e806c9d9300bc0374e7b875e130a716c1550072021a3abc7570da9384e02381ef03d2173c2ac4e0981a6117c8468457086a106a702c1c904e208326fcc0d11fed004e006801303e537de1a7887e9b9f10cc21385148583017402f82c09b670f2487f4d9d84f2084a6b4c4c5099210fc1a786bf256115266b4860b0a9135a68ed86589a8f498c03948798c7621e20f8c05503e134de31b91bf0c16182473c4d118c86175c3404ce58c5a1314264835d10fd332632786970a06331621f83d0998711bc6574cc1879e130a65fc05513ad2d5631b8b54997b09741cb4cb9933e327e2de897096eb17045ba4c9b845e08940104c018312035c7e7407180b601c25fcc57b1e892fb60c2870e97cf10a41a3839497cb03840ba813e978306140874bbd98de43dc3f34bb581a610e25d9c5b320492e960a4863105d12e4e26b8cca82bb47947bd815c971313643e14b7f82920ba25bec3af0b6d2dce2d983d2968b04048f24b33874e3c3a58dc46f0a06128a58ad1c50cb10d8e01b83629607108c9214af784c20a2a3c4c09b0f110fce2dd83f28b4713942d149098b763c22480c90912012bbe2e88d3695ab16ec9044ad38b92327a390c4e50e41289e2e78a26802f18ec00b43b180fe0ec208ac05d0229225602f889495a305d47c34ab982f243b220bc05d1c25105620b867908292aa61d5803500dd1c5638a86c700da00141014aa7a4860ea437681110022000c8734a9f80fa3ec254cca99047b199c11d823d24452a663e186b30e8e3de45b98320952f18dc86b4a93851e0a340624a8989a61aca53fc053070929f606b8fe894f309bc8cf4a7586120c1c0624a6b834a136c28b4a5f97ea16f45bc4a5b89de1f2a525c08f1ad128e6027805302d124c6152893094374ab40158109028a11cc50d4a2b8dea1b0a2c2c5850c6528a632a858e944f14cc0f2855a828f051c084816e944b0edc6d94a238056) (ReplayFast.packedGroup 6 0x9ce63e8d1f08e634a408b8d17014a09d4699856524ea09cc6924c7d84e22c8468c80f5004e006400f80251816083410789890ade34c25e0c4731a52037408b8d1718fa2f043788763194a347c0c280a524461ab263ecca51a3e0ad408b847309d62c8468c80f5004a31f41084ca5822e345c65282b91e823492652c4731a5232946998565022e345c0c280a501ba3ca43564f41964247122c2c5851a49365693a8d251a460c8c7fd4ca5822e345c0c280a501ba3ebc5fccb211a32009c5fc4c998aca085c0094bf980fe34ac22085b3029a0f62009d10900260e6a590c01f022e04ec0138019255a365254fd02d1a55201618b8c5288e7201468f8027003e006408b8d1708e60ae469292ad05ca3652402d29f08e51f9603f8fae88e7045c68b80a501ba11cc20f8443087a34bc695818500fe1ab2239c019164234b42398f4118d511ce3f28d21004e11cc1d181171a2e03742478d2f030a043c3768563022e345c0528c0b0e2a347c053858701e634cc68c8433153d1f965908d2d003e044c40280d90fca065c9324b21a3a2009c1d1856308e6045c68b80a501ba302c0c284250d5a01f47948d191a3e03cc053489597f234c2402c269022e345c05280dd004e007c0898c0b018a035468d81770d5a01f468c80f301ea15dc69846fb888610f469784ab1a5516168678d22814f16042c48632814b029412d8025041a02940538d3304ce4a62250c3a923c5029e12d801f014a009c00c802518164ab4239820f0afe1612052c25b01ba009c00c801f0226347c132826304ba34cc6928d21014a03149228c6b255a0b9468c80a7100a34748ba85fd1a5e128423b83d91a5640545158ca48943302c2b88d30814f347c1318d2505ca009c00f8019255a09946998025181616c40538d2f08e6367c25080f6814f347c1328d330b6634ac1318d2505ca346412e8d21014a007c64a8d1b0fda34b405680a901ba144c2558ca524921bea052cd1f04ca34cc2208d2b088a34a41a384471a5e007c12e8d2104c6349405680a7014a03740138019255a0b9468c84ab194a1bdc37d876d077a16744028d1d037a1aac01991e28fdb099469981130876411a39ec17b1e9d0be633e8d1b02ee0ad46908279022601ac06d8d23058e3494946831905f234c439e85750d8a1cfe8d78fb28997060c02e86c10eb2002400887ab04c6097c68f8d21099631ac8dd85630b0e1f5469444cba0c6381205cc183082e496c605806f075234a469880b92351105e0c1805d0002001c0018033021e347437886eb236a1d8c2b187d51a52161c6998357884e099c7ed41ff84d2434a0fcc44f07b63d2c0ccc4a509f5065e1378fe88327098c0328d1703060ae492b831705f21cf439f86eb24fa415a08dc4170729044e8f1811b204634b40cc8d290226347c06083ab1a4e34c47a2848f0ac615cc24b8d2f1a66345c8e9826524ea2a7c69281931a31046e8118d2d0236109469781990317123c694411ba04634b40b9818b1a36046c69281970326066c68b91811a5e3f8437887810fe5046e08d81991a5245c40898d1f04c649d20e5c5730b31062e0898d1f02e6062c0c4818d1a2e34648c08d2500fa098c81d411b8ac6072c63581331a36066469490231a5a044c68f80c1074645ac1a683571a56105403f91970236345c44a8d250326066c68c84cb1a5e12ac59041cb8ac6066469490231a5a044c68f805f02e603040e583a322d60cf41a68d2b1a4e01fc8cb80351fb61d541bc8d310a7e166a0e5c1131a3e098c0ff81f91a4a45f40e541998226347c3f68d17032e349413181730322346403e90231a5a062c68d81991a5e017c9528c6b0752108c82b879d1fb63f6428980c1017e326427e52a58fda049c68b5295874a42c264cc399193219f42b186011a651fb68118d2d0fda346c2118aa723c51fb68118d2d0846044c68f8189031a34643f68d24a3a710bc8e98d28a41f1bb408851d3886610ac6998d2b06aa17ea869c24721a545f67d58074a2e3125c68b4fbfa2d634aa0e5c19703263efc68b41139c0a483c8be8113252a34a2089d17123a602fc0e5820f20c619542c08d211a4634cc13081331a360ad4089817318160b1c1628d250c660c643f887230e760be433f849b1a5d4a568b882b50266346c8e98d331a2e4a5494cd1f11a4949860e5857b041d45f668b917d1a66474e0e49260a2fb31ac8e99299006645f468e529982264a7c0b9929900da00248db529980b6044c0b9929f1f8a3f0c68c8267032634928b8c0bf041a02cc8b84113a3ba044a8fac4311a65044e8dd8d3118d6016c0b985630aea15ec6998d290862044c68b8197032206646928d191a5e099c33f807d0dbd044e69885751a6615ec6948431022631ac05980bf041a070468e821d1a420a5c6358d23043a348419683232532346a089cd291a66158c0b982b502261bc43b1839b001a0044356826723ea3492930c0bf24c2083a950c4971a514a6694c929f856a381294ec45f1a594a666988d25253234cc94a8d290af646ea94cc57523754a560b982670862105c6849223801a488c1cd517d9a6231ac05f81c1246a46bc69485630aea34cc21890e922fa349a7dfcfbf1a313ece7668d1c83e7091c14a400583e61eac0028fb2a51b097c1338d211a66036421d9040a5131d7c3768112a0c7034413590631a45))) (q (q (ReplayFast.packedGroup 6 0x1fc2b18fbe80d30014696818b00ca34a403480bd000e347c12e91dd18d6016c089834d02823f6c03f8d2b087a46140628d2504ea49dc0328d2900fe34ac21e8f448283001469680651a5201a40898141074646140628d2504ea49da0a0c71323ba31ac02d80bd0316001c68f825d00ca34a421e8d2b00fe1b6437a821b088634bc8d3872305160c5c0618113039a34940e7867d062a0ad417282011a32003c37d8140839f02f40038d1f04ba4774635805b03160194694843d1a5601fc3708743043611146998f37046a030c60585e70b3a122c24a81ce839b02f40038d1f04ba4774635805b00ca34a421e8d2b0436110c69791a70e461fc40e64271806a0eac039400580ca34a421b811300d200148c28272800b09c4695807f000a02f40038d1f04ba09c4695807f23ba31ac02d818b00ca34a410d85631e8e349c01a8fc2800b062c05e80071a3e09748ee8c6b0436016c00242739a4a060c0c3849e84e30194694916b0ac6001c0328d29017a09c4692818b1a3e097493a917084e30194694843700d2044c8c2424b891e345c0c28d2e8317107c0c58d2f084a4a720c5c065031507b6950806580ca07b468b8493024a09cc69741ed80ca05dc0e64197886a1ffa03ac1971a65019605e80071a3e09740328d3308623262032c065032e34b2032c38f017a001c68f825d23ba31ac10d811323b601d41d484231a660e5c2b18275018a019468b824b0ffa07b2125c1831a4a06148558d2e83db016c84c400784e2001a0e6cd1b032704d4691400780ce044c0038d2d1f9e34ac0e681931a5107360038d2d00ce044c8294193800e34b493180071a5a02f40cb8d33032609841a3842900fe4774635805b1fb63f641cd826123ba31ac02d91070d82158c39f4193839a348a003cd31017a477463581131816498469484232372158c2ba85790ade34cc1308193000e087468e8d230f8a3f0445c82c90bd2179469282c51a2e167433f8633030634bc35a8d2b087e12ec8144007a3ba31ac239802d000e00d401987d51a4e34743b0855503821c9c80c81ec8327477463586c10eb2482a05ecd211a6202f40c98d1f04d649820e6c129030a345a0c9d1dd18d6064c10c83248327348405e806904f2044c69190430326107c221843d088a34746978d2b1a6601fc91c82651f4e04a49108d16832707cc69040bd832602f422f4193817a34a413c81131a5a064c69590432082347c12580651a2e477463582f90d6a098c0e642f982ee060c20641939a5a02f40c9824b8226495c8214193817a044c8208d1f1a52108c8ee8c6b00b6092c699826f018a2ecc33e830303263492125d1dd18d609942c2821905f102f669480c304960a5c3ae841f04f2128468f80bd1a5a16b46998447088212dc6978d2b1fb201fc65581cd839a34922d6d1dd18d609942c28219048e347205ed1dd18d648ac68d841f018602f402d8113032e414421a87ed1a6634bc695817b00fe3f5a2c2d1dd183a31aa25bd1dd18d6065c2208a9f1a59128613c841f094234b48ee8c6b21d2349c204845689434774635849d81723812125c0c3052a092c0618297181632046914473875201ca206c40d1a4909e62b18278881b0c9c68d43fb9ea245cc8bf43259a420be668e81f384d207ca13dc423074a421203acd291a3e0974030841f23da34cc22084471a5634bc03f834709423eec0bd8d1b026631ac5f387630d9601d2139c17b1a35080e39d90f28173348c15a82c9058e0b1468b80b91a4906f6297855e832f499c0698c6b032e3484698843b1a46094c1398d1f0436097413c85630ae634a42cd827b072e0e9c69385551a3a06f41018fbd0d823b3213dd1d31a5e007c8f742798b3234c2139c0b50aea084c30082c905f2345a129c0d724cd085e1a685fa832f10ec07ac0d908bd02ee0bd91a6814b03640cb401f9a3631ac00f80a51a4216140348d29085234ac05680671a3e348c05d80b1083e302c15c90c51a3a0a541298c8d07f6117200fc113003e09bc82840a580ce01a468f8d29191e10a46928d2b0d2a103407a401f9a3631ac690801f083e044c06280a51a3e09cc17c82b51a3631ac00f80ab083e044c2878217094a460468c8059202509ce69885750429085e605840d1a5610a469485871f2a083a052c01f0fba323c69182b51a4a314c19280a501eb460468c80ab109a129402c8110814b1a5420f8113018a302c171840d1a5610a4694884d0936127425b90d10c6619ec2d69230803f09e413d8d1f191e3492009cc0b004e11cc6948b211a3203cc07a8013083e10c421784291a6634bc69584bf07b216bc319868f0819004e08b8d17014a037400f8113178234bc13980131a662fe422380c5042e46441618d1a842f31f410b8d1a98fb11cc6948c7d1a3e489400f80131a662f046978a791a4232940998c6b197a158c08b8d17014a01745fc9099030642ac6924ca5802634cc63e8d1f178234bc00f82171a3604cc53c8c6b0436348210bc0131a662fe408b8d17014a03741614013978234bc1398b211a3211cc69481171a2e029406e801f0226004c69090611a5a085c68d8177154e31ac922843f0fca34aa10bc2730026348408b8d1718fa347c05284731a5215946ca401388e634a463e8d1f0aca2f046978273022e345c052801f042e004c0bb8d1b0266413c63591db1a59) (ReplayFast.packedGroup 6 0xc9494d41bd8b8e06f2265c50309c6481a260c503096f11bc8a2445188461142250c757010d127e2e181df0f5e1cac8258544893b36647198d511bb23a3474783e1177912168458b2b06da2d3a221c4d922ed105e2118aa6881b1a5479e43978c7a2bbc4fe40bd8b9a06f456981c3009a093405e43358bea1a5a192c6a1066e0cd453c8698804b009401490a71fa60e2218aca4d148a0dcc52342f992c20be41b5896285f3200c4b042d38c9a1a6a025c16d009605aa165c051009a05ba145c05b043609747e142898d6618442a140ef81de390213cc0eb029d06260758189029d09ce9488b5a84c7172444c424b8f5e1cac9068544845b16ec5aa42078c763c72100ceb91d22086468a40f19d9e0bf407891bb05b5046608c82a31b9907b61b98022839b182495b41c988223e1a0a0c43f2339019e03381408327173c2af418b9eb248ba089c10922dd02f604e80b5019a3dc411940b181623e4406b8cbf083102e62e485d1004102b696992c1172101d63328639045901a62e8882e80cb18bc31382d2803f10940c387aa802719cc0b8400f819609248cd400b812e288a004c3c30b9243ba002c4032365000e00182b50016381468f4003a3ba064c00180050012348406d826100e900260078d250016347c00491bf1a2e477463581c905ca34647e2802d0066303c68e400f800a0364696800b1a3e00248df8d1723ba31ac00180ad0152099c20b8d3300da1b04265886c8017348c001825d1a42098c692832305be46fc68b91dd18d6002c68e90150d821b9c00180a90dad002e00182631a4a09740058d208013000c8ee8c6b0012347c12e8263043234846928d1d1a46002e19180648013000c8ee8c6b02260024692825f251a348424e8d2c8013000c056801280070014004801f1a52002c00180b92321002e05e8d2123ba31ac10d800b1a3d000e00491dd017a001406d800f1a56346c00f8d29237e345c635818b1a3e000c36086e71f7a45ac2b1924f0221003e8df8d1723ba10b4215800e8007346c0c58d1f237e345c8ee8c6b017a001406d8d210012007c694806d00d2000c6938f470ac6483c38a418b8316001405a91fd23ba31ac05e8d211d9a1b2439386c10ece02f4690818b0012007c6948005042a3cac2b18d3315ee0a243f88317046a349424284110cfa16742f1400b817a348400491dd18d6002c8e140bd8012001406c80bd1a59062e00482b50316347c05e91bf1a2e00148ee8c6b1a5a464406c8d1b0fba34820c5c2b5015646fc68b800523ba31ac0058d1d017a34b406c8d2124823b3205ec01f1a5202e621291d0803f46fc68b800523ba108c218842f1a5a4644007cd33003e34ba005c1c1000a02d41078d31246a15d48fa8d28801300240058d1f001e004e8f891bf1a2e001405a91dd18d6084c7ce8d1d043a348469880d901aa15ec6968d1b154e34a2007c00f237e345c0be8d1905ca0022007c0090016347c8e691bf1a2e4774635805b1f86000c01986ad1a3a0ad40f6400b801246fc68b91cd001605f48e2400b801634848df8d1723ba21c4635400b801600248e691bf1a2e001406a8d1b02ee4774635805b18b5002e00491bf1a2e00148ee8c6b00b6086c10c8d211a62347406c80d51a5a346c0bb91cd0f561b0400580031f5d002e8ee8c6b155201bc69383a90aaa01548108d28801346fc68b8005016e4774635805b1a4a060c0048d2101b234b40098d1f0572431469880bd1a39002600491dd18d6002c10e821b031634740e08d1e80174774635805b237e345c692818300163f6c38986eb0172347c15c81cd001e486a05cc00923ba31ac05c80331a3a07b60e08005039f02d410640b9a37e345c692818323ba31ac02d800b1f8501a68ee8c6b006a02e2005c0091a4a46fc68b8005016a000400580691a3a070c0c580b90d823ef40e688b91a3d073615c82008317001405a91dd18d6086c1068d1e817347740368c6a80d300248df8d171a4a4774635821d0026347c15c881480273814004d1bf1a2e34940c18005016247746358013056a01a468f81cd00fe002469581c9039e349c65f8d1d017234b406c81ed1a4102e600981c900fe34ac00280b1197e347400482b5237e345c8ee84490172348406d818b0d821b9c90d418b800a02dc0c541ed821e3eac76641cf839a002400082b5237e345c0c1800523ba31ac0e78d2101b234b41d591b700dd073e0e6807d1a3201fc6958009056a46fc68b8183000a073c8c88d1b0ad6043a0e7c2b5237e345c43691dd18d60eac00280b718161ddc69891bb1a4615bc32a82c50c66114426083db1395073615a91bf1a2e060c00280b523ba31ac02d87ab1fb61b047ec81cf017207346908d2704e208746988d1d246a46bc694856304f5073e00291dd18d6016c696919101b2346c55c8d20839b46fc68b818323ba31ac02d80050f561b0405b80b10026302c22480b91a42036c69182c50596050468e818ba47e22546944141838245e205cd1dd017231aa05ec0bd0f563f6c35686c10e26000c0078aa900de081c69383a90ac63d1469440bd800a036469691bf1a2e47746358009021e20043768d270d8e2aa2034d1bf03ea3a0a032c2470525001e28984fc800b00140328d2903da092a002c0051a5a062c0328d29017a001c68f825d23ba31ac10d80691a4e00d41d580711f52)) (q (ReplayFast.packedGroup 6 0x4cc0978e0504f6423409b83fb00c642041678587059a0ad42c080a71d86359c6d88def1c9208dc87c40a7985a029c24e427b826e150c70241cf9ace0564724411b884e10cc2168f16821f0e241c285cd1be5018e03180470382416c7a881cf016a46bc08783fb0b0234a41a68930821f011c0e0905b039e3d4405a91af021e15d4694865502360a8c866411b80c6011c0e0905b039e3d4405a91af021e15fc0f785751a520dfc498410f825e043c846811b026e358208dc11b021e27f443a80471ea202d48d780630382073c2c5856f056a2f9482d807b04f6363c73080df084e1ab40c18da71c9909ee08d810f13fa0174023908d0382073c7a880b5235e162c8bd8875056a05dc13d8dc11b6a109c1f6803b1a421fe213dc17700f6037c5de86ad084e365208dc10f13fa011c7a881c1039e0ad40698be5211a35bc72d812f1b7a348487c410f826e011c7a880b5235e07040e7858b211a034c8bd810f1aca011c7a880b5235e018c0e081cf0b16416c5f280d3056a15bc43a917b13fa043c097807b0236364473380df08621ab46d38d96823701ec5f281c1008e073c15a8f5101a6423408d84311a4235da08dc1770d5a037c6d7410f93fa21d40238f51016a46bc0e081cf0ac60ad403c8be5211a1cec36e8751074a09ec08d875f0ec21bb43cf812f0ac60ad400180df0fce043c6a581830bd21fdc5a047518dba423409b8d5e8dbb070402381cf17ca3d4405a91af0ac621d44fe84230b1615bc32a82b520b601ec36e812f026e1d446c680df0d5a060c0c28e4b1ef639523a8c42302ee1ab406f8daa8dbb09ec3a8875b0a7e1b3c36e823521a91cee023812f056a07bc29f8d190006350c6ad873b0fcd3466211807b0ea238f46d2817722c51d461f6803b074a0cfc13d875106f127f60238f51026e27f40698deb1a32011c7a880b5235e07040e7858b03de155409b89fd0caa074c69382d5053635641d28de69ab32d046fd8a4e9a4f018c0238f51016a46bc0e081cf0b1615bc82d8da69a3327f409b8de890eb011c0e081cf056a01e45f2908d1a3221d411a8d27024e3562693cd2704c235cc73090f9025e3702693ce3f1aba04bc6934d599c0609846f14d1990ea02a40238f51016a46bc0e081cf0b16158c15a80d317ca423411a8d991ab235dc68c812f03de364c2aa80df1cae1cec0874d19a11a2f940238f5101a607040e782b5046a35dc05a91af0ac604bc15a81ef0aaa346487c87e71ada1cee39d86f09a33000c6dc8d1904f535de7338d77025e43e46e34d599b32018c0238f51016a46bc0e081cf0b1608d42b782b500f22f94846905b1b4e09841338d591c7643e40978da29b3336641338261024e011c7a880b5235e018c0e081cf0b1615bc03c905b1bc2369e1668d2e9b33049c09b8df093fb011c0e0811d039d046e0c2928913f90036899800d0235365e0bb81831c9d272e03e8fd4897712ec21f89ca9b2b3c2c1f68d729aa328841428b1e8bd3109c13085e89a670a1450f4d3188420f842278ff9011134be50b89309a5b18cc695c47708ea00aa694c04703de14b47094d27a1f2369a692c9190b7a23e22c5c1c10b1607ba691c42708a9348611a8874903b20748a4855e9a3f01340f74d1d97f62a748078ba89a372be447581a5166928ae0c48a2b00d921ae31d84df020221aa5eecbdd17a92dce2208b7281ef053423b80f687f749342bd802907f602d41074d19a1f6435268bc07d1f911dd67b88775228933a60bd81851ba5073e0e78f5099cf141489449bb9f3e252c0ed81dd137532f608481689957109c84b4a798d3229e434d4ca58a6a46a2036c03100d932661498ebe991f1b5c5fd4c8d92c641145f34c7d8d424952635ccf709b6450a62dc09b0ba2399260ec5c30b8227923c6c78d1d112bde57b87d8981f183c92e4c0b8d361ea42758a6a97f317ac8774be5819e3f423b3c5c10ecd2f065d085bd169d2ece2cc8876972314b40c94b558a4e15a2590c5bd14b92c2e7b6914895ef1e147444aa7886609840bd8f36953f136c95b48c989ae2322526ce090839291e2968598948b2f6c674891c8e8724545458b971d962fa238ac17521d915ae2e08714854f15ac3a140f1854e03c24fec42f0731277e0bb90129343135c84f416189be05824b1c429250525861ee928691e3108c94a48e38b0e4a02465c0d11fe522e629a8ce680e700bc039489988822eca0c4c15317c905960b28188912b171c85c4871819a3ec21d9c63907651816332860490db19948c4484d8c723aaa397c5bb0e5d10062418400905f170c465481589c62682401c4d113bd20062848ff48fff10dc83542b7856e1c3a3fec5b7088a23c23f8c0c921f9027e064809e814f10f48b5848b014e15dc32d47ed80a23e2a3eec1b106650ca6194867a8dbf09d42d9911a8cff061c33f86de8f8b49e4774421384ee084a3d8c4d906e63dba3b3c6350d6645443d8860b24051d766cb865e8e8743fc01044bd8c6218a494d84bd1ecd1cfe8a886590c22484a39dc76304f51c8e23291df096203e47f8471589ba4162389c5d10cf51bee31e926886270c4c91446d797e2175c5fa46b589c617341e2837f0835179e0bd81790fed1796585810111c5178e2e290a48b5b16dc13a86008b0b014c1c445798a3e07b22b5c5c91e7d151617e85438546452a27ec303064b) (q (ReplayFast.packedGroup 6 0x1ccc9174b4789aa2d1a6d3c6bb0b7e040464489c889c3138448284dd11ed138626f84e11699365e6cb890709b62e3a6cbc4d709be244246ccac5145e3b2c46c4d7f946a356e80788da9a8317045a64a03829635042638631140535060a584c88b1318942c44d399afe34e46a08e0c946319145184ae589b22ab2532cd9f1b4e2d7a441c88314ca137452b4ab595ca2ad426e8ac295cb136426b8ab091a3234426d84e11569271e6ad8ac309b6234a33fc4330cfd271657289c50b76271a572c5bf0b862b92578c0510055234646884d911ad256e330866315e1228e6e984df1145240e4818d97171522a6454895b12e938ee26f8101201511ee23d8c88841b030c1064e1b8d3235660ca8d588c1b38443064e1394e239d45674e118c2611fa454c4df09ae22a26adc4df1fc9204614e86450cc619748078e7523ce1f8c48a81d301f21d346ad8b6b10224402704c36b16d511ee23d887893f33c7c89584d113f1380e1bf90e69bf32c8454a4df3809a01440b848c9903205c2462c8c9118a136c5324a17805634a450b4bef97de16f45b84df18a06438a6f1c6610cc62fda6f0ca5d152a0edc53d4dd99dd613ac73d435186a23a1a6e9c96709c22292451c4dd114537462a88d2e9b9b190c5f94dc7931e135c4be496b92d625f26e0c6a30e2520f631e852f107936fe339816c93c3069442c42d78c5e0b5a24ec62f09390b5e31382d6893b27842ad42d785ae0b5424e89b4837702dc06081ba9b7303e46a1cd431d1536d615191bb05b1369e26e8b8a92d7135c26e896a9b4b41744a04da3816602dc28741c985460bf47678e07039123fe86b87b111fd295632084cf09de2952464c4df1191350e7f1925e83c70b740f14c37861a3a2a2fbc4ef186e2ee22fac4471a850c962fb85f501890c1618283249b3f136426b8b4a9b332e5c3a18d979206137c487447188e214e2557caab165a2abc3ec872b1672293c14e82ad03ba25926cacb3d0a42417c4b24d9383ea087a6c8c3cf0b6d35de04d84e702d9196e702865a9ae704048f348ed89ce23b2557c6591fde191455745ef8bda17bc0624b238bda48cc21e90ee8aef381c16d435986b215da192c65105ba0c92484cf150d311eb63d687bb1211239e32685370c65239647284e109b62c8a472c8e709b223926b7c64d0bd61a7a6b6c50b0189358e6b183e107ba357a6b1cedf07da358a19ac64f0a160cd26b4c1d31ab5357678291e503a603e46ad48e9879223a26add16f21ea1e7a65ecf33152912f625e8cbc9ab3308c0a782ab183d1ab6212818704be425a00ac0150d59343600a8d0c9a5b00546964d2b802a34aa27ec01509f934be00a8d2e8a8700542a147ed802a1fb253cc01514f11ff600a87fc864b00541924141802a0502012c015004903be00a80ee8a6f005429b4539802a14e21cbc015072d002e00a800a9a9700547e74d49802a45e265fc015197d029600a80a49a8700547ff4d3d802a42ca4c4c015131134a600a91309a4f00546cf4d21802a384268dc0151e4d2a4e00a8a9294eb005453a4a7d802a29f268cc0151ad1300600a8c00944700545114a1b802a286a40cc0151031275e00a89d68d7f005435f42a5802a0a92687c0151b7d340e00a92ac992b00549584c67802a3f4a631c015233d316600a8c94989f00548824c19802a413a60ac01520c12f0e00a9050818b0054062402b802a00aa5d2c13b18d52cb65958b41174a2d0459c8483166a2cc44368b2d04562cca5d2c8eb201e293a599c5bb16792cb62e189d8965317447b1460d9f0a18348a847b58a064762011c4dd06e61d84305860d0f6a008a2b5c56b226d2c9e2a08dfa91db026c3c4816f075e2f0a474c5c917f1045e2dd92b681ef0aac08b80f68cd32e942d14593888e41ba18ac6611686340c18a86631652120c4748a95020219a218acd03062a140c60a4315862a14bc2e38d0308de193c28184c111da1a6c339859291db340c327846f062a14bc31e91208b27130c2cc91fa862b340c2818315189e19cc3278131165a1a6a18acd030a0634643398e971666340c271838309ca115c2c98c6718323164631864f0d360bac687831515562c9c47685131a7934666818503189f340c6278c158c9a17ac60a869e989f164c32792050252313a660c0151a5633040154d058c662cfe00a90748cd319a43318667152a47a459f4c159a0a0c3416f8b2d949e340c2418d0f05d6341430a8b2d01f20abc39587471a360c72596cd0309063054595810111d523b64768b2c9a1f2be4682c66519fe2cc2681c665166133fe28186a899e7138c82a4cbd99e6130a599c5eb2421078e18281e2962b051465e4ad9802a45041138d2a9513199479d4a5181aa340a502c3a71d5d27f63048613162926c60e98e74929f16f48f0472389ae13bc3914931874e396a43ac4230729213625283d08f631994544479f81361e1e2e882588ec317043d8475f82f606a23a8c5eb1c351cee131862d22891b760db87868d5b08c469545e980a6294212ac2551a1e2ccc789458b8c8619144a745898c5e18ac318858f15b245b212ac25519fe34122c0d1bb116115fe42682af0c2a186c6e845438c7a4a5c6cf449d8a6607042ad43fb87c21f4a166ca05136109ee13d815702aa364213dc00302a63522053c1370b1238140538df9024e0bf415182d4814f) (ReplayFast.packedGroup 6 0x191432c87d90e56028c91788ac81f72d144bd40a39176403c4f9405780ae01043228a95053a372c8f340578082191402b86590fb21f8c395874d0146357454a40a38082191432c87d90e56397c07d85cf01fe2d845a684d7152a39d405181d30cce057c6cf8b588147191491380a30cca278a07fc0ff0cce03ec2e78041152a39d40e98bc102be367c5df40ff808204f45c684dd01fd04f632284d905da03fe32286590fb21e140208a95244e18341b5831481f7010432286590fb21cac72f80fb169a04f454a8b6109ae2da432286590fc21ea414e8b270f4603fa09ec04101f62d3432286590fb21cac72f813c81f7010432286590fb21ebc3ed80fb17962e342e0837309ba0a2207dc04101f6191432c87d90e56397c6a08a950b82221c444866709b2191432c87e10f521f643c8872b1cea479407e810315b22bfc23287a310f20d9c1f583e3037e1abc500910d0df241da176d1511706120c1a240fb89b2010432286590fb21cac72f87e10f520bb43b080fb1d2a2a52176c6450cb21f643958e5f152a191491380a309062e0a150c4e50292339209ecb6109ae2da432286590fc21ea443680ff95b22bfa07dcad916b9028e32c87e10f523a54556871f15b22f6202bcb190083028c02086450cc6365c02b85bf1b4e26da051c0410041015e6cb91508083129c020813d0802028c32286590fc61d343f087a90fb21e1437e87d707b6198c31a887d00ae2a0c41f88cd14d60694777831d14020bbc17684250dc2425c3d084ff08ca3a243d180ff01f60d947dc852b0542187202bc63d0ba2191432c87d90e5639d48f28b4503a603e40af890d09c6015c6e0415f88ca1e8c43c83610a3a157a02bc64f0ba211bc27180f71be24a5c1e2802b01320e0452680568147174432286590fc61d343ec86fd1b2e2e3c4838a6d034a39d47c1914f03a60bac13e8259010202640af813b05d23254317837f01451006253813d080211e241bca6d1d1229ea23cc6450cb21f8c3a687d90e56357423c8a6c90233a2417b80f911d911e62e88a83106e29ea020c0411022191432c87d90e5611e466c8b45196511e632286590fb2198c6a291511c9e191432c87d70cc611e414e88cc808320443318ccf0082465242dd08d19a1010646280411205129e42d84a70cc6191432c87d90e5621747438a3d12ae274242ec6450cb21f6439584a70cc6273c4ab8a3a90b7216c32286590fb21cac470485b827a2174200885a90bb191432c87d90e5628ec14e91e71e0a03e40e98f1290b717445888837161d204632286590fb21ef409e85111021100623785a31a1e100241bc4651e3914a629385d70ad111b62de88fe86870a746b9413d827a0d0c331864511e620dc7739151201e2bec2df88b28687008409ec13d0cc6191447991511e4e2c8209ec6630c8a04f44418b2122a104f609e865d0fb21e143eb8e7503a60d0c57d846d0a5a064c1b082f71b3e2d6a236c6630c8a0cac8a88bef0a4e39ec6cf846516b50d0e3318bc10656465209ec46d0cba1f64395834315f62c142dd8eb714b20a7473a91e5007a03e407e85bb10b6217433581510cba1f843d487d90f221f5c33186450c6a2b645ab84650c3a14a429585a10d56443437b8ad102792c1657d86630c8a4654743888300822d7a57dc6631e650d0e331913d232a220c020834288db198c32286590fb22bec23686350f863a1c26e8afc95f7198c5828afb0b7a13648a84d9f8b9e18f46cf4837906e45425d6c38100552e067258b8109a22eb2799c5bd09ba4652795c9f7245e2602794c5bf136d369e3318e950b7e369c45e4f278cc63a542de8bc1201e23e2773cee723293ae684690db04b123864708a41168a2c1a6e2c6631d7115862e68dc50ac1255e322922f12ad3c7e0cf8a009e3b026c7144e5f9cbe2a5278bc6450cc645426a0cd41172920562e6837f102925660ee8f04917f48bc45f487d90fa4454407495792b23a1c4ab4f13a2de3c2e528879e9b3f120c3519252975f219c4eb80688687367c5c540418c8a19643ec87af1bfe2b543de85bb0fae1cd439586631d2a0d0c02049a98cc64ada492c9251276076c4d44aff975e2edc0118b58894f16fc4ea446d8b7a2bfa1a1c5bb0cba1f5c3318645053a11e474a40418082446429086630c8a0a748f281d710f20b041a180e30d5e11b42538e369adb14346b64eeb874e33d2288c5bb0a213ba62e284dd06d6183276fc5bd15751446290910f06c2144275cc5bf2149001e212800698cf380c6334eaf89ca4552701c5311c0538a626b8e28953318ec54c4eab8cc64492144c63705113a3602d8fc28163024405843d7894a0f5a743c4d722a10396072906699570984655417f82fe3e221d9c36b076508b6331822c85f30f6c17c402580360092741c17b2181001e0bd80069cf718ec7ef48478b8e211a288c5110f11399e7718eed074a3bda732c5cd0ab527f695b89fd170539861cf835e9cb746f48b24e5786a629fa23cc6350a42443c23c861c9cab2b7c26b8aca9c9f2e5c6a2891495832e6c26b8bd091ab2b0426f84d111a92b0656084d511a5393656284d715b9392e5c08b8a94eb22042858a7491db0d844764ad989ca497c8aa819f012a145c2758ad89c833a248af9077100520465f18b17172e20445454e3f9ece38f661186329c1b2d6c2de8bbe9ba7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d4607d801500410f7e4ad92b6802b028c0de8361002a0f7c29488768c272b2c12b8ad687bf2ad45658abb15be2b5c57a879314aa0f7c55645299c0a16642978c1d0ea1028e05186130a5219145a9880c8a5314a407d8613149520364b58cb922a1184e115852981f614a401045dd8b8a2ab2294c0150c8a19643ed80a30c6a1354294401581f618f4272852f037a052451785e91a0600548a084910c6514a64c287b112e1121e45d8a7b0f62297219ac3351695028e07d8cd5008224443098cd716a6191432c87d9053a18d4051836103261474313852d0fa2121c18186a1222d121e32286590fbe1ee42438465175229dc5a74487978e2efc2948bba8147191432c87d90f0a0c5c11a8151090e028c18186a10d523a640da850b152631f2243c80d16b5028e32286590fb21e1466c8cdb06ea1f843d4877114ee121c17b810317622cc41398443014617741fb4a77971e2e1453b8a5499b72f0417b8e0c99b32f1c17b8ba899af03ec4888cd51497010427285cf1496052472e90a70bd234ac68c4cd58456244607d802101f606f41b086131222191432c860d0fb21e14539c9f505ee27fa488c4e5145e052453f8a7291a34b8c53646138c262a5459086630c8a297453684dd22a1184e3228a6d0cb21f643c28883037a0d8423f86130456220c95b88bb936e171452e43438c264ada07dc0fb11e623441a18ba117823c5a1a1c64511a20d0c32c87d90e5634945a28df88687234448888bb0c8a0d0a488c64511a2246448886631d0d32de0808dd491a3234409e8a3511a308ac46886450cb21f643958cb7245e32ee4fa8b45117932de4be8b45115d2346322822b0cb21f643c28a4f14ba26dc7748a6c8bc719643ec872b245e49bc468861522a10c5631a865f0fb2178c8a38771062a4adc3318a95037a0d8454188cd136e29742268ec48bc7199c54188cd136e178c52e4c9d8b9e096245dca9514da2a0c51a866311752dde3318b76992f06c40dc8b5691cb471c8544315862a239495b452b8cbe1f643c284d50a5532563298d268c1b076473a452b9146183429549e193c22792648c47f16922ab45d44a638cca298a645ce110f85278645e8a0913aa27844ec4c1d8ae63d2c61345778aee0ba22aec5990ab926fe2e085c3137d24be60e892e98f719043308fef22a21f644978a970b82249a497c92f0b8a25b215bc185056d31e612a8b2c98ef282426b89f496eb2dd44d14c5b9a5234b2116c5d504592f667ad92b6979714d471e8d6e82d3193c2448135002605a45c6c2e50d352e2e09484a296eb34cc58e4b6d878603123d6c7ad1bfd2da61bf856096af17cc2f880c4958b1a245624b4b9ada34825a4cb4f0b8a27d24b9c97313292d1e4e485c515752c9e1e484e31b66131c316868904c52c662e08b4e962318b42db4ad18b822aea4b9c5c112e1135649985c512e106fe0df84d509be25ca4c9cad1143d21762738c5a88db264c42e846c960b2fd42dd8be895ff487c20d4afb8702157a04ec01b01392b761db860495b334ec6c4800295a317145bc43cb879617c42db480d85ee2d3a270cbcd0b822d8a144c4e1101a1f643ed828888e700cc239468f8d1e33142db4aa1a3562a82562cb3f1b2200aa45bc4470b5922d645a84df09aa27aa45ac8b509a222da552ce63176213445c744f39b9e13cc1284aa396da2dd2550cb6f0b8a2852526c6371f4124c665d8e53075624c251ed219079216b247fc8ff143d28ee304873e837706ec7004a339cda106a4e2ccb7138a390a517c14909ca11d41e784c891df12144774a05975236ec5d049f3816a02dc30049e380c60fca4e8c6611465273e4e785c10b8627724e7c9ef0b8a2d2a4e2c3a71c89260631b8e788f93193c2f887c892af06147114903983a28442e28b6a91ff170c5f448ef9c122e5a476cb8b06d62d7a470c36d06de2d2246cc97509de25ca45dc6451d0d22b609084a28b130e7c2c448898ca614dc2c848878ada46a23b0c8870ec20e9c1d58f02910f3bfc67c83a91df921f629a847090f346a42c747c5992e31fc1d38d3b00061f140aa8d8288e3282c238802a90db49c46db83a71b7921761d583a91d8d207e6458c908f8b36341d38d8e8ec333ec1d28cfc8c7f1d8466844618c7e11846bd8c9c87d70fac59e47619d3e0ea475144ff9d7a3aec1d38cde897312e431944a7894e13fa295caad13010fd612383f489ff336c66a83a519ad129e25383ab07523ab2253ca051d65120e018802f000511e663b8c7b074a31e2236cce1074a338a230c3ab074e37f2200cef719ea0eac77143678f8a0d9c40f8cf087e733d477b83a91dd90fae6e18b4287c711345bc4367a4da0e9467542ef84de17f2176c4e50df50a262368b4711dd06fe45384d11149057e3d787bd15aa2a941f940ff8f3e219c03481c300aa0d3c51140a390b2118432f40418082028c57640fb91b62b2c8078a348147028c0208e548147010456f866301464adc02092848147010451a8041014603fc55180fb027b356c56540fb8cbe1f8c3a687d90e56173456580fb146903fe05180410cc618d432f87d90fc61cac3e1874d0b7216ec4e28aa115ba28bc46c8ac501f73c74665861b01f235a415640a380822ad402086631dbe4ada02bc8ad020225ea020c04100ae2a5432286590fb21cac01080a3245e03ec0208057152a) (ReplayFast.packedGroup 6 0xdde1ba801512060ddc7b58ae70c1a28421bbc903151628c41bb430786860054051824b0d42139429185d324a6188c30f86210a560c1c34a84c31d0a11041e985fd0052460c2cd858e8a571a842e992530c3e447a291c0a304960d0c18185f30d420c5414a80cb036e48ec09883368687028c1818880852f193c71342138426165414b87391e1d0a5e2ca83428497028c182824b002a148c2958973114608ac14b89a912a10a5e4b986450cb21f64451863510e60a5a295c015128a22ac80789768a470054125822b102e148c7b58015049608ac54a8663228e205c8ca8a348a470054115881712262b9c78b8be28497005412589030a463dac292cf751265148e8a38947120626dc279c1db1a6d0dde69b915103b619944d7424b81460c14125425583b22842125c01504961914573424b932a2a2c48185e31421028e12580a304aa0ddc7b589a486ef17045bd424b814600545f540a3802a028c295822b04aa13cc40b8fef0fc21ea43ec87910f0a1ebc32081b50bee25c40ee905f1bfe152c12585230a4a2d845a6886110be0ddc07c80fd24be1aac44186f71c8117de40b8fef0fb21904330861b0bee148435b45f79fde1f64330861b174113ce00a8a65062e05447f787e10f522f34446888b0bee1fdc128851709e6099c0bc8fb48bef13ac2fb8bcc8c37137430d488396b2426c4b4452b84aa028c00a888311c22ab429588a291c308ac40b4883802a24543dbd00f172d186e2e091268b0319145674297931a25bc011897a84ab297414b825486a3297414bca83004629b212ac0151515028e00a80a304aa0a5c5508f751ed624da14bca9d04ab3fbc3ec86610146005412a85a5052e24bc47642978b4a240c30d425584aa24247f787d90f5e220a12ac641135615ac4d640a3802a2fac05180150cc2190412a8903052e454212aca1104aa160214bd01b1cb509567f787d90e561904330891322a2273c2e28a5911ea07646eb40a3802a028c00a825511c20a5c4588351157e1834530435186e6008c8f98a8715c6374c3db4297941a27a401189f684ab005414b8fef0fb21cac12a8fef0fb21cac14b8a110bba0d42484c92f0cc23fbc3ec858111da16944a348ed924e248449484dd224d23865478ae90c1a2852458cf7514e1220e8f98a6d06e629723a8c37314d9186e7b58aad135a13744d540a3925e18d42f286611fde16043ec861b0b4a028c4a1461b925a2b9449345e5926e26647ba894a8b03262c4b684d918f514ae5568f6b228d0d4652c922f156d095612a8aac8687084c8914315836a0ce214bca65216a220a12ac5c3137e17044ac89aa843323844764169985a30e410c8c0881f7095409b8e6681e32a540ee899a802b03c429680fb0326173c00a865500ca18f41518b2f219a395c75c804f045609641128a51052e02cc18a923713f60a8c5978f2102d21d4218ac4630caa0a8c866804f06c20c547578a3902760d4218ac65f0fb21e14479847f17820d1495b41cd89ba0dac0e640fb862a008407d4315837a03c42e380fb002a14ac1b0831506560d0a295c5eb17f20d3c8b48a7f199219cc0b782e52216140c78043438cbe1f643c2834319210c561b0866b1692197c3ec878508fe118c144c2a3165d03ee0788315002a2864296863d01f60a2218ac0f1002a0c5431e865505460c345e59236862b019432f87e10f521f643c2872b11e606f41b0852b19220c5430d926f13c103c62f285cf1cba03c42f285cf1766160403280150c7a1944151830d06a6433464d8a7f012a242440ec25914a2004a2f2cbb3004203c22c0c06501e22ecc351802105da0dd432f87d90f0a1c7c2e792b719b60d8472e45778baa2df213ac651061a48a413a89088abb17145ad448d8ca20c342c041cd8c6a07343ec86590c12342a0e6c785191503c600a8bb3039a23cc078848c8a8b0c346da41cd81e223cc0e640f18cd603c21efc5e514850a2631a865f05120f7a246c48d07be19cc2819206891b0f7c2818e9687bf27f495b86650cc64aec4858b82839b07348a88aad0cc632d41a28ecb12350bf62db84bb0d3d07263ec86591fde3732078cbc11bf203c40808d2481e32f046658df880cb03c400a848d0392173c72e836105460bf4767901b02760194597846306a30cac32f87d90f0a1e4423f8ba1169e3cb45c24065a37616647b482dd00c90726078848d004103c60e485cf06a214b40c980f1051e436400a86550c7a2c2c7b68ecf05ba04643a8814f07be0cc20e4c3510a5a12340e48014897320ac40e44a385ba15121a8c01506a216648dd8f690c4e0bf416e88b086a303c424692a3214e14cc2ae40f1802a18f4078852d094612e42e78259032602541a844b9891a0084251c01501e214b431e84a30b9e09640c9804f06a30d441c241c98c7a0722251c0150c7a1234078852d03910cee238802b0c620e7c25141c9854627ec0e442d78b323da2078c01501e212e42cc811d036a0cec16b40f1891a03c400a42d785ae156a078c6571aaa173c12c82270b9e03c417e82a30c7a46ec2bb8c5b009e39723a8c11d0271123600a88770b32195425c852f0c7a0a8c17e8633091a0b5225cc2dd00290f7e15184b91d9d03ee15189fa81472e2449e4015814603ec00a8041156a1d4440683df0d420bb495492b687bf028c00a880d156a0f7a406cedf15d9)) (q (ReplayFast.packedGroup 6 0xf1e1e387888ed72a1426b8a6e8ea32c2426b8b128b87170c3a84767836a14f23a8c1df13010f8e5ed83e316811d0e2e491450792182239fc53f12491ce68468f5100921072355d08d1fa2034c20e461389ce025c6a74609916e16da2fbc3c700550786358851880af015c0f0800b05be139c020853f0b3631342fb90ff079237c435145f78016197c3ec87850e56015c0f0809b046a0b7c1ed8d670c121aac67a91c90bee25645e486128c1304bc099916e83c30784005804100ae1ac430441e18a7e078455746098016015c02085198c1218b428c46ab813608d41ed873b0e71078632f87d90f0a1aac0f085c313fe2e1c4fa41e18cbe1f6490081e1256e3dd4531473b826a04c48b746b18b92139c3588ed90c111ce667a88e51acd1ac60a48b268d5727e47ba84688beb13943908cc08bcb11bc3ba44fd89ce17243508d6b09f9169e0a2810902d514ae2e483c30876468a1a8c3c71cc10bfe2e48a3c8017015c1a884e700161a8417f85d10a55164e27385d10a971a84295cd6b165218941ffc6a1060607440d1929b0bea1a6217fc057036a0bfa19bc33712ae372219bc17d030237b2109c09104250bfe005830300161a8402b835106720bfc048829504de220217fc05706a2002c3508337042704c43fa400b80ae06d402b83510016026c273816d05ca084a160c59b1899084e02b8351001614fc04d916f046a0c5c0a8859b0262392476d8d67025e05e4383802f19e9002e005802100ad002e02b81b50a7e07ac1a885c900ae139c160862d0c4214d40058609213a165417582ff042639f42f282cd0fee13bc6d242c180ae0d4416084e70286215c35542c180ae0d4428c84e705821ac404887f501f214aa160c35100ae14642a5865f0fb21e1429e853f03d616541ff85931b3a1ce41608e491cfa3be42d382cd1e1e144c2f28a5512551ce602b83510a7a1ce41ffc09113e62c541ff823100551ce632f805706a214f428c85930baa367429f859503d60d442e4805709ce2abc7a88739199a05a464047398fb21e1429f85e504a223645c389848d6317bc2c946aba03e0c04199453d82163ac2005c53d0a76002c51186ab00a61fd2355c53d0a761724273800b0b6a106a304c3c90b4514ae02b865f0fb21e143c888370a563dd44fa8a090e4627fa2d3c5c91e9a02941e191a306c229ca160cf750b86197c3ec87850a3217242c985d50bde169c19982eb0d7e41343e6843b12be22c416091a28b4f17247a680a50786468c1b088d08b2717242db8c9b16d9152e2e4850f1fce3e3228cc4e70792098c60181491406164a234d03d14d90d4629f80a303a60c3c1a884690a9112f60148d7088d314fc47043698462288a187c1eb01450b061b0915a80af015c02082c106d208ac32286590fb21cac7ba8cba85830da432280570cb21f64160854b008218dc260830f118e470453d430f8b8608ac4db42c180ae01042a5836908d20b0411586088583152c02b804106d211a432280570cb21f5c39a829d05823dd43f1874d1e461f64395804112b208ac4ea883118aa0c3c7178aa71ddd11a654e822b0c8a19643eb8f230fb2198452089b718aa38bc54b84eb0baa1cec463436980ae28d47ba8041045627220f0c65f0fb2480495b866513d5075e29f8aae80af015c35881d70a4216ec33181e10c8a417c454919483c316ec3318ac3153e234a0ebc5210b76198c2a583db0c6e12f4322829d0cb23cd488787d90fae07840eb83690f7a1f4439a911908ca11a416086ab1c6e1dac1dc842d0b4d12f629085bb0cc6271c65b84bd0a311ac602b85bb0cc623148ca88c1153e28b225ec1dd1141015e25e86b10456015a35bccdd201e2e8202bcaed0c8a39d481981dd00ad1ac625e867f84562a52304cf75144112f625e8f750b1719fc35844bd936e182454a86b70a9623142e18d370b164adc0ed83610cca250435084e3100212f47b88ad319e6141c066861f0346031235bc5c3118a14fc538858b06de2aba358c9f51d9622f2304cfef0c121f642dd86610c6e365c3e146098c122a547f787d90e562bb44ac899e8aef324c2bb91f88cff282426d88bc8a2f24044668a7b14da2a0c74484ef1006054c28b4609845618246cb8fef0fb21cac3308a97197626da304cfef0fb219844e38a97139117de5d18a7a8bc7098c8a285d51075152e2a5811703a639d408b81d315a215222a5c5d314b9045e08b801512261d0a279caf71fdd045e2e988f309e6178c2a58663022d152e2a588f68bc7230c54a8a570cc616ec54f454ba01e2d32279c8f30ba6005411589030a9613cc7ba91e902022772279c4f31279152e2a588c28a8304041598541198d174e47985d30b823dd47b5858b06e624a411589a912f5174e8a385c10ea2162a291c535131113ce4d5852309e5162e31a873f0c1618248ea436d8b821d9c1b68a3a8a973dd4459452b94423dcc57a45238b8617044d543d7820247a21e5c53f15450dde29d83ca86871344358430784ce19fa058c4e70161092e1ed83d6847b19ac11e41e382fa272a051c0a3060e078c125430781460c0c18343158d421f22183c0a304960c1c3508315051e0a341a18d6d05a50d0e051824b060e1a8418a828d06860ddc3278f1486ef2204051434384560c1e12580210686028c2f58015060e0ddc2c586590fb224cc4ca849f128d) (ReplayFast.packedGroup 6 0xcae6688ea30c7e0eac7a28e9c8283305c33d41138e86188c82a40ad865602b4552823508e2365a056c141015a0f1c6cb832b18ee044c2348b80828305041e3901b1b2d05060a083c71b2e0cac63b8113015a002c5c04141865631dc2e883c71b2e13342a583c71b2e0cac63b811302822b0400587c882830f1c276800b10bd01a60a08c1900d113b61e38d97065631dc08987891c9a190432c87d71e4605246bb8d9718ee05241e381b709da13ac3e582eb0cd208940a044ed899a44a21e3c32b078e20ec27643c789da0f1c63b44698cd611a21e3c3c709ae19ac5368f6b1b8d13b663b83c709da015c4708751015a0f1c6cb81e10292455c3b58bd71aee03e4397819f23ca074c395879f0e8e38e2276cc77078e13b43a885390ed513b663b83c71b2e08ac2a481d30f3e2a940a48e8b1aee486462c446988d23dac27645498cd615221e3cd9702120f1a3c4cb9909ae2f3a29cca07015a365c0a491571d1635dc07c82eb033e0c743a3872b0566077441b447183c200821e3cb9709ae2f32198c0970702106a184c4cd0cd6376468840bd817a08a465783811a5506ce1848e98828f34d454d41098c7a43fc0d9810922de35dc075863d028e240c1bf878905ce487a0a3c10922de35dc075814706624b94694893703250cc608481491aed06ce084916f1aee03ac31e86290c56189c57781b318ce14e42cc41b3821245bc6bb80eb1206380c3138aef0c5618a4089863d0d46239c2cc4147828e14bc57782290055051e1bf83c6821308ac089809b09ce051c433837f021205bc7858145120504260a3886706fe042419841478366051c273809b114204240a2816e828f044c0d98f0b0136139c2aa8903028e21720d9c1b30136139c2e7837f0fe90cc608989031e15044e08983310aaa1e2443384351c020cc40f381e50226153c31e8d770b320b9c238433189ce173c3cf833122de35dc07587671a52157c49bc37f126b089c01543318b9e18f41984113836a044a499c6730ce2023c7cd91ac8aff18e42bf46198c76198c75586191efd24be2aa83829093077443543e9897e33121f3c6d307ce0fa4215807f1906069c0ea88491e5d24b6889808692572bcc494c00b15cd24960db80c492431824261491383d630b42eec5dd126923ae6f981e88e6b246c42945dd8bba2a348d089b88bbb265c5468a128b4b2da400a45898b1211c21f5c63d0d424942032c06507d62d0c596891311d62d042d280150b562aac02081bd03c20d8459887a3165516ae1869237186e051448d88530462089c01045a587d62d0c48988eb00ca2be45278b4103a639d45558c371662070c91b814505461944596863d0c6a2cd42b381e7009a27640108965050a14bc2e38f31215a2c942318e291655159e31e8a1680cb2d042b38aab07d62d0c596863d122623ac350925100ca074c73a8a4e8acf0fac5a18b2d168218f448988eb0d42494403286510d4218f491b82a3034605140e18d4907fe446c44a889d0b310fae5a085a50ace2c945a08b3509b20fac11585dd13b10fae59a8567164a1cd457c8b411fde1f6439583eb122623ac59e8921166213942d549218b7a3fbc3ec87bd0f220edc92345ab949e074c48988eb0292406c5558e5901f240240b74567949e2d047f783eb03a6244c47586410b9a2cd42b3802101362cac7148d4d08ca03e48ab8b308acf2cd42e687d90e56244c4758b410a5e07845988e310aed0fae5a0801507b61cd457c8fef0fae3c8c3ef87b90fb21ef43c286410cfa2cd4490851d0a5a14bc59d83eb167a159c6498c8d0b55248648988eb168200542e68b350abe2cac1b092c905ee03e459881b524bd246e1c081bd25c9214e2e68d2910a6288a39acb411fde1f643f1874d0fae1cd43958965149e246c8b08aaa92371f8c3a68b351236293c4b2863d062e19f4351891311d62d0449089d905da2cc427782a306862caa490c3170cfa1a8c5a0891311d618d40ec8285259e0bac1538e8b164a3cc4598491b8b4a2d02489ca4f1682403c59545a5965a2d0c59c8a4f0b4a27641158b2d1686190459c8a4f166636522a0c4df0a81244673280149147228c58b490b93fe0a144c2490983ce34f2481c1e703ca00aa241c48300dd06760d8819c920318cc0e380f3197d23de030807f08523f6a39fc73f127628fc0ec89d291eb27bc8068a668a93152465e48f380160102476c64122a1238656684d715c1232607c88c891b3091c0f545778fb21f5c3c88f230aed146628c80bc884310841ee903e88a30e9422848d38dce1d64217912d063d230e4fa8285160d030e06190309183283c17448b79ac231d41d38d5e9167016c0308cec916336b464383a71b55180621d860091573a7c2178ea4915336bc6d583a51b59228e4ca8285142115360d28a008227380c08988a084f709ec70a827b1a7e361a152c63d06fe0e042a682a48a67429c29942a5854a34ba450ca270056079c63345338b9e14cc0f2855e80073604001488b8a4e3aaa441c0550055098e29782628ffb10f43fe487386fe0e04152486d8b2a39da430c2930b3639da42fcbdb1077135c5d348379322135c4bf479390ce01a41b083af0f2513b6276897509a2260a276c4cf09d9207e0ee8ada90030a144db41db83b63f1c49941db83b6077c4a347f59466115a3e8c86d103d1f265ef84d71755))) (q (q (ReplayFast.packedGroup 6 0x334405d8ea31d4a043c2ea834104e23a721a0c425006a10841ee90890ef61de410e87550ed20de43d6896084e3013c75080cb018e02ec75180b504e20c2c126911b0dde1554423430b99a220b42398e6884e30d1c05d8ea3084a043c93541f981763a8c212810f03f21b0436587590f0209c42278d23067a0f6c5b98ea883f302ec7518425021e07e422a4271821e02ec7518425072907e60648e3500c202ec7518425021e1dec3bb8fd903f221ec74141f981963a4c0638cd101763a8c05b8c3304be098474d8ea90b6607e41e9833d243e1f543488563095907e60658e9304c23aa40638cd1017609c4751400181763a8c752842500020c2c750835503f2354c06380cb19a23a4c13081cb1d521dec5b986c504e3024c20186df1d3a20b413841f99d4a02ec751842503f21b543c081ca83f33a94000830b1d420d540fc8cd101a2033c7498e3504c23aa45b985b307b63d943d38c6f09c639a46cd8f3903862bc20fcc30b1d4202a405d8ea3084a043c1a086c10d961e643c081f8878f055470b4341821e3b22185c0bb1d46109408781cb0ef61de436287550ed21b3c1858e930196034424d8d528617043c05d8ea31866097c1308e9b1d520c2c6a983e10f4e39a40e183c71d3a085c02a832b19a2033c1a084691c690f1e34984ab0b090d0605b834d00560e8c7b0857d10550cae42180728617031c6688ea71d52043c05d8ea3042e3a7401a83dd04e20d044b08379043a1eb2000c0bb1d463a9421280af1aa6031c06481cb19a238d405d8ea3021e016c3bd87770d8a3a0c000806e8397043c05d84551d4502be05d8ea31d4a1094087807b092e376c02e8185015d007e668805b00f602ec7518425021e0f8422787771a2e007c2168e16815f1eac0578777094a113c1ed83e103950a1e6cd83c71d41043e0878ea683973d2c750410f839602ec75180b7050e085c2b98e9d091e0cac8b58ea5018e033c7508d631aa638d408786cd0e9e1e644b080070b3a19f42564287839602dc6198ea9050e0c2c74e8f45069a158c4438497081a376a29cc1591f6e1c5a206c40d1aa6013c681440d9d523a9402e807b060e0e1e1708e9a86170a1c75280bb1d46109c1d58cd1018e033c6a98e3507da043c289830a850f123c0e5c0bb1d4618fc74f80d1018e033c0308423074a3a4c6a98e351d3a3a9c03d81cb0d9a1b3c06c8ea904c21b64741853881b30344749806101763a8c21180cf1c6a031c6a9807b03961b349218e9b0e9e0a1c06c8ea5070e3a841a383bb0b3a10321c3c0d11d26033c71a80c71aa601ec9218e9b18660e1a25fc1271bb503660678e3502f603621c3c5b305c23ddc2b89230850f02ec75183db07c23a841a78b728397012408781a187b60f848b38ea0821f31bc0978d9a81b301240638d5300f6033c71a80d11d2602ec751842300c20364750834f025e049c6cd8ddb02b2037c08786d10d9a1b4c37592430e161f9c18f8e9b034e0ad44028ea4821f0e1c1b185551cd1036605d8ea3084601841a380c71aa602ec75183e100f6033c71a80d11d26428473487a70d9a1b543a792430f020eec74d859d081a3a942898f568177036406680d31d26354c668802f01763b3403790a91cd2210c08790a123ed043e0d08ea901b23a4c0698cd1019a354c05d90a90396210a05dc1a11d52034c66880d71c6a03346a980d91d26112405b80b518661b04361874f0d9e01942a480bb1b3612fc752856d021e3a7475385730bf645ac2fe833d1d4216741f2842b0775043e7a3834d042e014c2c1857d021e122c143456d99a2016c017807b23ee22ac02992431d4e3a6c2b68e6920d205542c2c2e51c2d15b6497855507b61bbc11a8088897f3344017848f23ee014c753845707b61e9c0448e69046a1d021e3c15102aa385c07586da81771b1c38586c30d9e1b0402d8c31186a05641b18c8318de3d540d481a71cd208d426c82810dbe3eb405d8ea08343034c66880cd1aa600bc1e3856d23ee01bc2b68e9f086212fc75280d91d2609840698cd100b603346a9807b01ae38d436081a10f5605d470b456d897e152e2478ea4897f0364749826101a6334402d80cd1aa600bc03d80d71c6a10cc0bd86d90f561b3c3828e8d097e366c0ac8c83050a069a25fc0d71c6a05ec0668d5300f6034c668843301b23a4c13083c71d3a016c65686c5093647dc2a58c3300a2125c6ed848b092a0b0c0e380dd00560d5475090eb046a3e6224dcec919a1068636080d91d26034c668805b019a354c03d80d71c6a0684921842d85ca3a6a0d0c0d901a603346a980d71c6a0f1c74e81a10d861b3c05b8c33086210b474f8ea106aa48748eb84bf07b631bc6d1916b1ec2366c24d88b90ada0a1e41587ec83431b2439386c30d9e1b14749826119a2016c4168e6906c61e9c83482371b360f940a88155050e3a8470b81a101d632b463884331d49152e03d8cd1005e20b474643c781ae38d41e3854982f614e60bb8ea509db124c6ed43c7878e3a7c21880d91d2609842ea80d319a2016c0668d53005e01ec36c86cf1d1a034c66880cd1aa6035c71a80d91d26210c416855500aa0e1c01388890b2d0e1e1c3858507b611a66378d9a878f0364749826101a633440668d53005e01ec06b8e35016e30cc1a68f61091e125c2458ea51bb610cc0bd8e8d058620b406e81c71105) (ReplayFast.packedGroup 6 0x21605d8ea300763a940388e350a261094087803702b20b8c74e80731566021a039c01f01763a8c05b83db07c248b4750407180763a9405b80b3016a313c6a980711b3601cc37b80d91c2e06040ab90c680e702cc05a80b7189e354c067834119a101c605980b5016e313c6a980cf19a200bc06a801f00763a94000862b0c62043c05d8ea3186603b40b28e170302021403981c50fda0cf4038884503de07a429f8555046a3a741f690d50eae0de2038c001016602d405b8c4f1aa601ec0678cd1005e035474980bb1d4600ec7528425021e01c412f838680e702cc05a80b7189e354c03d80cf19a200bc06a8e9301763a8c01d8ea5084a043c4168e6900e601c411b86c304c21b3c75483fb01121034750408581aa3a4c05980b5016e313c6a980cf19a2043c05d8ea300a2014c4168e691d3a01cc11b900321a9007e01d80010c6202ec75184a5003e036470b84c50cf2138c0428d5302aa055c71a8d9b019e0354749808b00a2014c4168e6904b23a7411b83ed124d022e00084a5003e036470b80851aa6055c6cd80ed2125021600084a501b2385c00f8151019238d40a98d9b01da457200fc0bb1d4600ec7528425021e0a1c6a981f91c6a033c06a8cd11d26007c0458e9f0152125c6ed80851e12036470b4085805e016c03d86f70df21b14369905700e609fc04240a98076022c74f8ea5030a125c6ed401f83f238d406782871aa600ec752830b015202bc00f8e9f03963a82185c0bb1d46043c01d8ea5084a13ec3ce877d08a907e605d8ea300763a9421281f885c70fb455989e6850f02ec751803b1d4a10940648e3503f3144c0bd84fb0f421c340d440d9800218bc3158631186642b201dc0bb1d46036474e803b19a22aa4360875911e209e201dc27901b23a740638d53007602ec75183ed11e21d6c3b486cf03f1036605d8ea301b2108c13cc48f1d3d036600080bb1d4609e424784931d3e376c06c8cd116061bb484182e31c2d036674f80010c56043c05b80b501a2033c7498e3502ee00341308ea90d2a03642ff42799d3602dc05a82791c6a318c749825f021e123c2498e9f1bb6060c00642799d36043c0bc827919a20344749825f091e124c74f800d1bb509e605d8ea3091e0d6474f41f9818e354c0678e3518de366c0598087050e05440aa84a5033309e470b400181763a8c0cc8e9f0732354c0008e9d07da11420d0c4ad089d00060fc83991aa602ec7518049034207e40688e930732354c05d8ea303323a7c211810f000239a489f87a6800307e40008c330092124424486330aa242ba0fcc3991aa602ec75181991d3e108c000810f016e02cc05a8cd108d238d46318e93065607e418584bb1d3a11cc2aa8ea1165a143c2528c8c8937126c36844bb81763a8c228c451095b1dec24dcfd911e10c2e7498e690616400c3d34473869e1554848432b816e000405a81991d3e0e642348e3518c63a4c6688d53021e02ec75183db07c20fb47508e9d069e11cc362832b19620c2a239c3db00020e646a980bb1d460f8475083ed1d3a0d3c1f48e171bee12ec05b80b503323a7c2348e3518c63a4c21180611866124424986331bb616bc0be8cad1d5111a666880bb06b23a8a1e3ce171e0e3a82143c0b318de021c4b18286873302ec751800103323a7c0638cd1019238d41acc493082e376a0ccc48f000302ec75180b7016602d46198ea5084a00042898e35019e313c06a8cd11aa63a4c0458e9f033207e4138c49509160d620fcc10f01763a8c8c6832a833300040458e9f016602d405b80bb1d463a942898e35189e354c61983db07c23a847428ca522d5022e05980b5016e02ec7518ea50a2638d46278d53019e334401780d51d26043c0458ea103f20f6c1f681991d3a3aa41a7922d04c20f4c1388d47108632c441642719d460fb474e8e93046a08dc0418e6900aa070c37785f50aaa211445741f981163a8405980b5016e02ec75185131c6a313c6a9807b019e334402d80d51d26109408781f9046a08dc73486df22363aa42ce82611956329c27a908f0efd07e605980b5016e02ec75185131c6a313c6a980cf19a203547498425021e1f4c3688fd90d8a0cac18588f107323a742b185550b2d022e05d8ea30a2638d406a8e93016602d405b8c4f1aa6033c6688425021e0d1c0458d8507f5022e05d8ea307c2043c05a8235046e39a488d859d07761d3c815400181763a8c7528425021e000474f81f91aa6022c71a80cf01aa3344749802f03963a841f0801f1a6209fc84441cb819e334401780d504e202ec7518425021e066422790890ef220b436787d3046a1b7a0ccc0bb081a3a8a045c07b00c202ec751810f0e7a09c405d8ea3084a043c0cc8cd101a23a4c12f8e9b03961dec3bc8fd90d9e022c5f38ea0811702ec75180b50b6610343d38e69223608d417283c7011510361ed83ed16e60d3c74e419982f602ec7518425021e02dc1a0877b0f36113c1ed83e107da3a8474e819924590d0608786c51d9109c675482711d26035471a8061021e02ec75183410fe61dec3bb840d0f321784003440d821e3f6490443419c6a01ec05d8ea3021e1cf2138c07b00c202ec751810f04c2348c39e877b1c6a1b14067849a83f3000474f80611d4a043c05d8ea3019603247498e3503f23a8403f82711d52098439e42719d420d1c0658e93018e)) (q (ReplayFast.packedGroup 6 0x34752401f806a366c0ac8036801b123c74f80071d4200d46cd849317ce02046ed4007800e00342a54007800e354c0398e35006a366c0ac8037003e3a7401f80c707b6032466891f7217500360398e35000e354c01a8d9b02b200dc21a800100a61ba436780bb08b1001e0398e3500c23a940bd804307fa3a8c0398e3500c23a9428980ab001a3a7c2038405186606ac18b80530de21e84003867d20e5018613c800d80e638d402183fd1d460f6c00f8e9d001a385c03e817500c2039c07280dd0002096c062819b1d36099c12f8ea91d2616cc124809d0465039e01a8073001a010c202816a80c30e942118061212d003607280dd00860ff4751801f1d3a0e9421180731c6a00040ca80c504b6124c6ed81770019039602183fd1d46007c74e83a5084601cc71a83db1d4a144c0d040dd80860ff4751801f1d3a0e9421180731c6a0f6c01a8d9b087e0f0475280ab02f6144c0d4844f02a2054c3bb8e1711a6381c6ed4043818e3a8c0398e35003e3a7401a8d9b0086123c2498e9f1bb6108c1d290b101033d7c38b404380e638d40638ea3003e3a74752817b0a2602ac0d481510086334455480810d8102ae040870480e700040398d53015610d41fe845c815702ac75140d9894a0f62055c01f1d3a02043608aa902663342040c01f1d3a1d6437388f101ba3a7a039c133010201ec01a8d9b000201cc0ab8e17015610f41aa848f092e34347528ddb04b6037c0c28faf08663aa42fd8ea68157334400f8e9d006a366c74f91f709061b043ac86e7216202ac455870f09d901ce66880351b36007c74e803f000200dc21a807323ee412485d4073806e00d46cd801f1d3a00fc3ff848f07b63a940398086803f45a400f8d52810b3ff403740379d4600d46cd8037010a334406c8ea107c2463c85d86d10c7e1bac06ec48f00a63a9206cc01f01b1021606c8ea3006a366c0998e35024e376c042803701b903667518e9d217a334407280d91d3d039624d89e681bb0f8438b90f7010d036601a8d9b006e123c75280530dd21b3c4f380871d3a0f6c0249016810b007c75040738da21bac029c0351b36125c05a401f869e00d46cd8053003e123c24b8ea51bb6061438786e90dda1b3c3638ec919a201240998e3505a231ba029c0531d460fe4063405380a60214668405380a63a7c21180351b3600dc1a7806f0d821b2c3ac8781072a004406c8ddb09263a9403980dd1c6901ce01a8d9b02b2144c03940dd869e3a7c02980351b3600dc03786cb0f02108c3608759072a004406c81251bb5036658186ed0846420c18f8e171d4a40e41f44085a2d2354c029834f1d3e108c024838507b600d46cd8133024e38d46ed8c6f02ee02143664053869e112401a8d9b0c7e01248b48133070a354c71a812707b631bc8cc8dda803f123c0008ea5003e4364029401f887a000400f8f4b094a03640cb8ea281b300d46cd8001084a125c6ed82b70a26113406c8e351aa6059c87e401f887a00041ed83f908063a8c6a9842501b2376c86c801e81b301ec01a8d9b0002037c0c28faf0e1e096c3748d0d0d9e31bc71a405399a200d46cd80311c2e03641ed83f90806007c6a98ddb02ae014c04340d9869e0004851838507063a8c02a801507c501760bb80351b36037c02e8159006e01fc0008c31186a1c5c37486eb0dda1b3c371870918de04141ed83e51d3a01241c28439067a3a941f386ae819300d46cd83fd0176354c36886cf00f61bac06e8e170192125c06c40dda10612fa064c0351b36032424980d98e2e376a064ce9f00c200d46cd80011d4a22ac0bd86d90e1e096c6ed81911a95031e21a800108b102ee01a8d9b07b60ff46378d52816b2fb46ed40af87b60f841c2804f1aa502a6554901d084101ce76480730d8e3a94385875e8117111c06240858eb21b9c1ca80111fc101ce0178ec90d861b1c367870b010e463c38a83db078d014e87b9082806b014c74e812f19a200d40958e350242376c05680f900e601bc36086c30dce1d4c4ef81110022039c042853f24e60dec1ed848108ae1e2c75187e10cba0f8a039c0531d3a000403991f701133d0c75140858b363a9a02cc3db2145014e02c8e9f025e3344029812b024238d46ed841708ae3a8a029c0591d3e33440428ea300a604ac71a40538816354c1fc8ea11d4e10a41a38ca319a200bc1ed80530eb61b3c043815102aa33bc70b408580b23a7c0958e35082e04846ed405980a630cc81080851c2e02248a480dd01da03a46ed80590a5a282a02cc17d069a45ac4d98ea11d4a420c2558058811302240299021069a0e14084808b0a5e0082045cc33092a20aa044c05320420d340158d2900a640841a683850212021470b8c33091e04bc090812b066e33446ed8e3501ca02240e291a881131b1c369805b00fa0f6c0008e69004a38b476682171aa63a4c754840b22d20a5408d825b20ad02160299021069a0e142e68c3301d600ac08684e70cf6122c24a91b080e70eac0978cd080e308dc472403b87b60e0a00fc4970c7d000600f8d53018e334402d80cb1d2600ec75280711c6a05ec05d8ea30a261094000862f0c5618c461990ad05c2385c74d807d06323b8200fc03b1d4a01c471a817b01763a8c2898425021e01cc227877d0e1606a40428d9b00e238d400f80b302a205540cc407381763a8c1f680731d39) (q (ReplayFast.packedGroup 6 0xc0c23383050b3e168451a894716aa1914548861d0a5a1934169829b1c7d02ee00e8a7b14da197c3ec84d10cca4af205ac59d0cbe1f643c880af150629b400e8a7b09a2119452e8de1161a119c54e40af94da007453d84d10cca18d432f87d90f86167432f87e10f521f643c8878500822904541801d164201b44668517153a1944030805c803b02bc54a8663003a37e45368a5d09ba4ada057c22b14da007452e84dd015e2a7445d8aac815f02242e3801d002a074c52e822b117626dc0578bf903862a4432180b51a56168c46680830486444438e40b5936e007445d8089002a074c52e8051009a3abc7c788cd0fb2020c14c40af803a08ac45d8a8314da29741d783b300c9007600e84c1003a0224297851907020dfc23782ff0157194c2a1401d952a138c04485cd0c7a18d404e88cd015619ec5418061153a3fbc3ec87d71b8a3c8c4db80af146a00740a58ce6803b486427185cd003a089405a9129018a2a4c27580930f9609641758908803b053400e80b505ca34f205ac4e3102a0f1435a90e520e102be1518ecf029a089c2b3801d803a2bbc52388a08157022404e88c5152a198c271863d256e3ca438980610d450276084847081132a0c044809d151629b40118a5d0153128c02b409d95162a447c787e10f521f643c8878514da008c52e84d70152027454e86a30cc22a5c4db80ab06c2234423787430c4233ca055ca6d09ae02ac2f28516813b2904536802314ba015c32b8a911f1e1f643c8878509ae01842608a7b11a219941b08a97136e02ac02e88cc811302745368a8b0046197c52e87d90f0a02a429a80af06c2234423788e9011102be0548a6d1516197c3f087a90fb21e140118a5d09ae02bc4d0836f08c61dd446840af815229b4545865f0fc61d343f087a90fb21e443c2802314ba290426b883f108200dc05588cd034a29ac2a692170d5a0c82055c04301362b4c53d40a994da135c055409d94da135c545800b0046197c52e809d06c202a4055ca95196626a2054c7e10f5229b426b85c9113a14d454e809f0bca29ea04fc4650aed02765368a8b0016197c3ec87850046297426b875d11a232cc23787b50a6a02262f18a9c810b443c54a40818946002a039c13b05d648f2030c0611be901be15182310acd01860378a7b1506018453684650f2219c43c288d106c218d433280ad00861f0c03689b7152e2a2c7149009037901be03086a100de1ac4020406f986e0182036ca951966042479440618cfa19cc3508a8300c223346f884c1078a2a540208663153e32cc79483970a5a132a030ca41119a0694536883f108229ec03082b50cbe485c3f087e30f521d342a68a6b06421094278825f05f63fb2030ca41119a069451a80410c8a35e41158801128d01760d292170cbe0bac60587e080a707ec000404388ca204201fc63b031500de01a81eb052600dc4518a11162e265454581d91cea21b457386550cbe37ec30187df05360bac4e087191b2500de01a81eb0526076c01b803f136e275473a89c90b36218473e8135026e38cc6668319058e3a0201fc035006e076c0f5803f14822004430403f9eea00d201bc525128d00d65ba81eb0bba2182018c6a1113d007e7698d15043a3a42006ca75052d001e5df8bd509de2fda000c00d1d4a001c74e803719a2007c00080530dda1b1c5548088801b123c00f4007806a366c01b8cd100b6007c0068e35000e3a8403f80011d4e085c75480311d46123c24b8ea51bb6014c06f81850dd21bac8c383570d9e096c1308e9b1d260c9c148823504920fec6a9403180023d0c00fc00d1c6a049401b8e9f000e3a8401a8d9b19a200c404280351b36007c6ed80df000e3a8474f83470852003471a807f0c7e094c75480431d4a061418f86e90de21da43b183bb073617647d74037801a04cc71a401f9bb6007c0558ea2803f0f6c0038ea1001a38d400083e107ba354c74e804f0fe246cc04f81511c2e05f401a8d9b01be3a7c0068e35000e3a8400f86e90dd61bd447b813f04b612ac752818f189e111c754826104923a4a00fc17d006a1c3c6cd400d806a366c000800d02f600dc751801f0a26354c01f8e9d00ba0f6c87e815103521c24375806100da02d2030c0371d4600fc74e805d000e3a841a680ae80bb01746ed8061092e01b601b8e9f00da049c31f406d800e3a841a38fd9006e21d47514061806e00347518513000e3a843bd8f5680bb00d46cd800d006e3a8c28980071d4210ac22991930ef500fe01b801f1aa600347518513000e3a84054885a806f00d46cd80611d3a00fc0038ea1006e376c02e8cd1092e3a7c8fb808480bb12fc01bc0071d4200d46cd871700da334402e803680db1bb436380351b36018474e803f000201ac0378f4323ed0186006817b006a366c03080811bb61c5c37586ed0e121b1c04e825b034e0c5c7cb8cd100e601b204ec00d0102376c01a8d9b01be001c750842b02f61f92040c0071d420034215817b1f2e020470b81911d4e125c74f8347013a23dc7ec8ca281570f6c22b409d8002096c062843b1d52099c216408199a200d46cd805b00c2001c750800d085605ec03f84ab1456062437c86f320ae1c1412d81a7062e01ce14190c31d25018601a8d9b02a205644388d52801b3a94247800d00c2007c01b863e80c33a94021c0011ea500de8468d52801b) (ReplayFast.packedGroup 6 0x22cc15a82d51daa049455c89c4832b019450f82a3094606540ba41c1854620e20d3c9db00c6019c27f419596ea00dc31e8293031607640ca8e7117e2276c0e080630caa14b46a491a909fd06562b185991d8505fe70f8e1d074e32a2091cee31dd63bb2072d01f0fb903860698f9708b63f442b040d192162c3a067c0831bc902765c2900f121901de73a8ad680b30b6c08f812302e1006e1aa835d0b210066097801900ee033c72480d1211a359c6d8801b19061b4437581270e2e37ba00dcec31ace08d411b90071cf90066021908d1ace3d447e880451cfa36c400c8ef900363bb421780e50da21c2409381331bde33a472481cf01be0d8c64181a71f5e3b0c11a831704b60a4200dc0191df23d440228db1211a359c09381331bde33a472487170a721ba428986cf1dee01646374019803642347a8804501c20064626809d1dee04cc5da8013054d03866d88133039d006600c801b891e3bb200ccf5121b23b8c0168019211a359c19f801b1c4a06540a78c71094a3bcc21483e5125a0ee200dc043211a359c7a8801b21b23b8c0228db1013a3bdc0998e49067e3f4473e802d01c2049c5da8def07b62ef404382b50d9a05fc3528edb23060002072c6eb024e2fb46f7409da1b23b8c1d2806480ff194c925407d89c641ea03dc10f0f261e948974043912e37d444b80430cbd015e2e483c30a5616da021c7d71e46075c143807d013a074c03f805703a61c6c021807b01ca08fa03fc71b008601ec413823f050a206a03ec71b008601ec446807d104e091440d407d911a1c6c021807b00ae20bc122881280af2094410807f00fa1e4488688290dfa015c03d816103c2201a04ec7910dfa225c03e807f00f6005404e871b008601ec13f8835130e206a13fc057112e00543c8807d00fe443413f84c110dd09fe44d807f00fa1e448868897002a015c661886e83af1f8c3a6889707b609fc0eb828705060054446428380fe01f43c8910d0e561c6c37e804300f6074c141882910423c140b082b3104636e440342878456015a0ebc3db0e36015c44b8863002a074c0eb828380f6440a13fc77104fe015c44b88351eea075e115882680af015c44b8891223248543df40579122075c44b80570f7e1f6c7f7889a80af225c02183170082075c141888f00fa01fc446889b1fde1f643c882a3165e11bc02b428380fe355c44d41d783ae1f6444b8043062e0104328811d05460c3416c82830a062c6c471860685071e4403e807f00af015c43740438086075e32f88968087213c02181d684ff01fc03d85c122b1075e44b80811119010e3ec872b0dfa128c44b88411096075c418922f0085075e44b807d00f63c140e980150212203c0b08868813b20844138161221a201c04e882881cb0a140c54057a21a21a2011c0570a7e02b40118b8f20f213843ae402381ca008c02b88f304a608ac4f240e580ae075c558865d0fb22ac452980e512cd075e0eb80ad06d909e627385c92346107404b85f684a73dd40ba42438c9e1a84354850d0a16068c5498d6d037231f211cc1c304b108ce159817484033c4478c83ab1a2507fe631816c83f318f44398dd083e319cc16541cb855a05d20e2cb0514be0424945400d862a193c690800d0be635b20c7cc130cf5022e0c7808a837f070468f41ab8d7e0ba200fc201110a007a027c3830712013c3c341a998b229e20d0cddf0aca37f20cdc2851411066628f85c2817b042405e419783ba062a0c8c5bb11d9010e02180f91912251a0c5c9a3128e010c07c898f172625f2037c6711039010e4a3897d015a268c0c5804312a6010432e8e750fb2074c0378971002a26544b9905880df254c4a3900f115e015c0f08995130a06f41b087a2808702b44a389a312fa062c4ae898f201e22bc31d865f0fb21f8c3ed87850f221d346a189850cca119417b86b306c216e40c88e290086025c01b8021037a276c0374191993e1354115899e8317062c25189528317251c4d1897d201e22bc0da897d1346191432c87d90f221e1415a800b132a251c4c7900f115e06444d2818b09ce1c8c0b581491309062e0c5894683230ad40058995128e0fac0c5c9b1002906263c691e48303139c198415789a6055a0bec4d1219105d600e8a9a801317b400441678ca60cea0b2c62905f90566313868e82af16f459b415586d6019209fc4db046e08e40b1412b85263b02090c6450d71046e0568ecb171d0446293894e821f1e143c88042821b2a543318e7e820b17ac326803081db308c85640eb8386211c0f8900915a503a66a889a481cf380c45040e58e56256206ecc09019331741d38c56818f04042bf40bb93da156a05acac712f229a491789f0815f22d40df88c70c1a235204cc63d1ce502264d389391246077c4a6406d9376266450a81d9151d018612c80991269007600e806d0cfd0076044801d0c6a02bc05a865f0fb6018492c848680c3007431a8061090d02d60368a95153a022429785c7003a29ec5368a83013e3fba057c8cd011201b454a852f0b8e29b400e8a7b09a2119431a8a830cbe1f643ed809f0f0a1e442438a9d11a201841b081bd015e29041818467075e309c64b8339201207fc20a40af8c9e0172036c0af0b3a29b400e8a7b09a2119433280890c7a18d432f87d90fbe1f5c3f087850f221ee43d480b5017601b428b8a9d0d42))))) (q (q (q (ReplayFast.packedGroup 6 0x44e0fb8c8f18d103c6078819703922e7c32f87d900862ff433b86210cde19d40ba8bf317a6186c04f8b7102262eea0e4c1970c7a2f820cbc043032e226463491bb187215948b58c5c836718f446c41978c7a010c0cb86430c4219d407882690b3a18242d68c5f0b6e107c300844518c20e4c62e8347036619643ad87d90ed21e141de896105ee2e5a0d9cc5d17ce049c540419781e206cc7c787d902ea127c0cb89f48367190c2b58043039206cc0cbc247185a065c0ba41b38cea188402186770cde05d424f8a2113ca3fbc08989ff013e2822078c0430c7a07dc6348a0507ea30b407881b30cbe1f643d787bd0af2077c54a81dd1339077e28f86770cea175c2dd85a915aa2a745bd83af06c2077c20d8249144106ce5f185d717d503c631e8be107ea30b402181f718d2281433b86750cbe1f643d787bd01e22b5484a8e3706c22dc41d7800f083506566308c0900ca2a0484383ab18ad01ee277807a82f7091442e40e38f8619b43fd817a802f18dc33687330f861fec39b86470a3e005c71791e505e20afc7e580e30bc2177c0ca410d815a4652063c4df018d010e08681a300861512086c10d001a061e115803682bf2a0c08d890e821b043432f87d90e56010c5d981d3003a0ab414d91bb022f0c3416c410d80b2010c5d981d3003a021e73a8d5b034101762e3852f03662eca021c64f008618f4296805d0bd6171c613801d010e3df41aa843d046232540e080bb03a637ec14d8270810f193c021805d00b214b431e85eb0c0e03b491b405d82ea00340d180430cbe1f8c3a687e10f520ad402c80ad0cfa017408d900f160e06945358f830642146c0c3825f10ca0bec043405d9232197c3ec80ad0c6a198c3e185bf046e162a021c297022e197c3ec80ad0c6a043408b865f0fc61d343f087a90fb22cb42b180ad001a193c0f88b8f160e0db412981a514d63e0c02e851b0ce219cc2248b4f10ca2e84021815e84a701640568905103e22920f8c1170cbe1f645968059015a480433381f0822f2cb402c80ad0cbe1f643d78785052e0074129836f170e403c23f86170a8e074c0ee811711d2229a129c253053308ac4fa429780b2366213ac7c30cce198c4198a9483e302b431a87c30b761adc0ba418189ce02447c8816c812f025c27385c900aa184c6f9841b193630020b2c4e70b92051411882e7048a00aa02cc05902ca068c006864f006e18f413a86b1054e07c40a2818104620b9480388528303139c2e38181123621446f983c31c0107c60d186b1001a00dc14b81f112350a5e0068037034614bc31e900704621694693427580b200340b28037002a3e644ed827509ca05240e182cb005509d6006805902ca00dc0d18529108d059611581a280b30164006822b006e016464d82a3061a093400a8165235e0b62126c5c70a5e18f41189237028a0a8c0e8830d0c9e139c2d58d4900ae03140488f91048a14f41b44059861a0a5c0108109002a079432782a3046e123464d824d04ea083c3398058852f30dc14b8817015a197c3ec863516a61f0a14bcc370cbe1f640568635165a0a5c5a982991cfe2e8214cc7850f5e2e1c6508bbe852f008461b865f0fb202b431a8b5d052e1f0c667810f17710a5e5ca810f176d0a4673a8b471065068e0068040834339d4565408b98fa06e432783030d424a6c34c81a3011505660d08e0a801b090c148800d02b20fac327863d19fe1a84181929b1c3626f2148c00d020a05641f5864f0c7a33fc350830325361a646ac8f670b9a0a2e2cc849c850f403c17b890c84ff14b403f90170ab1084e06f819482b3003400a81590042041429785c70367401c2cc80ba82b3003432786a106061a6494d863d19fe35644de85c709d219ea006c6a1036609fc0ac800d004106de0568bd8801b09fc14384fd001a06dc1094287861e056613f81b50606056413f86a106722a4c141861f21fe0fd405142838d36111c34c415984fe33fc35085cb05060ce42c98a930be20ddc34c81590d390a0e0da827f8102096e48a87b70039013e848804e848b0d4c57f423f8b7e32ec94241a7946e07ec4a4417b9c5e315421982f1053a1d3439986bd06360c7478282bd02f6069a11dc665216d08de113852d054618f41028d2e810f109404341c195f60052008c011038108865e0900f1a4905962f585c70a5a0a8c1868165165d082e32f87d90c6a1f0c5568665178d08160f38aef0029080e350864f0d5226f467f802103461434817814e83fb18f425c404380860c1a0f4c0430515078e0218caa83af010c79241cf80863ee20d3c04303f9065602182c282ff010c684415b80863eba08ac0430229046602186e0820f010c82b408780863fb2033c043040900b60218fa28023195425182a3204e15ec0ca859b052601940168011034d00b62cd8195002a15841c0856f0b4a409c1048c94802314fc2ba857b0416082481381f50caa0a8c15a81d313b64014031806703d222c41b38ee5005a013445b8087020e04642088c270022352c06b89c50272320c16786cd04063b5a083c57b0aea3b9432a817e810f197c3ef87190442062a008c23b002230146758ced256e0cfc23e83ef02b612841be4011847605fc6238edd256e11f41f7815b010e1b44372875506fa0044083417f84c20a8c15a8431074e073c16782e51bce078c0bf41cf8086) (ReplayFast.packedGroup 6 0x1fe29785c7017621dc1e48263038634ac8a284470d1216b203bc0290ce614bc2e380bb00a2211c5138d2b013a380c13180e70a4601dc03f409d8052211c29785c70176289c6958673112a21dc04e8027014a123c26184c5079a3d8448040a58052211c29785c70176289c6958877112a0274013852300ff381403f409d80ca00ac1a6809d1452018c22b83f2813b00a42c44077805216cc86880f30991019e032827f08ae405c4f140178cc218ec00b405983b20a1431d8f2e80a301445df8059178a019c03b81090cbe1f6431a866316b616f41ba87c280b32f14033805900ce01dc5e280510cbe1f643de8bc70e3e19045df8bb9032214441ba4077814a01460288077178a2c3c56b822b01a204840338059178d014611589ff00ee00dc0688bc50cbe1f6438d809d002a074c0288240813b027403b8b0e813b2f1403384e700ee00dc068865f0fc61d3418d82eb0642067c15182e9028a08c4475873480ef01dc0408bc480ef2ee404e89ff178a29ec0c584a303b201da052c02100cd02761158bc514f6019c0848b5b002a074c11a800d178e190418b8bbf1fde16f43ec87e10ee21ea45d884d9170a3534081806504e6110c42c836b09ea0e441fb408985be3262038c1af1c55019e5e2809d14f5017e29f8036802f005c071405b845217da028c55d13fd01262dd928e808b061c0204035861a0a8c2d582e9200e025c01040338a6a196a014c033024e00a2019c0330052409c0228049006a19d433780290cee31a46108c3f18c209842138133025e30a41098140808b034c7a94033805200cc069907d005242347a88045026e19d401a8259005219dc31e866f1856063c6068133184a05c41a440338c7a166c02480290c42187c1c98033073e029c2c640338066019433a86770c7a45ac62b841311dd01260148137005219dc31e867500ca31340288c490092311410b8573188645ac24784130266312c10c851318490126624806500920e946214049805219dc31e867500920e0c1c4834f211a1062028c0d324cd00ce014863d1f2500a60c580290c7a00cc01a863d0b3630fa01cc3ab00c900ce033821b0b3630e2014c029237500b60ba818b03b60952014c63d005a00a42cd8050805b00cc014863d0af6161c6048c6118d2016c0c5821d189a30b45b3802d037e3f0401c8c571822314461083ed0306078a028ca8100c900ce01a8c3f0af600d45ff8029187a30ec1d48064805b015482d402980ca014401680350c7a017c033805b0b3630fc616821d006601c40648c5705f200a47668563086e00d461f86c10d863ef43678fcd0f4e30e460882770b0e03347fb8c69018a317c1308173220d00a621b8035187e123c1d1916b092e31940148c5f19d226d421581e9187101c601a8c3f043a18f41c1840b07b601c4608405f824a017a028c05100cf409c604405180a2409c6268035187e314412f863d0cde04d419c8c29006e0c6411a872480bf035c83f845f086e0e4a028c02d0c7a166c616402d80be00b201cc2c91c0900b6032902701ba014481380350c7a187c3378437181230fc02d81eb097a08d41d18563091e125c6328c21030a00e42c38c39043600b42158c5f11322e342fc402d84ba019c01682b5062e0b7a01cc185006a30fc02d86770c42187c337867518d2163413084330072041c0a086ed0e1d017e02a80350c7a19d40f584bd21e20e2c205823880a318f4160403b9da2255201cc05120b500d6813803500720b746264035806a18f4310803b203e40d402f8c6d248a09bc325405f807618f40f59035007203d4032859b189a2a04616832d091e334c166403b80be00e4147828d007619f401a863d00ca166c626832d014a117c63083e3011203c4604848f16ce334c6168991150607745e740f18cee19d439c408980ca188430f80890b1d029603280350c42187c33a80a480bf00e4147828d007619f401a863d0c42187c33a800b03e6028c032859b00be2a4c052c3a11646163c15d8feb0113232c540405f807218f42cd8c4d065a019414780c108be04dc39d8a8102be123c669403b807200ec01a828d051e017c5fd800b0c7a2faa02fc61f0cde0cd201dc0390c7a07ac01d85dd18560c8c5fd8039006a22042f58202807718f4021800b15d201b473a8a8e807300ec01c805f0112010c57940398076030c808826d248a430c8328e050071022601d82df006a19bc620805f05a6381400082b90926306a02fc03b00be030c01a822b0c7a188470290250c95017e80882df0c7a07ac61585dd0e7e022402183b500da0bc4620403b8c4a00ec136826b05b100ee7fd82b5006a430c8328809007201948138c2918c22a046268587058e0b246348c511842109c133817e807318f401b823500ca166c6308c1118120eac5b38c5702d200ec47240358c7a165401a8c4d065a30a41918c5102f203c45f886210cde19d40528235032a030474c81131e9a16b463491bb001e06cc61c8c11185a017c2b2803918ba0d5408c85df17f5046613380c10ff204641ed87a107a2129428287ef18c9065601a80f1014a3134191861f0cde2a4c1418196814b18f448940358c3e19bc06190112276313408e8c21006a06a461481c904de0294404819483930ad430f866f18d21a6434b8313058e2f0c61c8c6104ca109c0bf40358c7a03c401a81978456)) (q (ReplayFast.packedGroup 6 0x1f8c3a687d90f7a1f6c02f8635010204fc5d08ba900922e7c32a8227024e0a8c272901b02923a2c15080e7160e0bac728804a8103174c00ec043015a04fc032801d0cbe1f643c2872b0a7e18d405481410b76020466e40a98152017c2e884e7008604620a0d201068a1f0a09fc22b00bd04de0858bae810304dc5d0405f8102017a09ec4c300a104de2a084df07ad04d63308a89206e2742099c12f1532058a097c66b047a377437f87011ef21d2c159813f064104b609d8604801b2e5c5d0800d0cc62e3c0568ba70cbe08dc02192b70fae2ea450286a317823c8c649913500a100365d38237001a16640fb8a0505ba3bea095c26104ca087a093c7b100a100a60148244824b00a40b24123805221e2076c02901d904860148166823300a4839411380523252086c0291a09041e0148e56820700a490f40fb805221f207bc029093103c6014909c81cf00a469640e3805234ba06ec029054d035e014832881a700a48d440bd8052349a05ac02921fd02be01490cc815700a44fd409d805220aa043c029183d01f6014885480f300a479f407780520d4a035c0291ec50156014867a805f00a4319402585be2dd4095401980520a8c010867b01361a8c3288c3702f5000600f802f17ca00bc00f800b0002155400c4001805e049c0178019003e00bc846865f0fbe1d943f087a900d61f643958063000201e40e9800b00ca009403b807d074a108c7218de71d76037c0bb805480fb3af47228de91ac2097406f817702b6112c29c40778052153c0e9807680d701ac03283ad071e049c097807d20fa22a203ec0ad00c6000403c907d1c8e3afc6f5825d01be05dc0ad908d085e359428a853880ab09740ad402f803e074c0d08029003e074c0058055008214bc32f87d90e5600bc03bd27b235100be005801f00aa0104017855500ca0d9c03b800b003e0154020802f0aaa14bc03e81bb00ae380203ec00b003e0154020802f0aaa074c32f87d9004a03e4395852f00ca02ac04e40778052002c00f8055008200bc2aa81d30a5e01dc73591a880ef019422b8366805f002c297802f00ca02bc05d836104ae014403b807d07e644d422b407d805201f480b4055805200bc00f81d300160194056865f0fb21e1401280f9010e02bc1b0855100aa11fc12b846300a202f41f99017091e125c24a91a9016a138c89481c701e6059a05ec45708120fe490c84c31c0241b205ad01724323d12057c0650ab2100409185310a5a432a043c00b003e153c2aa865f0fb21cac0e9806501f202ac04e81b5010d02ae01480f903a6067c09c927b0931027609c8497138900be00f800b00ca17342ab855308ae1002012cc0f1a99007e012800b002a007c0848020804b02ac028800b037a0d8412b8acb004a002c03281bd06c202ac0288257015e1f843d487d71e461f643c88015003e02745c7810d02ea21940178c88804b002c0de83610156014412b8024815f010c7f785810cb102ae005801503c2007a04ec665013900960218ba8803f002c00f8175027a010c2ed86590fae3c8c3ec87850e56010c0de8361002a0094483891f050e02f42c5922f0315009614e872b201e25f49378298803f002c00a80250b9a39741b085a50702007c32f87d90f0a02b423f8463001614b4055406d917e233a012c18b159600a400580650346169400a85cd1cba0e0401286630c8a19643f087a90fae3c8c3ec87910e5601040ba8ba910ca0a7491782af13ea3ae45c7810d005e01442718d3d06524274702882c804b2a540368ba0803f068c005859915d6244428e801f152a19643ef87b9004a01b68078918804b2b244bd8b9d140a15a200fc00b0b32244428e862d00da002c00a85990082173463381a315d619643ec87851cba009410881f706c205d40c580af04b2436c00f91230262281407b8286815f42342078ccd22460cbc37d406d834605d42c5866315d619643ec872b01a618d43e1806d120e11ec46d406d815e1f5c79187d90f7a1cac26f806d016a0c2479540d3847e3ca2068c4e300a103265418f050236235a053c04314e23c1456740a58086014417b8b8f1926029449f89f703b229c2052c04305ee2e3c6498e12814723f44198e75139a171455f406d95ea16fc55684df159501368a88aad0c8a2b3c0e68abe808b0a144f2400b80160112017c4cf09de296c649915f08860bd41798dcf03ae041c3b686f920ee31cc258859f08d60eea005c0a512521914005802f0cb21f643958b97168a2452017c02f009a0294495800d001601b40da8e7511ea3fbc3ec87910f0a198427381b7059a1c8c04ec1e100a101b6574806d1ce90136187802f805e002c12d402f814a002c006802f15d2197c3ec804d036a02b45cd8d77021e01fe0a48050809b01940068bd10cbe1f843d487d90f0a1cac0518b6f03a6216472c819f01f2497c03f8b9a805f3fbc3ec8785005e013203fca4900a101360148383036a028c005806508ae166c03f840101f604c42478495091608040e381ef009a48ec02884ef16be29245c7402f82a208d418b809b036a45bc04e859b0e7633d46b38e49005e179c38340a580162a2a03fc13700fd0276096807f8b36006203bc05100ee171c70c85c700fe453404e80a50ce614bc05d889513ae2482052c6730a5e171c05d80a5158a3302052c5c71c31027603f8f6d1129) (q (ReplayFast.packedGroup 6 0x3240e982b10a4e3ad20afc10f00fe051c00380510c5a0d6c2e78935120617a42af414780fe043c0a3415b818202dc3fe4081810212ba032cc8700ca36b20a9cef5095638820a7c4351099011e26784d3008d053607a80e900a101961d38064829712942874149894a0f52028c4c500a1051e263805082831324028413f87820142099c3c900a104ae1e680508253052c0284127879e0142091c3c500a104862848050823b141c028411b8a02014208cc50500a104560a68050822711d4028411188ee0142087c4e500a103d6237805081d714dc09040a58a4e191c3308111076e11943df87950f8e3e92044c4d315b901ce22b80af014a022202dcc6b00e6383a022c04500b50386257805c808b011c0228ba5246e48f41158de305d60382074c50300a1039e016898081c3016c0238e0f0089037e0d2813281b711942689138800300045f440258002009201dc0010075034e00081a6819b00040a340c980022fc205dc0011a6902be00083e2815700041e540a98002264a053c00111fd02960008b7481470004522409f8002323a042c0010dad0206000928a80db000458240678002224a031c0011639017e0008b5080bb000455e405b80022c02026c00116f1011e0008b64808b000447d404380022472020c00117b500d60008bfa806700045d3402f8002297a011c78f1e4612a43e5401f8002071200ec00117e900560008af28023000450f400b873a0efc1af40078e420142001c4ef171d0006003822b0002000c00540018002001c115805c801b040447c40018002002c003822b0002000e25180368003001c2e380010caa14d40018877112a02ec00681f910e60824091400d8caa019c05782c504fd000e00380010a6a02040018015001a011c0f38555000e171c000853500a2307422b806506ce197c3ec8785000e062c02182dd052611b446180e91492027c0228afc801b000c00a8001046e401a001c007000220f429a8003040a00342b98229107a00ac15285f706bd003602d8c268007000400880070002197c3ec872b00060a6c43981bd03a6072a001c00700020b74006855503a614d405580510caa00bc231811d000602b402180650cbe1f7c38c82b50316008c85f801d05b207d42bd8063043e1f443b0846101d2097c06f81150d090076021865f0fc61d343ef87190fb21e14395818b05d600746be87f70f9a2e3c541811b101613e427b812b09e60bdc1b88365055a03f414f81ce803b03a45d4831b07be3a22006c0070b8e00d2001c0070b8e00d400380010a6a000c15180d28007001c0008043107a002407a845f019a000c0758f4900a215540e9800d1c02408c070844900ca197c3ef87190316454c31882dd026200740fa821f004603a40a78a550f8a066c46f401d800e00040218535180e175432f87e30e9a0b7416c82eb0f9a03a418d8b1e801b001c000883d001203d422f80cd0022000e29a8c9d120615541a8400180060b7c00081748007001c70285c70a6a000c05d827f000e22541b0865f0fae3c8c3ec8785003e00cc2ea800d01d60292001c003001b08ac0034003803e00340018767200d000e003800d0012000c0d881b90081000e00385350b8e007c0e98065001a03ac028804d217e00241ed89db0aaa062c32f87d90f221cac7029009200e011c00e8573184e0ebc02f813b1a722b6463f821b075609ec07a8d8b02a6000a02fc0ad221a12cc5c784ef014d007603280070f8a053c11780b3003901360c580430cbe1f643958007009a017c04f890680bf197c3ec872b0191013603688dc803b01940c5845f1fa20a541b387d1094e24c42368129043611841a58fdd08f1003600e8007001a06c40dc85ef184e0f34020c22f01890036003801f200e011c0e187cf2012007422b855500ca02b402181d31c0a14d40c5923b009a0e84237809905ce0b84117800d04fa036c06285050339003632f87df0e32088c0068ad9075609ea006c00d155a0102026c45700ca010c1b3865308de301c04c8b8b0baa0b9c27587c504a2010605188ce803b007c0e9804300ca02b400680510cca0132006c2911175001e0ba805f000e021400f81d3015a20cc73a880d159604246bf40078946010c02f86a3010a173c003800d015a082c2718054801b173c00a81d30cbe1f6431a8275099a0152003c08500be010c0ba86a30082197c3eb8f23003a08dc00682a3000e039c0548d1d123d02a635180410cbe1f5c79180a917ba1f341758db48153403c1108917226a02a2073c5bd01ba0bb45f78b7b16c602a68d28050800f2fdc807891905da01440038342810b02140ba86bb201e008445e85bf1231021604280ad1559021632f87d90e56010c0c586352526021405687c2810b18543318a1d24de32d2040c2a30155017e02f801d04b5017e00e805f01023fbc3ec879100160084767901b027601445e6880300190206021801d17d5017e01b805f01020144020865f0fb2007400684d1021d0206020865f0fc61d3400e8b1705462dfc0a482eb1ca235da02fc043003a2fac40b8041003a2dac55684dd0019012625b8050806b14bc5d985a5038208c40894023806a4b5a00ec023027e010c024801d00be02043308b76810302b400e853f102e4ada02fc65f0fb21ebc0f6860b0c22197c3ec83730c360212024c01d169e007458c80430cbe) (ReplayFast.packedGroup 6 0x4c00dc37f0702288a009c2a90556008413c82e7004214bc02b818108bd003e332800f0006004c056801b0192000428f80e68037000c009828a801f00c404580030042006c1d78665015a270c007866d0e6600dc17482eb004e314c3458079002a010401284f10022019c031803302ea01348f28f05040e00f407e81d505020ec2013c665004d00de00189c3015a01bc327802104620b9433287eb0f2e04ec25884eb0d3e1a6c33985b103a22d5c2f88c9b001e270c00a80ad0cda1ccc03e8a23011a05d446491e48063000c149864f000600c494d8489010d006e001806f0cca02b44e1864f00422a24275929b003614ec0148f990f061dcc5b4855f015e0d841f8804c8053000c01b401b9386000c03780ad151213ac33287eb0f2e12d409d80190c9e326c010801b0c5e0b8468185b70d3617c433988190095009e6138001002a05d40ed8ed0803702b4001806f0cca270c3f58797096a04ec17482eb151213ac327929b0cca004403189c3015a1f0c3a392cf031500663278013000600841188c9b0d4e16d434f869706220b843398103003621340a7815b00320b2c38885e9037a165463c401b87860314048881902d900667ae809d24fd004e0018021020a00dc0018021046217ac5fc81050c9e003c7be807306aa008429a815b09ce02f41c08851037a3804475400f80060c3400780211ade1512007c003246e01fc64d813b004213ac009824d014e003a009c0a9001f01d40194003800600040078071003648dc09d807f0026011c2ea860709d616ec0344013801e006c1138225054619441ff830d00e2167400185d10136139c00c80290026013a00dc01b05ca009c273809b0f6635da013c00f000601c4013803b80fe043c0a64027800202b433186370b761fac3c5848505ee00ca00dc003000201c42dd8225044e006c12480130076009c275805d027601fc034c0750112017a02ec00f003608941248227002600ec01380ad0006000403885210b7618dc035810f023a07fa01dc64f001d009e112822700360924009800f0d3600ec34f4013801e000c00080710c9e02b4009822d0d3d004e05a80271aee004c0a28c15026d009e06a80688037089c11280710b3a003c02e85d101361e7c00d864f00f601dc28580271ad901ee273809b0ba2089c6bb8df305ce00a45114027983202c48f5802701b101de07f822500ee050c68d910a80ef0ba4315869f035a29f200dc4e70ba2089c112807f05d235dc16582ab016201a400d405d844a01c400781750006000403b85bb0cc6442c86e80ad1ada03a4338808f04b2074c7688d01076e017203bc003000201c42ea85210b7618dc0568eaa8077000c00080710b7614842ea800f0c6e19cc344804705d218c401d8050808f000c00080710b76148431b807f0077011c7554017802e05d200dc00700a2044c49a400f803600ec06e800f0d4500ee00d810f00fe00ec00d810f00fe1a8c02a807705d20894127863102da0504028843f103101de0018001045602ac00d810f00fe00d41758227049e0b840b6816f1182063403d8147028241bc089811100ed01ee00e83af1f4a032432a810310fe0f4c003807782163d7200dc22b0006000400e8521003602ac023863700d701341db8d06803701ac06e801b0d4501ae035804080df1194019406b80060004037806b006a19842678637239d01ae037813b006a01ac038c22b003901be01a804d0066133c03d406b876e31cc8e58b8e8077089436e80f5003f007c028401b836a35da007c4e7013601c403f8d77044a1b7403480c5027e051a001c22b0212003c0018035009a007401983b7015e006c27780408007003c001810f0d461bea001c00300fe043c0af82250dba007e08c811b0189006e0aa817d223a055a001c109001e08ac00186530192027c0fb806e8007042429980031d9e0424115801d003e00ec0264003821202bc00180c9001e08ac00e801b06c201aa00dc0af08ae00740268033076e0554786801b041a0522037c457015e158c2cc8f1a800708ac0078563013e05d431d801d0212007c0268035076e029400190de80370edc1258f0d0292110400d406b809a0edc0ab876f0f1e00d40208da9006500ee09d8088801f173c007806b021e193c090929a801f05d4084822b003e03e4090803b001e19441518e970c0e074403780c917220c9403b8a7f126501be2ea80470c76222c00e400f85be00ec07c85cf0212011c0ba863b0456007400780b70182030c12c809500de0324512804c80df04243268b91064a405c7be400f8076173c037800f04b101be07c8121193608ac0848149011e11740628143015e054c778400f807603e4090822b021205d400e801f04fa003c08b810705d601bc313864d05ad041e0238663040e018a037c1090d361a7c03782ef020e2e4208bc00f14a200ec07c81210c5e0b8417382d71b7e0b4a01dcc9b03ce079407c817504560074084801f007614b408b82a301c5045e0e980470cc63b4400a403b83ca074c07c8109008e08ac00e866302ea007c107811702c600ea08bc2a3022d058e16f80c900a60052090c4eb02ea18ec115801d0242462c01941218212013207cc17504560074084801f00fe043c91b86fb02be0474090868d0d121a1c17482250c620a6c31780c50282023c1d78e851bee05bc7be819301f2)))) (q (q (ReplayFast.packedGroup 5 0x3c3f487bb0006010c01a886b018e4a3c0e9836117220322007c00f045600bc0098227054600642968db480332bbc07140138456018c00180bb0066365c175801301460c72009c0350e8e1d1439587851e4608cc1578cc703a6183c1b086831722027a007c03502ea000c02180bb00c600543968040800f003c0038020801f00940ba8d97017600cc0088043002a0a74007806323ca1cc4380804101461cb406f80cf025e00d4332804d01a20062007c041004a005401981750176365c8f28f79004e00a40098189001d004e0ba8025002a02ec0198189002500a631d84af047619840078034804f009400a81750176365c1018de3010100962518175019a00440c5806303b20acc39587470146400200cc0330202365c7c087030cca198c07a80e9029a04f400e813b02660584041804c802716e405380a90a5e012409980d10232046c83786090ca603b2007c0e90d510036006805e801312bc00a40078026171c002c175003200942738005027600240198007001e002c01a818b002a01049178d751005006e00a801b031500960c5800301520024003803309a219940058015003700fc0ba401980c605d4005801900120054178829d0e92062a00cc00f00690026019800b003200240ba40198946018a009c0290006008400c82310026139c05c8767000a0b9c07d4013815e004a00cc0030946381406480ad005a07ac000800b0b2a30bc737819901a5004e2cd8457005a07ac747400b80060042004c007062e1344332800900b2062a004c00f0b8a01343518078800f01fc00340058006008411880070cca001405b81b5009647fc00480c90b4e286c0568b3f00160dfc1b08001014e2932002cecf0006008464d8231000e054400c816d0096004c7fb80050122213429d835500360ba407885b301f603dc0648215015e05646428e208037000c0078021193600640b6804b00263fdc0028007012221341aa835b0166052c0b5862b115900161188005014206ac15582788027000c00780070026052c180885701c9004e0018021193600640b5804b0462004c077800f00060084170804b0b4e043459f86530b59004e001800f0042326c00c816d02d6012c00980cb04620ba4199862f0556047c07585ac8027326c06286bf0339001e0878055001e000c0108c9b000e04ac0a38141088e2c42003c10f000600840098231003605ac025802b000e04440a085b50922027200dc6a3003306bc492400f801e00ea009c113024e0502007c64f0006008400780a7015201e4009868b0d1a309c172801880270084297801303a20ba464d82310036015c2af80c5012e024409240138552) (ReplayFast.packedGroup 4 0x1cc41b080d100263c8c3d48e5d0d56009c07a865300522e2c27586810baa3df2014c0f5073e123c48180f300a1009e0328c87092e00e478f8138804b00d401080cd03ee02140648015031638140fd805302623682010c5b900090036003822b0486000c00e800d00420334186800302ea007c6cb864f0c321754074869e8043000c0ba801f1b2e0074331800900060332006c1750c76000c00e8663003e00941db800d008a0082012c003003e365c012812d246d009600181750cc60062010cd97003e0034070401f815208ac0174017801e005c09480c1016606ac31880bf003e003c00b81291d9e08ac6f18175000603440178018802f089400b80250456378c0178020804b005c318800f01a2009c0918024804f03442e882ab0c620184549813f004b0b9c0a04021854605d400180199b2e005406684ae802f003c0ba80031b2e00d4330822b003a005c0008019005e0e343e0928f0026032200cc5cf01a22da400c80d715260ba409f8227049204545d690e08033034412c80610126045408880c5027e050200bc1750006010c00e86610b7600cc424818a802703d404c400f8456003c0368de3000218dc001804300c6004c0ba80bb00b60102009c00f00da000c6cb800100c600d400b8014801f05d4001863b1b2e08ac00e8de30066)) (q (ReplayFast.packedGroup 3 0x1400b81d302ea033472c4009801208d400680350cc2002c0ba80030002128c00c40098066013426e8001001a00d433080030022128c00d400382ea001c001804300c6365c00080bb0e06003c0208cf7027608ac91b801d0cc60022002c0b90009000e00180068003007c00980010b76007411580a68043128c007401382ea00cc01280070026008405d80630086003c0208027027648dc0c48014804f33dc06d86fe804b001c00980210176010c33580d101ea003c051814d0276057400a82890a89004e00382430456128c01a8041004203340ba8043006616e400a829d0c920094296865303fa2d1471d81890e52) (q (ReplayFast.packedGroup 1 0xcc31c80ad000201043f4867d000e008400a8649000a13bc2328023053608ac09a801c800b19f40038021002a02b401986390002198433687330012) (ReplayFast.packedGroup 0 0x18001006a090c00340018cc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31650 : (runProg 6 (evenMask 217) (s31650,get4 s31650 0) p31650).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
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
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 51] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h52 h56 h64 h76 h84 h85 h90 h93 h94 h107 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u21 := (R u85 Z1023 85)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u106 := (R u108 (R u107 (R u76 Z2272 76) 107) 108)
  have u112 := (R u108 (R u107 (R u76 Z2275 76) 107) 108)
  have u100 := (R u108 (R u107 (R u76 Z2277 76) 107) 108)
  have u124 := (R u108 (R u107 (R u76 Z2278 76) 107) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s31650 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3931,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,(R Z5290 u124 124),Z938,Z938⟩,⟨Z1956,(R Z5989 u28 28),Z1956,Z1956⟩,⟨(R Z2876 u120 120),(R Z7276 u52 52),(R Z2876 u120 120),(R Z2876 u120 120)⟩⟩,⟨⟨Z247,(R (R Z4666 u112 112) u124 124),Z247,Z247⟩,⟨Z1184,(R (R Z5397 u90 90) u112 112),Z1184,Z1184⟩,⟨(R Z2159 u44 44),Z6733,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3232 u64 64),(R Z7537 u52 52),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z459,(R (R Z5014 u106 106) u112 112),Z459,Z459⟩,⟨(R u93 Z1582 93),(R Z5606 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u107 Z2438 107),Z6864,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3456,Z7776,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5156 u84 84) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1757,(R Z5762 u106 106),Z1757,Z1757⟩,⟨Z2655,Z7057,Z2655,Z2655⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4191 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5311 u56 56) u120 120),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1981 7),(R Z6226 u52 52),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2951 121),(R Z7357 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4906 u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u57 Z1250 57),Z5437,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u107 Z2234 107),Z6761,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3294 126),(R Z7591 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5057 u84 84) u90 90),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5655 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2512 57),Z6890,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3534⟩,⟨⟨Z761,(R (R Z5188 u84 84) u124 124),Z761,Z761⟩,⟨(R u107 Z1808 107),(R (R (R Z5783 u56 56) u106 106) u120 120),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2725,Z7106,Z2725,Z2725⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4303 u56 56) u90 90) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u21 21) u30 30),(R (R (R Z5349 u56 56) u90 90) u120 120),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R u71 Z2019 71),(R Z6534 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3019 57),Z7439,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4937 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1365 u28 28),(R Z5465 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2339,Z6788,Z2339,Z2339⟩,⟨Z3351,(R Z7694 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5080 u84 84) u90 90),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),(R (R (R (R Z5705 u56 56) u100 100) u120 120) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2579,Z6933,Z2579,Z2579⟩,Z3611⟩,⟨⟨(R u65 Z840 65),(R Z5212 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1899,(R Z5833 u124 124),Z1899,Z1899⟩,⟨(R u62 Z2789 62),Z7157,(R u62 Z2789 62),(R u62 Z2789 62)⟩,Z3806⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4539,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),(R Z5372 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6682 u52 52),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7473,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4988 u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u93 (R u85 Z1484 85) 93),(R (R Z5492 u112 112) u124 124),(R u93 (R u85 Z1484 85) 93),(R u93 (R u85 Z1484 85) 93)⟩,⟨(R u62 Z2368 62),Z6831,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3390,(R Z7743 u28 28),Z3390,Z3390⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5128 u84 84) u100 100) u106 106),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1712,(R Z5734 u112 112),Z1712,Z1712⟩,⟨Z2612,(R Z6994 u28 28),Z2612,Z2612⟩,Z3649⟩,⟨⟨Z884,Z5262,Z884,Z884⟩,⟨Z1928,(R (R Z5854 u56 56) u120 120),Z1928,Z1928⟩,⟨Z2843,Z7239,Z2843,Z2843⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4082 u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z958,(R (R (R Z5295 u56 56) u112 112) u120 120),Z958,Z958⟩,⟨Z1961,(R Z6022 u52 52),Z1961,Z1961⟩,⟨(R u57 Z2938 57),(R Z7285 u52 52),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z270 u8 8),Z4679,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R (R Z1205 u8 8) u56 56),(R Z5404 u90 90),(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u108 (R u107 Z2216 107) 108),Z6739,(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨Z3245,Z7549,Z3245,Z3245⟩⟩,⟨⟨(R u76 Z467 76),(R Z5029 u112 112),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1589,(R (R Z5615 u106 106) u124 124),Z1589,Z1589⟩,⟨Z2443,Z6869,Z2443,Z2443⟩,⟨Z3471,(R Z7801 u52 52),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z733 71),(R Z5171 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1762 u100 100) u106 106),(R Z5767 u106 106),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨Z2659,Z7069,Z2659,Z2659⟩,Z3712⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4223,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 Z1056 85),(R (R Z5317 u90 90) u106 106),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨(R u7 Z1990 7),(R Z6342 u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7372,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4914 u84 84) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5450 u100 100),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2304,(R Z6769 u28 28),Z2304,Z2304⟩,⟨Z3319,(R Z7596 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5063 u84 84) u106 106),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨Z1641,(R (R Z5668 u100 100) u106 106),Z1641,Z1641⟩,⟨(R u57 Z2524 57),Z6894,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3563⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z5195 u90 90),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,⟨Z1825,(R (R (R Z5787 u56 56) u106 106) u120 120),Z1825,Z1825⟩,⟨(R Z2744 u21 21),Z7123,(R Z2744 u21 21),(R Z2744 u21 21)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4342 u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u85 Z1105 85),(R (R Z5355 u90 90) u100 100),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨Z2030,(R Z6550 u28 28),Z2030,Z2030⟩,⟨(R u57 Z3031 57),(R (R Z7451 u28 28) u52 52),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4945 u90 90) u112 112),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1375,(R Z5469 u106 106),Z1375,Z1375⟩,⟨(R Z2346 u125 125),(R Z6796 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3357,Z7707,Z3357,Z3357⟩⟩,⟨⟨(R u93 Z635 93),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u1 Z1674 1),(R (R Z5710 u106 106) u112 112),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2585,Z6941,Z2585,Z2585⟩,Z3616⟩,⟨⟨(R u85 (R u65 Z849 65) 85),(R (R Z5219 u56 56) u120 120),(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨Z1905,(R Z5837 u124 124),Z1905,Z1905⟩,⟨(R u126 Z2806 126),(R Z7178 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,Z3824⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4579 u56 56) u106 106) u120 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R (R Z5377 u90 90) u106 106),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R u57 Z2093 57),(R Z6710 u52 52),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 Z3182 62),(R Z7491 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4998 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5498,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z6839 u28 28),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨Z3424,(R Z7749 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z699 u94 94),(R Z5140 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1720,Z5739,Z1720,Z1720⟩,⟨(R Z2635 u52 52),Z7009,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3663⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5267,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1934,(R (R (R Z5860 u56 56) u120 120) u124 124),Z1934,Z1934⟩,⟨(R Z2850 u56 56),(R Z7250 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4114 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5300 u56 56) u120 120),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,(R Z6094 u52 52),Z1969,Z1969⟩,⟨(R u57 Z2942 57),Z7299,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z288,(R (R Z4711 u56 56) u120 120),Z288,Z288⟩,⟨(R Z1229 u84 84),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6743,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨Z3255,(R Z7566 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R (R Z5039 u56 56) u112 112) u120 120),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R u93 Z1595 93),(R (R (R Z5635 u56 56) u112 112) u120 120),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2458,Z6877,Z2458,Z2458⟩,⟨Z3498,(R Z7815 u52 52),Z3498,Z3498⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5176 u84 84) u112 112) u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1768,(R (R (R Z5772 u106 106) u112 112) u124 124),Z1768,Z1768⟩,⟨Z2665,Z7077,Z2665,Z2665⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4243 u56 56) u120 120),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u93 (R u85 Z1067 85) 93),(R Z5322 u90 90),(R u93 (R u85 Z1067 85) 93),(R u93 (R u85 Z1067 85) 93)⟩,⟨(R u7 Z1996 7),(R Z6409 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7406,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4921 u90 90),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1312 u28 28),(R Z5454 u106 106),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2318,Z6779,Z2318,Z2318⟩,⟨Z3326,Z7612,Z3326,Z3326⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5069 u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨Z1652,(R (R (R Z5684 u56 56) u100 100) u120 120),Z1652,Z1652⟩,⟨(R u121 Z2541 121),(R Z6899 u52 52),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3569⟩,⟨⟨(R u76 Z790 76),(R (R Z5201 u90 90) u112 112),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1873,(R (R (R Z5820 u56 56) u112 112) u120 120),Z1873,Z1873⟩,⟨(R u85 Z2758 85),(R (R Z7135 u28 28) u52 52),(R u85 Z2758 85),(R u85 Z2758 85)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4474 u100 100) u106 106),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R (R Z5361 u90 90) u100 100) u124 124),Z1114,Z1114⟩,⟨(R (R Z2053 u8 8) u56 56),(R Z6594 u52 52),(R (R Z2053 u8 8) u56 56),(R (R Z2053 u8 8) u56 56)⟩,⟨(R u121 Z3057 121),Z7461,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4955,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1388,(R Z5481 u112 112),Z1388,Z1388⟩,⟨(R u62 Z2354 62),(R Z6808 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3375,(R Z7725 u52 52),Z3375,Z3375⟩⟩,⟨⟨Z652,(R Z5098 u84 84),Z652,Z652⟩,⟨(R u65 Z1694 65),(R (R Z5715 u106 106) u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2596,(R Z6957 u52 52),Z2596,Z2596⟩,Z3632⟩,⟨⟨(R u85 (R u65 Z856 65) 85),(R Z5240 u112 112),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R Z1919 u69 69),(R Z5842 u112 112),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u126 Z2818 126),Z7197,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3835⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4641 u124 124),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5381 u90 90) u106 106),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6718,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3201 126),(R Z7512 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u65 Z424 65),Z5004,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,Z5505,Z1560,Z1560⟩,⟨Z2405,(R Z6843 u28 28),Z2405,Z2405⟩,⟨Z3430,(R Z7754 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z704 u94 94),(R (R (R Z5145 u56 56) u84 84) u120 120),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1727,(R (R Z5744 u56 56) u120 120),Z1727,Z1727⟩,⟨Z2644,(R Z7020 u52 52),Z2644,Z2644⟩,Z3672⟩,⟨⟨(R Z915 u90 90),(R Z5272 u106 106),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1945,(R (R (R Z5866 u56 56) u120 120) u124 124),Z1945,Z1945⟩,⟨Z2865,(R Z7256 u28 28),Z2865,Z2865⟩,Z3877⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4150 u84 84) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z973,(R (R Z5307 u56 56) u120 120),Z973,Z973⟩,⟨Z1974,(R Z6163 u52 52),Z1974,Z1974⟩,⟨(R u57 Z2946 57),Z7325,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z292,(R (R Z4726 u56 56) u120 120),Z292,Z292⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5414 u90 90),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2225 107) 108),(R Z6754 u28 28),(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R Z3259 u125 125),(R Z7586 u52 52),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5051 u56 56) u120 120),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1614,(R (R Z5647 u56 56) u120 120),Z1614,Z1614⟩,⟨(R Z2478 u64 64),Z6885,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3512,(R Z7846 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z749 71),(R Z5182 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1790 u43 43),(R (R Z5777 u106 106) u124 124),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R Z7093 u52 52),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2717 u84 84) u100 100) u120 120) u124 124)⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4297 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1089,(R Z5326 u90 90),Z1089,Z1089⟩,⟨(R u71 Z2012 71),(R Z6442 u52 52),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7418,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u71 Z327 71),Z4931,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,Z5460,Z1358,Z1358⟩,⟨Z2328,Z6784,Z2328,Z2328⟩,⟨Z3333,(R Z7632 u52 52),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5073 u84 84) u90 90),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R Z1656 u94 94),(R (R (R Z5695 u56 56) u100 100) u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u121 Z2548 121),Z6919,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3579⟩,⟨⟨(R u76 Z801 76),(R (R Z5206 u90 90) u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1893,(R (R Z5825 u56 56) u120 120),Z1893,Z1893⟩,⟨Z2772,Z7151,Z2772,Z2772⟩,Z3789⟩⟩,⟨⟨⟨Z88,(R (R Z4507 u100 100) u124 124),Z88,Z88⟩,⟨(R Z1128 u94 94),(R Z5367 u90 90),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6623 u52 52),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7468,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z4960,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1392,(R Z5486 u124 124),Z1392,Z1392⟩,⟨(R u62 Z2362 62),Z6812,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3384,(R Z7736 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z663,(R (R Z5120 u84 84) u112 112),Z663,Z663⟩,⟨(R u65 Z1701 65),Z5728,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2607,Z6983,Z2607,Z2607⟩,Z3642⟩,⟨⟨Z875,(R (R (R Z5255 u56 56) u100 100) u120 120),Z875,Z875⟩,⟨(R Z1923 u69 69),(R Z5849 u112 112),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2838,(R Z7213 u52 52),Z2838,Z2838⟩,Z3859⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4658 u112 112),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1174 71),(R Z5393 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2141,Z6724,Z2141,Z2141⟩,⟨(R u126 Z3207 126),(R Z7524 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z440,(R (R Z5009 u56 56) u120 120),Z440,Z440⟩,⟨Z1578,(R (R (R Z5595 u56 56) u100 100) u120 120),Z1578,Z1578⟩,⟨Z2417,Z6848,Z2417,Z2417⟩,⟨Z3446,(R (R Z7766 u28 28) u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5152 u84 84) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1735,(R (R (R Z5750 u56 56) u120 120) u124 124),Z1735,Z1735⟩,⟨Z2648,Z7046,Z2648,Z2648⟩,Z3690⟩,⟨⟨Z924,(R Z5285 u112 112),Z924,Z924⟩,⟨Z1951,(R Z5871 u124 124),Z1951,Z1951⟩,⟨(R Z2872 u120 120),Z7267,(R Z2872 u120 120),(R Z2872 u120 120)⟩,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z3947 u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5291,Z940,Z940⟩,⟨Z1957,(R Z5990 u28 28),Z1957,Z1957⟩,⟨Z2877,Z7277,Z2877,Z2877⟩⟩,⟨⟨Z267,(R (R Z4667 u112 112) u124 124),Z267,Z267⟩,⟨Z1187,(R (R (R (R Z5400 u56 56) u90 90) u112 112) u120 120),Z1187,Z1187⟩,⟨(R Z2160 u44 44),Z6735,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R Z3233 u64 64),Z7539,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z460,(R Z5015 u106 106),Z460,Z460⟩,⟨(R u93 Z1583 93),(R Z5609 u106 106),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u107 Z2439 107),Z6866,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3458,Z7777,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5165 u84 84) u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5764 u106 106),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨Z2656,Z7060,Z2656,Z2656⟩,Z3703⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4195,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5312 u124 124),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z6266,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2952 121),(R Z7359 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4910 u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5440 u56 56) u120 120),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u107 Z2241 107),(R Z6762 u52 52),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u124 124),(R Z7592 u28 28),(R (R (R Z3315 u112 112) u120 120) u124 124),(R (R (R Z3315 u112 112) u120 120) u124 124)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5058 u84 84),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1637,(R (R Z5656 u100 100) u112 112),Z1637,Z1637⟩,⟨(R u57 Z2515 57),(R Z6891 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3545⟩,⟨⟨Z768,(R (R (R (R Z5190 u56 56) u84 84) u120 120) u124 124),Z768,Z768⟩,⟨(R Z1814 u100 100),(R (R Z5784 u106 106) u124 124),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2731,Z7119,Z2731,Z2731⟩,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4321 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1101 u21 21) u30 30),(R Z5351 u90 90),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R u71 Z2021 71),(R Z6538 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3020 57),(R Z7445 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4941 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1368,(R (R Z5466 u106 106) u112 112),Z1368,Z1368⟩,⟨(R Z2342 u125 125),Z6790,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3352,(R (R Z7695 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u93 Z628 93),(R (R (R Z5081 u84 84) u90 90) u112 112),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u1 Z1668 1),(R (R (R Z5706 u56 56) u100 100) u120 120),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2581 u52 52),Z6935,(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3613⟩,⟨⟨(R u85 (R u65 Z843 65) 85),(R Z5215 u112 112),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1900,Z5834,Z1900,Z1900⟩,⟨(R u62 Z2790 62),Z7158,(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4567 u106 106),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1146 7),(R (R Z5374 u90 90) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,(R Z6683 u52 52),Z2083,Z2083⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7474,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),Z4990,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1485 93),(R Z5493 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u126 Z2382 126),Z6832,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3413,(R (R Z7746 u28 28) u52 52),Z3413,Z3413⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5132 u84 84) u100 100),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1713,(R (R (R Z5735 u56 56) u112 112) u120 120),Z1713,Z1713⟩,⟨Z2613,(R Z6995 u28 28),Z2613,Z2613⟩,Z3651⟩,⟨⟨Z887,Z5264,Z887,Z887⟩,⟨Z1930,(R (R Z5857 u56 56) u120 120),Z1930,Z1930⟩,⟨(R Z2847 u56 56),Z7241,(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4093 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z961,(R (R Z5296 u112 112) u124 124),Z961,Z961⟩,⟨Z1963,Z6030,Z1963,Z1963⟩,⟨(R u57 Z2939 57),Z7286,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z271 u8 8),(R (R Z4681 u56 56) u120 120),(R Z271 u8 8),(R Z271 u8 8)⟩,⟨(R (R Z1207 u8 8) u56 56),(R (R (R Z5405 u56 56) u90 90) u120 120),(R (R Z1207 u8 8) u56 56),(R (R Z1207 u8 8) u56 56)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6740,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨Z3246,(R Z7550 u52 52),Z3246,Z3246⟩⟩,⟨⟨(R u76 Z477 76),Z5032,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u93 Z1591 93),(R Z5616 u106 106),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u107 Z2444 107),(R Z6872 u52 52),(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3472,Z7802,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5172 u84 84) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1763 u106 106),(R (R Z5768 u106 106) u112 112),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2660,Z7071,Z2660,Z2660⟩,Z3713⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4237,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u93 (R u85 Z1058 85) 93),(R Z5319 u90 90),(R u93 (R u85 Z1058 85) 93),(R u93 (R u85 Z1058 85) 93)⟩,⟨(R u7 Z1992 7),(R Z6362 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),Z7377,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4915 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R (R (R Z5451 u56 56) u100 100) u120 120),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2310,Z6772,Z2310,Z2310⟩,⟨Z3321,Z7598,Z3321,Z3321⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5065 u84 84),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨Z1642,(R (R (R (R Z5669 u56 56) u100 100) u106 106) u120 120),Z1642,Z1642⟩,⟨(R u57 Z2525 57),Z6895,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3564⟩,⟨⟨(R (R Z783 u8 8) u12 12),(R Z5197 u90 90),(R (R Z783 u8 8) u12 12),(R (R Z783 u8 8) u12 12)⟩,⟨Z1831,(R (R Z5788 u106 106) u124 124),Z1831,Z1831⟩,⟨(R Z2745 u21 21),(R Z7129 u28 28),(R Z2745 u21 21),(R Z2745 u21 21)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4359 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u85 Z1106 85),(R (R (R Z5356 u90 90) u100 100) u112 112),(R u85 Z1106 85),(R u85 Z1106 85)⟩,⟨Z2035,(R Z6558 u28 28),Z2035,Z2035⟩,⟨(R u57 Z3033 57),Z7453,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4946 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1376,(R (R (R Z5470 u56 56) u106 106) u120 120),Z1376,Z1376⟩,⟨(R Z2347 u125 125),Z6799,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,Z7712,Z3359,Z3359⟩⟩,⟨⟨(R u93 Z641 93),(R (R Z5087 u84 84) u90 90),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u1 Z1675 1),(R Z5711 u106 106),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2586 u52 52),Z6945,(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3618⟩,⟨⟨(R u65 Z851 65),(R Z5220 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1909,(R Z5839 u112 112),Z1909,Z1909⟩,⟨(R u126 Z2807 126),Z7181,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3825⟩⟩,⟨⟨⟨Z141,(R Z4622 u112 112),Z141,Z141⟩,⟨(R u71 Z1161 71),(R (R Z5378 u90 90) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2100 57),Z6713,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 Z3191 62),Z7494,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4999 u56 56) u100 100) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1553,Z5502,Z1553,Z1553⟩,⟨Z2401,(R Z6840 u28 28),Z2401,Z2401⟩,⟨Z3425,(R Z7751 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z701 u94 94),(R (R Z5141 u84 84) u112 112),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1723,(R (R Z5740 u56 56) u120 120),Z1723,Z1723⟩,⟨Z2640,Z7011,Z2640,Z2640⟩,Z3665⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5269 u106 106),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1936,(R (R Z5861 u56 56) u120 120),Z1936,Z1936⟩,⟨Z2862,(R Z7252 u28 28),Z2862,Z2862⟩,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4127 u84 84) u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R Z5301 u124 124),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1971,(R Z6130 u28 28),Z1971,Z1971⟩,⟨(R u57 Z2943 57),Z7300,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z289,(R (R (R Z4721 u56 56) u120 120) u124 124),Z289,Z289⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5410 u90 90) u124 124),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2222 107) 108),(R Z6746 u52 52),(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3256,(R Z7578 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5041 u112 112),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨Z1597,(R (R Z5636 u112 112) u124 124),Z1597,Z1597⟩,⟨Z2463,(R Z6881 u52 52),Z2463,Z2463⟩,⟨Z3501,(R Z7825 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z745 71),(R Z5179 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1771,(R (R Z5773 u106 106) u112 112),Z1771,Z1771⟩,⟨(R (R (R Z2713 u100 100) u120 120) u124 124),Z7081,(R (R (R Z2713 u100 100) u120 120) u124 124),(R (R (R Z2713 u100 100) u120 120) u124 124)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4266 u90 90) u100 100),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5323 u90 90),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R u7 Z1997 7),(R Z6410 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7409 u52 52),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4926,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5456,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2319,Z6780,Z2319,Z2319⟩,⟨Z3327,Z7613,Z3327,Z3327⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R Z1653 u94 94),(R (R Z5685 u100 100) u124 124),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u121 Z2542 121),Z6900,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3570⟩,⟨⟨(R u76 Z795 76),(R Z5202 u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1874,(R (R Z5821 u112 112) u124 124),Z1874,Z1874⟩,⟨(R u85 Z2761 85),Z7138,(R u85 Z2761 85),(R u85 Z2761 85)⟩,Z3780⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4498 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R Z5363 u90 90) u106 106),Z1115,Z1115⟩,⟨(R (R Z2054 u8 8) u56 56),Z6602,(R (R Z2054 u8 8) u56 56),(R (R Z2054 u8 8) u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7463,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4956 u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1389,Z5482,Z1389,Z1389⟩,⟨(R u62 Z2356 62),Z6809,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3376,(R Z7732 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z653,(R (R (R Z5099 u56 56) u84 84) u120 120),Z653,Z653⟩,⟨(R u65 Z1695 65),(R Z5716 u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2599,(R Z6961 u28 28),Z2599,Z2599⟩,Z3633⟩,⟨⟨Z864,Z5241,Z864,Z864⟩,⟨(R Z1920 u69 69),(R (R (R Z5844 u56 56) u112 112) u120 120),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R Z2821 u120 120),(R Z7200 u52 52),(R Z2821 u120 120),(R Z2821 u120 120)⟩,Z3837⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4643 u124 124),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R (R Z5390 u90 90) u112 112),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6720,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3202 126),Z7515,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5005 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1571,(R (R (R Z5506 u56 56) u120 120) u124 124),Z1571,Z1571⟩,⟨Z2409,(R Z6845 u28 28),Z2409,Z2409⟩,⟨Z3441,(R (R Z7757 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨Z705,(R (R Z5149 u84 84) u106 106),Z705,Z705⟩,⟨Z1729,(R (R Z5747 u56 56) u120 120),Z1729,Z1729⟩,⟨Z2645,Z7021,Z2645,Z2645⟩,Z3675⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5273 u106 106),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1948,(R (R Z5867 u56 56) u120 120),Z1948,Z1948⟩,⟨Z2866,Z7258,Z2866,Z2866⟩,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4151 u84 84) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z976,(R Z5308 u124 124),Z976,Z976⟩,⟨Z1975,(R Z6194 u28 28),Z1975,Z1975⟩,⟨(R u57 Z2947 57),Z7346,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z293,(R (R Z4727 u56 56) u120 120),Z293,Z293⟩,⟨Z1235,(R (R (R (R Z5415 u56 56) u90 90) u120 120) u124 124),Z1235,Z1235⟩,⟨(R u107 Z2226 107),Z6756,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3260 u125 125),(R Z7588 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z526 76) 107),Z5053,(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5648 u124 124),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2480 u44 44) u64 64),Z6886,(R (R Z2480 u44 44) u64 64),(R (R Z2480 u44 44) u64 64)⟩,⟨Z3528,(R Z7848 u52 52),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z751 71),(R Z5183 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1791 u43 43),(R Z5778 u106 106),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R Z7097 u28 28),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124),(R (R (R (R Z2718 u84 84) u100 100) u120 120) u124 124)⟩,Z3753⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4298 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1092,(R (R Z5342 u90 90) u106 106),Z1092,Z1092⟩,⟨(R u71 Z2013 71),Z6506,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7435,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u71 Z328 71),Z4933,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1361,(R (R Z5461 u56 56) u120 120),Z1361,Z1361⟩,⟨Z2332,Z6785,Z2332,Z2332⟩,⟨Z3337,(R Z7689 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z599,(R (R Z5075 u84 84) u90 90),Z599,Z599⟩,⟨(R Z1658 u94 94),(R (R (R Z5699 u56 56) u100 100) u120 120),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u121 Z2550 121),Z6924,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3606⟩,⟨⟨(R Z808 u112 112),(R Z5207 u90 90),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1894,(R (R Z5829 u56 56) u120 120),Z1894,Z1894⟩,⟨(R u62 Z2777 62),Z7152,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4529,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1129,(R Z5369 u90 90),Z1129,Z1129⟩,⟨(R (R Z2079 u100 100) u120 120),Z6634,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7469,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z386,(R (R Z4963 u56 56) u120 120),Z386,Z386⟩,⟨Z1393,Z5487,Z1393,Z1393⟩,⟨(R u62 Z2364 62),Z6813,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3385,(R (R Z7739 u28 28) u52 52),Z3385,Z3385⟩⟩,⟨⟨Z670,(R Z5121 u84 84),Z670,Z670⟩,⟨(R u65 Z1703 65),(R (R Z5729 u56 56) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2608,Z6984,Z2608,Z2608⟩,Z3644⟩,⟨⟨Z877,(R (R Z5256 u100 100) u124 124),Z877,Z877⟩,⟨Z1924,(R (R (R (R Z5850 u56 56) u112 112) u120 120) u124 124),Z1924,Z1924⟩,⟨Z2839,(R Z7217 u28 28),Z2839,Z2839⟩,Z3860⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4662 u56 56) u112 112) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),(R (R (R Z5394 u56 56) u90 90) u120 120),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2143,Z6726,Z2143,Z2143⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7526 u28 28),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩,⟨⟨Z447,(R Z5010 u124 124),Z447,Z447⟩,⟨(R Z1579 u29 29),(R Z5598 u106 106),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R Z2423 u43 43),Z6849,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3449,(R (R Z7768 u28 28) u52 52),Z3449,Z3449⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5153 u84 84) u106 106),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1736,(R (R Z5751 u56 56) u120 120),Z1736,Z1736⟩,⟨Z2649,Z7048,Z2649,Z2649⟩,Z3691⟩,⟨⟨Z926,Z5286,Z926,Z926⟩,⟨Z1952,(R (R (R Z5872 u56 56) u120 120) u124 124),Z1952,Z1952⟩,⟨(R Z2873 u120 120),Z7272,(R Z2873 u120 120),(R Z2873 u120 120)⟩,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3963 u56 56) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z942,(R Z5292 u112 112),Z942,Z942⟩,⟨Z1959,(R Z5991 u28 28),Z1959,Z1959⟩,⟨(R u57 Z2935 57),Z7278,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R Z268 u8 8),(R Z4670 u112 112),(R Z268 u8 8),(R Z268 u8 8)⟩,⟨Z1193,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1193,Z1193⟩,⟨Z2161,Z6737,Z2161,Z2161⟩,⟨(R Z3234 u64 64),Z7546,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z461 u12 12),(R Z5017 u106 106),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1586,(R (R Z5610 u106 106) u112 112),Z1586,Z1586⟩,⟨(R u107 Z2440 107),(R Z6867 u52 52),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3469,(R Z7780 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5169 u56 56) u84 84) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1760 u100 100) u106 106),(R (R (R Z5765 u56 56) u106 106) u120 120),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨Z2657,Z7061,Z2657,Z2657⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4211,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 (R u85 Z1051 85) 93),(R (R Z5315 u90 90) u100 100),(R u93 (R u85 Z1051 85) 93),(R u93 (R u85 Z1051 85) 93)⟩,⟨(R u7 Z1986 7),(R Z6310 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2953 121),(R (R Z7360 u28 28) u52 52),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4911 u84 84) u106 106),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1276 121),(R Z5446 u100 100),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,Z6764,Z2295,Z2295⟩,⟨Z3317,(R Z7594 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5060 u84 84),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨Z1639,(R (R (R Z5660 u56 56) u100 100) u120 120),Z1639,Z1639⟩,⟨(R u57 Z2516 57),Z6892,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3547⟩,⟨⟨Z774,(R (R (R Z5191 u56 56) u84 84) u120 120),Z774,Z774⟩,⟨Z1819,(R Z5785 u106 106),Z1819,Z1819⟩,⟨Z2740,Z7120,Z2740,Z2740⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4323 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R (R Z5352 u90 90) u100 100),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2022 71),(R Z6542 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),(R Z7446 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4942 u90 90) u106 106),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1369,(R Z5467 u106 106),Z1369,Z1369⟩,⟨(R Z2344 u125 125),(R Z6791 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3353,Z7698,Z3353,Z3353⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5082 u84 84) u90 90),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u1 Z1669 1),(R (R Z5707 u100 100) u124 124),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2582 u52 52),Z6938,(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3614⟩,⟨⟨(R u65 Z845 65),Z5216,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1902,(R (R (R Z5835 u56 56) u120 120) u124 124),Z1902,Z1902⟩,⟨(R u62 Z2792 62),(R Z7165 u52 52),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4577 u56 56) u106 106) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5375 u90 90) u106 106) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2089 57),(R Z6702 u52 52),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7481 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4991 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 (R u85 Z1487 85) 93),Z5495,(R u93 (R u85 Z1487 85) 93),(R u93 (R u85 Z1487 85) 93)⟩,⟨(R u126 Z2384 126),Z6834,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3415,(R Z7747 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z679,(R (R (R (R Z5135 u56 56) u84 84) u100 100) u120 120),Z679,Z679⟩,⟨Z1714,(R (R Z5736 u112 112) u124 124),Z1714,Z1714⟩,⟨Z2632,(R Z6996 u28 28),Z2632,Z2632⟩,Z3656⟩,⟨⟨Z897,(R (R Z5265 u56 56) u120 120),Z897,Z897⟩,⟨Z1931,(R Z5858 u124 124),Z1931,Z1931⟩,⟨(R Z2848 u56 56),Z7243,(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4094 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z5297 u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1965,(R Z6062 u28 28),Z1965,Z1965⟩,⟨(R u57 Z2940 57),Z7294,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z284,(R (R Z4683 u56 56) u120 120),Z284,Z284⟩,⟨Z1210,(R (R Z5406 u90 90) u124 124),Z1210,Z1210⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6741,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨Z3247,(R Z7555 u52 52),Z3247,Z3247⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R Z5033 u56 56) u120 120),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u93 Z1592 93),(R Z5625 u112 112),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u107 Z2446 107),Z6875,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3475,Z7803,Z3475,Z3475⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5174 u84 84) u112 112),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1764 u100 100) u106 106),(R (R Z5770 u106 106) u112 112),(R (R Z1764 u100 100) u106 106),(R (R Z1764 u100 100) u106 106)⟩,⟨Z2661,Z7074,Z2661,Z2661⟩,Z3715⟩⟩,⟨⟨⟨Z35,Z4238,Z35,Z35⟩,⟨(R u93 (R u85 Z1060 85) 93),(R (R Z5320 u90 90) u112 112),(R u93 (R u85 Z1060 85) 93),(R u93 (R u85 Z1060 85) 93)⟩,⟨(R u7 Z1993 7),(R Z6394 u52 52),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7378,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4917 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5452 u100 100) u124 124),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2313,Z6774,Z2313,Z2313⟩,⟨Z3322,Z7605,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5066 u84 84) u112 112),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1649,(R (R (R Z5670 u100 100) u106 106) u124 124),Z1649,Z1649⟩,⟨(R u121 Z2535 121),Z6896,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3566⟩,⟨⟨(R u76 Z785 76),(R (R Z5198 u90 90) u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5817 u112 112),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z2746,(R Z7130 u28 28),Z2746,Z2746⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4442 u112 112),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u85 Z1108 85),(R (R Z5357 u90 90) u100 100),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2041,(R (R Z6562 u28 28) u52 52),Z2041,Z2041⟩,⟨(R u121 Z3055 121),Z7454,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z4949 u56 56) u90 90) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1378,(R (R Z5471 u106 106) u124 124),Z1378,Z1378⟩,⟨Z2348,(R Z6804 u52 52),Z2348,Z2348⟩,⟨Z3372,Z7713,Z3372,Z3372⟩⟩,⟨⟨(R u93 Z644 93),(R Z5096 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u65 Z1689 65),(R Z5713 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2589,Z6952,Z2589,Z2589⟩,Z3619⟩,⟨⟨(R u65 Z853 65),Z5221,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1911,(R (R (R Z5840 u56 56) u112 112) u120 120),Z1911,Z1911⟩,⟨(R u126 Z2815 126),Z7183,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),(R (R Z4638 u56 56) u120 120),(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5379 u56 56) u90 90) u106 106) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2105 u43 43),Z6715,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7496,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5000 u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1558,(R (R Z5503 u56 56) u120 120),Z1558,Z1558⟩,⟨Z2403,(R Z6841 u28 28),Z2403,Z2403⟩,⟨Z3427,(R (R Z7752 u28 28) u52 52),Z3427,Z3427⟩⟩,⟨⟨(R Z702 u94 94),(R Z5142 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1724,(R Z5741 u124 124),Z1724,Z1724⟩,⟨Z2642,Z7015,Z2642,Z2642⟩,Z3670⟩,⟨⟨(R Z913 u84 84),(R (R Z5270 u106 106) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1937,(R Z5862 u124 124),Z1937,Z1937⟩,⟨Z2863,(R Z7254 u28 28),Z2863,Z2863⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4131 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,Z5302,Z969,Z969⟩,⟨Z1972,(R Z6131 u28 28),Z1972,Z1972⟩,⟨(R u57 Z2944 57),Z7302,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z290,(R (R (R Z4722 u56 56) u120 120) u124 124),Z290,Z290⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R (R Z5412 u56 56) u90 90) u120 120),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6749,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨Z3257,Z7581,Z3257,Z3257⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z5044 u56 56) u120 120),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1604,Z5639,Z1604,Z1604⟩,⟨(R (R Z2475 u44 44) u64 64),(R Z6883 u52 52),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩,⟨Z3503,(R Z7830 u52 52),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1787 u43 43),(R Z5775 u106 106),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2714 u84 84) u120 120) u124 124),Z7088,(R (R (R Z2714 u84 84) u120 120) u124 124),(R (R (R Z2714 u84 84) u120 120) u124 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4275 u90 90) u106 106),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,(R (R (R Z5324 u56 56) u90 90) u120 120),Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R Z6411 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7413 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4927 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1341,(R Z5457 u112 112),Z1341,Z1341⟩,⟨Z2320,Z6782,Z2320,Z2320⟩,⟨Z3328,(R Z7616 u52 52),Z3328,Z3328⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R Z5071 u84 84) u124 124),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R Z1654 u94 94),(R (R (R (R Z5690 u56 56) u100 100) u112 112) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u121 Z2544 121),Z6910,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3572⟩,⟨⟨(R u76 Z796 76),(R Z5204 u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1876,(R Z5822 u112 112),Z1876,Z1876⟩,⟨(R u85 Z2764 85),Z7145,(R u85 Z2764 85),(R u85 Z2764 85)⟩,Z3782⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4502 u56 56) u100 100) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1118,(R Z5365 u90 90),Z1118,Z1118⟩,⟨(R (R Z2055 u8 8) u56 56),Z6610,(R (R Z2055 u8 8) u56 56),(R (R Z2055 u8 8) u56 56)⟩,⟨(R u121 Z3059 121),Z7465,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4958,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1390,Z5484,Z1390,Z1390⟩,⟨(R u62 Z2358 62),Z6810,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3380,(R Z7733 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z654,(R (R Z5100 u84 84) u124 124),Z654,Z654⟩,⟨(R u65 Z1698 65),(R Z5725 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2602,Z6964,Z2602,Z2602⟩,Z3635⟩,⟨⟨Z869,(R (R Z5244 u56 56) u120 120),Z869,Z869⟩,⟨(R Z1921 u69 69),(R (R (R Z5847 u56 56) u112 112) u120 120),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2825,Z7208,Z2825,Z2825⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),(R Z4650 u112 112),(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5391 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u121 Z2126 121),(R Z6721 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3204 126),Z7517,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z431 65),Z5006,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1572,(R (R Z5507 u56 56) u120 120),Z1572,Z1572⟩,⟨Z2411,(R (R Z6846 u28 28) u52 52),Z2411,Z2411⟩,⟨Z3443,(R Z7760 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5150 u84 84) u106 106) u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1730,(R Z5748 u124 124),Z1730,Z1730⟩,⟨Z2646,(R Z7029 u52 52),Z2646,Z2646⟩,Z3677⟩,⟨⟨Z917,(R (R (R Z5274 u56 56) u106 106) u120 120),Z917,Z917⟩,⟨Z1949,(R (R (R Z5869 u56 56) u120 120) u124 124),Z1949,Z1949⟩,⟨Z2868,Z7260,Z2868,Z2868⟩,Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4162 u84 84) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,Z5309,Z982,Z982⟩,⟨Z1976,Z6202,Z1976,Z1976⟩,⟨(R u57 Z2948 57),(R Z7354 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z294 u69 69),(R Z4904 u84 84),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u57 Z1239 57),(R (R (R Z5416 u56 56) u90 90) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u107 Z2232 107),Z6757,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3261 u125 125),(R Z7589 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R (R (R Z5054 u56 56) u120 120) u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5650 u56 56) u120 120) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6887,Z2507,Z2507⟩,Z3530⟩,⟨⟨Z754,(R (R (R Z5184 u56 56) u84 84) u120 120),Z754,Z754⟩,⟨(R u107 Z1802 107),(R Z5779 u106 106),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2719,Z7100,Z2719,Z2719⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4299 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1095,(R (R Z5345 u90 90) u112 112),Z1095,Z1095⟩,⟨(R u71 Z2016 71),Z6514,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7436,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4934 u56 56) u120 120),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1363 u28 28),(R Z5462 u124 124),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2334,Z6786,Z2334,Z2334⟩,⟨Z3339,(R Z7690 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R Z620 u29 29),(R (R Z5077 u84 84) u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1659,(R (R (R Z5702 u56 56) u100 100) u120 120),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6925,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3609⟩,⟨⟨(R u1 Z814 1),(R Z5210 u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z5830 u124 124),Z1897,Z1897⟩,⟨(R u62 Z2780 62),Z7153,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4531,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5370 u56 56) u90 90) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6646 u52 52),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7471,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z387,Z4965,Z387,Z387⟩,⟨(R u76 Z1426 76),(R Z5488 u112 112),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u62 Z2365 62),(R Z6816 u52 52),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3386,(R Z7741 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5124 u56 56) u84 84) u120 120),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1704 65),(R Z5730 u124 124),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2610,Z6985,Z2610,Z2610⟩,Z3645⟩,⟨⟨Z879,(R Z5258 u106 106),Z879,Z879⟩,⟨Z1925,(R (R (R Z5851 u56 56) u112 112) u120 120),Z1925,Z1925⟩,⟨Z2840,Z7220,Z2840,Z2840⟩,Z3861⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4663 u56 56) u112 112) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1182,(R (R Z5395 u90 90) u124 124),Z1182,Z1182⟩,⟨Z2154,Z6731,Z2154,Z2154⟩,⟨Z3211,(R (R Z7529 u28 28) u52 52),Z3211,Z3211⟩⟩,⟨⟨Z450,Z5011,Z450,Z450⟩,⟨(R u93 Z1580 93),(R Z5601 u112 112),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2426 u43 43),Z6851,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3452,Z7769,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5154 u56 56) u84 84) u106 106) u120 120),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1737,(R Z5752 u124 124),Z1737,Z1737⟩,⟨Z2651,Z7050,Z2651,Z2651⟩,Z3692⟩,⟨⟨Z930,Z5288,Z930,Z930⟩,⟨Z1954,(R Z5947 u52 52),Z1954,Z1954⟩,⟨(R Z2874 u120 120),Z7273,(R Z2874 u120 120),(R Z2874 u120 120)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4055,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,(R Z5294 u112 112),Z943,Z943⟩,⟨Z1960,Z6010,Z1960,Z1960⟩,⟨(R u57 Z2936 57),Z7284,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R Z269 u8 8),Z4677,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1203 u8 8),(R (R Z5402 u90 90) u112 112),(R Z1203 u8 8),(R Z1203 u8 8)⟩,⟨(R Z2162 u44 44),(R Z6738 u28 28),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3243,Z7547,Z3243,Z3243⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z5018 u56 56) u106 106) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1588,(R (R (R Z5614 u56 56) u106 106) u120 120),Z1588,Z1588⟩,⟨Z2441,Z6868,Z2441,Z2441⟩,⟨Z3470,Z7800,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z5170 u84 84) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1761 u100 100),(R (R Z5766 u106 106) u124 124),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2658,Z7063,Z2658,Z2658⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4215 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 (R u85 Z1054 85) 93),(R Z5316 u90 90),(R u93 (R u85 Z1054 85) 93),(R u93 (R u85 Z1054 85) 93)⟩,⟨(R u7 Z1987 7),Z6322,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7370,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4913 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u121 Z1277 121),(R (R Z5447 u100 100) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2300,Z6766,Z2300,Z2300⟩,⟨Z3318,(R (R Z7595 u28 28) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5062 u84 84),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1640,(R (R (R Z5665 u100 100) u106 106) u112 112),Z1640,Z1640⟩,⟨(R u57 Z2518 57),Z6893,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3550⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z5193 u90 90),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,⟨Z1822,(R (R (R (R Z5786 u56 56) u106 106) u120 120) u124 124),Z1822,Z1822⟩,⟨(R Z2741 u21 21),Z7121,(R Z2741 u21 21),(R Z2741 u21 21)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4330 u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u85 Z1103 85),(R (R (R Z5353 u90 90) u100 100) u106 106),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u71 Z2023 71),(R Z6543 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3029 57),(R Z7448 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4944 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1372,(R Z5468 u106 106),Z1372,Z1372⟩,⟨(R Z2345 u125 125),Z6792,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3355,Z7705,Z3355,Z3355⟩⟩,⟨⟨Z632,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z632,Z632⟩,⟨(R u1 Z1672 1),(R Z5709 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u52 52),Z6939,(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3615⟩,⟨⟨(R u65 Z847 65),Z5218,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1903,(R (R Z5836 u56 56) u120 120),Z1903,Z1903⟩,⟨(R u126 Z2803 126),Z7166,(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3823⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4578 u56 56) u106 106) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5376 u90 90) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2091 57),(R Z6703 u52 52),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 Z3181 62),Z7482,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4995 u100 100) u112 112),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u93 (R u85 Z1490 85) 93),(R (R Z5496 u56 56) u120 120),(R u93 (R u85 Z1490 85) 93),(R u93 (R u85 Z1490 85) 93)⟩,⟨(R u126 Z2394 126),(R Z6837 u52 52),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3422,(R Z7748 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z680,(R (R Z5138 u84 84) u106 106),Z680,Z680⟩,⟨Z1717,(R Z5737 u112 112),Z1717,Z1717⟩,⟨(R Z2634 u52 52),(R (R Z6999 u28 28) u52 52),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3661⟩,⟨⟨Z909,(R Z5266 u124 124),Z909,Z909⟩,⟨Z1933,Z5859,Z1933,Z1933⟩,⟨(R Z2849 u56 56),(R Z7249 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4111 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),Z5299,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1968,Z6074,Z1968,Z1968⟩,⟨(R u57 Z2941 57),Z7296,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,(R (R Z4699 u56 56) u120 120),Z287,Z287⟩,⟨Z1222,(R Z5407 u90 90),Z1222,Z1222⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6742,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨Z3254,(R Z7559 u52 52),Z3254,Z3254⟩⟩,⟨⟨(R Z514 u12 12),(R Z5036 u112 112),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u93 Z1594 93),(R (R Z5629 u56 56) u120 120),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R Z2451 u112 112),(R Z6876 u52 52),(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3489,(R Z7810 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z740 71),(R (R (R (R Z5175 u56 56) u84 84) u112 112) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1765,(R (R (R (R Z5771 u56 56) u106 106) u112 112) u120 120),Z1765,Z1765⟩,⟨Z2663,Z7075,Z2663,Z2663⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4239,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u93 (R u85 Z1064 85) 93),(R Z5321 u90 90),(R u93 (R u85 Z1064 85) 93),(R u93 (R u85 Z1064 85) 93)⟩,⟨(R u7 Z1995 7),(R Z6395 u52 52),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z7404,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),(R (R (R Z4918 u56 56) u84 84) u120 120),(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5453 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2316,(R Z6777 u52 52),Z2316,Z2316⟩,⟨Z3323,Z7607,Z3323,Z3323⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5067 u84 84),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨Z1650,(R Z5683 u100 100),Z1650,Z1650⟩,⟨(R u121 Z2538 121),Z6898,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3568⟩,⟨⟨Z787,(R Z5200 u90 90),Z787,Z787⟩,⟨Z1871,(R Z5819 u112 112),Z1871,Z1871⟩,⟨Z2757,(R Z7132 u28 28),Z2757,Z2757⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4459 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u85 Z1112 85),(R (R (R (R Z5360 u56 56) u90 90) u100 100) u120 120),(R u85 Z1112 85),(R u85 Z1112 85)⟩,⟨(R Z2052 u8 8),(R (R Z6563 u28 28) u52 52),(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨(R u121 (R u107 Z3056 107) 121),Z7456,(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4951 u90 90),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1384,(R Z5472 u106 106),Z1384,Z1384⟩,⟨(R u62 Z2351 62),Z6807,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3373,(R Z7716 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R Z647 u69 69),(R Z5097 u84 84),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u65 Z1692 65),(R (R (R Z5714 u56 56) u106 106) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2590,Z6954,Z2590,Z2590⟩,Z3620⟩,⟨⟨(R u85 (R u65 Z854 65) 85),(R Z5237 u106 106),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1914,(R (R Z5841 u112 112) u124 124),Z1914,Z1914⟩,⟨(R u126 Z2816 126),Z7195,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3833⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),(R (R Z4639 u56 56) u120 120),(R (R Z163 u8 8) u12 12),(R (R Z163 u8 8) u12 12)⟩,⟨(R u71 Z1165 71),(R (R (R Z5380 u90 90) u106 106) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6716,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3200 126),(R Z7499 u52 52),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5002 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1559,(R Z5504 u124 124),Z1559,Z1559⟩,⟨Z2404,(R Z6842 u28 28),Z2404,Z2404⟩,⟨Z3428,(R Z7753 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z703 u94 94),(R Z5144 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1726,Z5742,Z1726,Z1726⟩,⟨Z2643,Z7017,Z2643,Z2643⟩,Z3671⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5271 u106 106),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1942,(R (R Z5863 u56 56) u120 120),Z1942,Z1942⟩,⟨Z2864,(R (R Z7255 u28 28) u52 52),Z2864,Z2864⟩,Z3876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4146 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R Z5305 u124 124),Z971,Z971⟩,⟨Z1973,(R Z6162 u52 52),Z1973,Z1973⟩,⟨(R u57 Z2945 57),(R Z7322 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z291,(R (R (R Z4723 u56 56) u120 120) u124 124),Z291,Z291⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5413 u90 90) u124 124),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6751,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R Z3258 u125 125),Z7583,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R (R Z5048 u56 56) u120 120),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨Z1606,(R (R Z5640 u56 56) u120 120),Z1606,Z1606⟩,⟨(R (R Z2477 u44 44) u64 64),Z6884,(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,⟨Z3505,Z7834,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5181 u84 84) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1788,(R (R (R Z5776 u56 56) u106 106) u120 120),Z1788,Z1788⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),Z7090,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4282 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1088,(R (R Z5325 u90 90) u124 124),Z1088,Z1088⟩,⟨(R u71 Z2010 71),Z6422,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7416,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z322 71),Z4929,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1355,Z5458,Z1355,Z1355⟩,⟨Z2325,(R Z6783 u28 28),Z2325,Z2325⟩,⟨Z3331,(R Z7625 u52 52),Z3331,Z3331⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5072 u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R Z1655 u94 94),(R (R (R Z5691 u100 100) u112 112) u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u121 Z2547 121),Z6912,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3574⟩,⟨⟨Z798,(R (R (R Z5205 u56 56) u90 90) u120 120),Z798,Z798⟩,⟨Z1879,Z5824,Z1879,Z1879⟩,⟨(R Z2766 u125 125),Z7147,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3783⟩⟩,⟨⟨⟨Z87,(R (R Z4505 u100 100) u124 124),Z87,Z87⟩,⟨Z1121,(R (R Z5366 u90 90) u112 112),Z1121,Z1121⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6622 u52 52),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7467,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4959 u112 112),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1391,(R (R Z5485 u56 56) u120 120),Z1391,Z1391⟩,⟨(R u62 Z2360 62),Z6811,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3382,(R Z7734 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z657,(R (R Z5117 u84 84) u106 106),Z657,Z657⟩,⟨(R u65 Z1700 65),Z5726,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2605,Z6966,Z2605,Z2605⟩,Z3641⟩,⟨⟨Z873,(R Z5245 u124 124),Z873,Z873⟩,⟨(R Z1922 u69 69),(R (R Z5848 u112 112) u124 124),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2836,Z7210,Z2836,Z2836⟩,Z3858⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z4654 u112 112),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1172 71),(R Z5392 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z6723,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3205 126),(R Z7520 u52 52),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z436,Z5008,Z436,Z436⟩,⟨(R Z1574 u29 29),(R Z5508 u124 124),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2415,(R Z6847 u28 28),Z2415,Z2415⟩,⟨Z3445,(R (R Z7761 u28 28) u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5151 u84 84) u106 106),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1732,Z5749,Z1732,Z1732⟩,⟨Z2647,Z7030,Z2647,Z2647⟩,Z3689⟩,⟨⟨Z922,(R Z5276 u106 106),Z922,Z922⟩,⟨Z1950,(R (R Z5870 u56 56) u120 120),Z1950,Z1950⟩,⟨Z2869,Z7265,Z2869,Z2869⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4182 u84 84) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z5310 u56 56) u120 120) u124 124),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨(R u121 Z2949 121),(R Z7355 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4905 u84 84) u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u57 Z1244 57),(R (R Z5417 u90 90) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2233 107),Z6759,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3263 u125 125),(R Z7590 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5055 u56 56) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5651 u56 56) u120 120),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u57 Z2509 57),Z6888,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3531⟩,⟨⟨Z758,(R (R (R Z5187 u56 56) u84 84) u120 120),Z758,Z758⟩,⟨(R u107 Z1805 107),(R (R (R Z5780 u56 56) u106 106) u120 120),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2722,Z7102,Z2722,Z2722⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4301 u56 56) u90 90) u120 120),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1097 u21 21) u30 30),(R Z5346 u90 90),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨(R u71 Z2018 71),(R Z6526 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3018,Z7437,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),Z4936,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1364 u28 28),Z5463,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2336,Z6787,Z2336,Z2336⟩,⟨Z3341,(R Z7692 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z621,(R (R (R Z5078 u84 84) u90 90) u106 106),Z621,Z621⟩,⟨(R u1 Z1663 1),(R (R Z5703 u100 100) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,Z3610⟩,⟨⟨(R u1 Z821 1),Z5211,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1898,(R (R Z5832 u56 56) u120 120),Z1898,Z1898⟩,⟨(R u62 Z2781 62),(R Z7156 u52 52),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4537,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R (R Z5371 u90 90) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R Z6666 u52 52),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z7472 u52 52),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4984 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z5491 u56 56) u112 112) u120 120),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u62 Z2367 62),(R Z6829 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3388,(R Z7742 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5127 u84 84) u100 100),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1706,(R Z5732 u112 112),Z1706,Z1706⟩,⟨Z2611,(R Z6993 u28 28),Z2611,Z2611⟩,Z3647⟩,⟨⟨Z882,(R Z5261 u112 112),Z882,Z882⟩,⟨Z1927,(R (R Z5852 u112 112) u124 124),Z1927,Z1927⟩,⟨Z2842,Z7222,Z2842,Z2842⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4665 u112 112) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1183,(R Z5396 u90 90),Z1183,Z1183⟩,⟨(R Z2157 u44 44),Z6732,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨Z3231,Z7532,Z3231,Z3231⟩⟩,⟨⟨Z458,(R Z5013 u106 106),Z458,Z458⟩,⟨(R u93 Z1581 93),(R (R Z5605 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2427 u43 43),(R Z6861 u52 52),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3454,Z7771,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5761 u106 106) u112 112),Z1744,Z1744⟩,⟨Z2652,Z7055,Z2652,Z2652⟩,Z3694⟩,⟨⟨Z935,(R (R Z5289 u56 56) u120 120),Z935,Z935⟩,⟨Z1955,Z5986,Z1955,Z1955⟩,⟨(R Z2875 u120 120),Z7275,(R Z2875 u120 120),(R Z2875 u120 120)⟩,Z3915⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31650 ok31650)
