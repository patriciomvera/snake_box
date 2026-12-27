import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1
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
private def s37630 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309887) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 1144040758518464614) (lf 11208532131) (lf 11208532131)) (node (lf 112713432342723) (lf 1117004865827602484) (lf 112713432342723) (lf 112713432342723)) (node (lf 125909316706469) (lf 1103500667773452336) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1188963496839159814) (lf 3260783) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 846773498580123812) (lf 1144030862041055256) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 44535388872717) (lf 8486367067296275890234) (lf 44535388872717) (lf 44535388872717)) (node (lf 2097390) (lf 7969732107153134878732) (lf 2097390) (lf 2097390))) (node (node (lf 5436088337) (lf 12885426187) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091763) (lf 13691846732) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070629994644) (lf 1144026468960944204) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 1007725) (lf 828753601639006240) (lf 1007725) (lf 1007725))) (node (node (lf 14698373275) (lf 954863185621057590) (lf 14698373275) (lf 14698373275)) (node (lf 96114251522628260181950494) (lf 8486367059599694495788) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 69825498701915) (lf 9371981942711529554020) (lf 69825498701915) (lf 69825498701915)) (lf 3326223))) (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 94569074278532) (lf 17046683672) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412670172896167502018) (lf 1117018059967332404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 828743704423596040) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1155085) (lf 3187075) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 119858310889516) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 8412670162993851039802) (lf 5302214727) (lf 5302214727)) (node (lf 2023669) (lf 1071957875780075532) (lf 2023669) (lf 2023669))) (node (node (lf 12013707411) (lf 15436144742) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 123159530176596) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16577519767) (lf 1144039663100477540) (lf 16577519767) (lf 16577519767)) (node (lf 141304358953151) (lf 828755801064947750) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 103364831690900) (lf 1144016568994218042) (lf 103364831690900) (lf 103364831690900)) (node (lf 9371810785588751548590) (lf 8265123224305089069100) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14967070879) (lf 134702523580428) (lf 14967070879) (lf 14967070879)) (lf 3277083))) (node (node (node (lf 1409359877) (lf 3375445) (lf 1409359877) (lf 1409359877)) (node (lf 1035923583015338118) (lf 125351036878872) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503843527) (lf 9150449851752004452406) (lf 15503843527) (lf 15503843527)) (node (lf 15235375275) (lf 972878683709308936) (lf 15235375275) (lf 15235375275))) (node (node (lf 647185) (lf 1105944) (lf 647185) (lf 647185)) (node (lf 1369129474381430800) (lf 16643981364) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 12396644407632502292496) (lf 1117002671636545600) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007269) (lf 7453250299084138692628) (lf 2007269) (lf 2007269))) (node (node (lf 30238650343447) (lf 981879282806915079) (lf 30238650343447) (lf 30238650343447)) (node (lf 11585104751532957909018) (lf 139653278580836) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272265) (lf 9150593979034708475980) (lf 15101272265) (lf 15101272265)) (node (lf 2105593) (lf 972870984980430890) (lf 2105593) (lf 2105593))) (node (node (lf 10805829783) (lf 981896874993221643) (lf 10805829783) (lf 10805829783)) (node (lf 141300197744801) (lf 1008906378532012084) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944727638820388896) (lf 1103489670912180246) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3195179))) (node (node (node (lf 11074183301) (lf 3318163) (lf 11074183301) (lf 11074183301)) (node (lf 6862972516324592599178) (lf 109964048203800) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12175256455500754599946) (lf 8486457137089800208438) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 1958119) (lf 7969660049559096819724) (lf 1958119) (lf 1958119))) (node (node (lf 1302663) (lf 123151744958475) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 116560715481146) (lf 12282388643) (lf 12282388643)) (node (lf 1744981) (lf 8486484164185122619456) (lf 1744981) (lf 1744981)) (node (lf 2023655) (lf 882806692101259286) (lf 2023655) (lf 2023655))) (node (node (lf 48929945346057) (lf 112155286732811) (lf 48929945346057) (lf 48929945346057)) (node (lf 1548475) (lf 7822239236948668891180) (lf 1548475) (lf 1548475)) (node (lf 122610245066955) (lf 9371981933915436531796) (lf 122610245066955) (lf 122610245066955)) (node (lf 3178761) (lf 12348883024) (lf 3178761) (lf 3178761))) (node (node (lf 10625756967207516225552) (lf 1008926169741606923) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5033730115) (lf 981890277923356724) (lf 5033730115) (lf 5033730115)) (node (lf 1892579) (lf 101166076616740) (lf 1892579) (lf 1892579)) (lf 3424565)))) (node (node (node (node (lf 548869) (lf 3408193) (lf 548869) (lf 548869)) (node (lf 11476983971) (lf 426008) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311491) (lf 1026937269984591924) (lf 125907840311491) (lf 125907840311491)) (node (lf 134155788124324) (lf 134703731900490) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 900799099506311300) (lf 3482023) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846773498580074636) (lf 1117015860944044056) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114897932) (lf 1008916280176803898) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 2097328) (lf 7453250294686092181516) (lf 2097328) (lf 2097328))) (node (node (lf 11879456909) (lf 14228185172) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091735) (lf 15302459492) (lf 105015777091735) (lf 105015777091735)) (node (lf 14967054535) (lf 1035944475950366804) (lf 14967054535) (lf 14967054535)) (node (lf 2105589) (lf 891813892027105312) (lf 2105589) (lf 2105589))) (node (node (lf 8043618172539877081226) (lf 1026920777309929483) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117051) (lf 1144024268058640428) (lf 140200686117051) (lf 140200686117051)) (node (lf 12913288357932668928030) (lf 1103469878763061256) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3277077))) (node (node (node (lf 1204359) (lf 3162443) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 954857684640038936) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 900822192269770806) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805189808295) (lf 7010438362724686807048) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 9887797121270329483274) (lf 3416479) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 11745452199) (lf 136350985551916) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 9150566947541339553850) (lf 7449731143) (lf 7449731143)) (node (lf 2023651) (lf 7010438369321756573716) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 16643981323) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 139652204838996) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1108004269683425430) (lf 8265096220299510841420) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 140204310388959) (lf 891813892429758502) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1302559) (lf 1035933476472012864) (lf 1302559) (lf 1302559)) (node (lf 9371806279240076607646) (lf 8486511174787770613804) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1843297) (lf 1103503963892465676) (lf 1843297) (lf 1843297)) (lf 3211553))) (node (node (node (lf 2483134469) (lf 3539285) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 837769590141796376) (lf 1400875) (lf 1400875)) (node (lf 119310502125705) (lf 1026930678417883190) (lf 119310502125705) (lf 119310502125705)) (node (lf 15168258218) (lf 5682263784414951669772) (lf 15168258218) (lf 15168258218))) (node (node (lf 385055) (lf 9060122648) (lf 385055) (lf 385055)) (node (lf 106114751766673) (lf 13423263798) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107603027) (lf 8265060184905422045248) (lf 6107603027) (lf 6107603027)) (node (lf 8121147495) (lf 999900282278887444) (lf 8121147495) (lf 8121147495))) (node (node (lf 10256632915856673923078) (lf 1116987274648551468) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 103916399648923) (lf 837764092583641132) (lf 103916399648923) (lf 103916399648923)) (node (lf 136904298930389) (lf 9371981929517390020684) (lf 136904298930389) (lf 136904298930389)) (node (lf 2105537) (lf 891817192172601406) (lf 2105537) (lf 2105537))) (node (node (lf 12819095707) (lf 1008918476045942860) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 864793387331960884) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345441441) (lf 1103475377529241626) (lf 141302345441441) (lf 141302345441441)) (lf 3326251))) (node (node (node (lf 188423) (lf 3490145) (lf 188423) (lf 188423)) (node (lf 59926672416811) (lf 116561655005208) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980291) (lf 8412724203990356328502) (lf 13758980291) (lf 13758980291)) (node (lf 17114718439) (lf 6272568601973985820684) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695903) (lf 126453166161944) (lf 1695903) (lf 1695903)) (node (lf 29140480991253) (lf 126456320278586) (lf 29140480991253) (lf 29140480991253)) (node (lf 48933972254741) (lf 9150593972437638709312) (lf 48933972254741) (lf 48933972254741)) (node (lf 13872496543863466164312) (lf 7969849206241004863510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 48930482233353) (lf 125351036878859) (lf 48930482233353) (lf 48930482233353)) (node (lf 1564735) (lf 7084387488397454164012) (lf 1564735) (lf 1564735)) (node (lf 122060489244874) (lf 9150593986731289870426) (lf 122060489244874) (lf 122060489244874)) (node (lf 3293449) (lf 122058139566174) (lf 3293449) (lf 3293449))) (node (node (lf 123708011454623) (lf 1026940571136852058) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 112163608428596) (lf 14161584323) (lf 14161584323)) (node (lf 1859747) (lf 1103492970386636836) (lf 1859747) (lf 1859747)) (lf 3359031)))) (node (node (node (node (lf 286731) (lf 3547567) (lf 286731) (lf 286731)) (node (lf 15235113123) (lf 1638424) (lf 15235113123) (lf 15235113123)) (node (lf 112713432342661) (lf 1008926169741606964) (lf 112713432342661) (lf 112713432342661)) (node (lf 61029942616103) (lf 16443179112) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 106507) (lf 3252619) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 1144050653250650136) (lf 4228259887) (lf 4228259887)) (node (lf 13758972044) (lf 1144024268998164538) (lf 13758972044) (lf 13758972044)) (node (lf 974899) (lf 7969786150348663422988) (lf 974899) (lf 974899))) (node (node (lf 792721505079361672) (lf 15033171975) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 135802102669463) (lf 116561923440716) (lf 135802102669463) (lf 135802102669463)) (node (lf 14564253847) (lf 1026940575230492762) (lf 14564253847) (lf 14564253847)) (node (lf 2089087) (lf 7969849211738563002400) (lf 2089087) (lf 2089087))) (node (node (lf 10403094669) (lf 918836583665713163) (lf 10403094669) (lf 10403094669)) (node (lf 140200686117023) (lf 9150503889449974857772) (lf 140200686117023) (lf 140200686117023)) (node (lf 140202833862875) (lf 1103503963624030216) (lf 140202833862875) (lf 140202833862875)) (lf 3227927))) (node (node (node (lf 1335435) (lf 3391821) (lf 1335435) (lf 1335435)) (node (lf 10846928735012479320070) (lf 1035922479140667416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 12027736546106338197510) (lf 8412553067204515938358) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870067985174806694) (lf 7010483398720960593928) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552868493) (lf 3539325) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040452263) (lf 12885426228) (lf 16040452263) (lf 16040452263)) (node (lf 16040714443) (lf 9371972912422530613306) (lf 16040714443) (lf 16040714443)) (node (lf 1859763) (lf 7453178241490100633620) (lf 1859763) (lf 1859763))) (node (node (lf 1220629) (lf 94561490010123) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 136354072559706) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526963769429) (lf 9371900864724097204300) (lf 66526963769429) (lf 66526963769429)) (node (lf 1153061708850118878) (lf 999900283486847014) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 6375612447) (lf 119860190306394) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028256) (lf 9371972904725949218860) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018337) (lf 134702523645972) (lf 53332690018337) (lf 53332690018337)) (lf 3178789))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 10994520702000933650442) (lf 1144014369366392856) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 110514207752328) (lf 7822338321638029361206) (lf 110514207752328) (lf 110514207752328)) (node (lf 7315497005) (lf 6272559594774731063308) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187979) (lf 105557411430407) (lf 1187979) (lf 1187979)) (node (lf 864788446912544912) (lf 123157516910646) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14698586323) (lf 8043735284817523802176) (lf 14698586323) (lf 14698586323)) (node (lf 7986798647) (lf 909808493958610964) (lf 7986798647) (lf 7986798647))) (node (node (lf 12282159251) (lf 100064618266676) (lf 12282159251) (lf 12282159251)) (node (lf 102816351084699) (lf 981879282806980652) (lf 102816351084699) (lf 102816351084699)) (node (lf 52233044189211) (lf 9150566961834990714964) (lf 52233044189211) (lf 52233044189211)) (node (lf 3252619) (lf 104465953521726) (lf 3252619) (lf 3252619))) (node (node (lf 14966841503) (lf 981901273039798283) (lf 14966841503) (lf 14966841503)) (node (lf 7121298999747529801888) (lf 981886979388424244) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 140752589668512) (lf 1103472079396962336) (lf 140752589668512) (lf 140752589668512)) (lf 3178801))) (node (node (node (lf 1237127) (lf 3457381) (lf 1237127) (lf 1237127)) (node (lf 11068532857727317475340) (lf 126457259802648) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14698504387) (lf 9371972910223507357750) (lf 14698504387) (lf 14698504387)) (node (lf 17114718383) (lf 828747003226963980) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 1105972) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461588500) (lf 112163071557696) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 102762974726246480931749908) (lf 9371981922920320254016) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956054201) (lf 828753601236353050) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10404368998033136959498) (lf 136348770959412) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 69823350956087) (lf 8043618180232095678508) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510321755) (lf 9150621008329054142554) (lf 6510321755) (lf 6510321755)) (lf 3244301)) (node (node (lf 123708011454609) (lf 1144034160575987723) (lf 123708011454609) (lf 123708011454609)) (node (lf 14161633475) (lf 125357748158516) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 134701181108260) (lf 59930430971941) (lf 59930430971941)) (lf 3359035)))) (node (node (node (node (lf 548899) (lf 3260741) (lf 548899) (lf 548899)) (node (lf 55528894341157) (lf 15033171992) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 1026943867054456884) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798886) (lf 134703328395332) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1155211) (lf 3449251) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 105564659515436) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 9150503897146556252218) (lf 5436465227) (lf 5436465227)) (node (lf 811091) (lf 101164465651724) (lf 811091) (lf 811091))) (node (node (lf 5570207763) (lf 15301640199) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 126457528238156) (lf 105015642742935) (lf 105015642742935)) (node (lf 14161600663) (lf 1035951073020133472) (lf 14161600663) (lf 14161600663)) (node (lf 14093884496544902398014) (lf 7969786163542802956324) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684894357) (lf 1026922976333217803) (lf 12684894357) (lf 12684894357)) (node (lf 140200551866543) (lf 8412670155297269645356) (lf 140200551866543) (lf 140200551866543)) (node (lf 140202833862863) (lf 666609718919331852) (lf 140202833862863) (lf 140202833862863)) (lf 3490073))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 88859811120685952352403462) (lf 13422198808) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13490512067) (lf 7527136373262611120182) (lf 13490512067) (lf 13490512067)) (node (lf 197920146923620) (lf 828755799051681800) (lf 197920146923620) (lf 197920146923620))) (node (node (lf 13758734477) (lf 3441023) (lf 13758734477) (lf 13758734477)) (node (lf 35737416622125) (lf 14630469684) (lf 35737416622125) (lf 35737416622125)) (node (lf 53331750412365) (lf 954873085050912832) (lf 53331750412365) (lf 53331750412365)) (node (lf 958565) (lf 828752501322055700) (lf 958565) (lf 958565))) (node (node (lf 14295408773) (lf 864785695783780396) (lf 14295408773) (lf 14295408773)) (node (lf 1531963) (lf 136354475212896) (lf 1531963) (lf 1531963)) (node (lf 1549304248956297240) (lf 9150566957436944203852) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 17249067257) (lf 972868785957175334) (lf 17249067257) (lf 17249067257))) (node (node (lf 4228112407) (lf 136352864723064) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389105) (lf 864791188308672564) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 1103469879702585366) (lf 53332287299617) (lf 53332287299617)) (lf 3260711))) (node (node (node (lf 13221568645) (lf 3211615) (lf 13221568645) (lf 13221568645)) (node (lf 12550774955) (lf 1008908577555300376) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 9150503894947532996662) (lf 1663051) (lf 1663051)) (node (lf 1648378493358686254) (lf 7231790286609372577804) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1695889) (lf 112159246352408) (lf 1695889) (lf 1695889)) (node (lf 3959873587) (lf 139650191573046) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 9150539929242110165056) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 7969714098252183502870) (lf 16712130743) (lf 16712130743))) (node (node (lf 13745439023113) (lf 102263909990452) (lf 13745439023113) (lf 13745439023113)) (node (lf 846779546229620890) (lf 6863008545114027376684) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 104576584825608357357961242) (lf 9150593983432754987092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3449251) (lf 1071965575314260038) (lf 3449251) (lf 3449251))) (node (node (lf 53330676293657) (lf 1117009263874179083) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933327044768) (lf 1144016568389681204) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15504023779) (lf 134700912672800) (lf 15504023779) (lf 15504023779)) (lf 3309873))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 103915460059301) (lf 1035940071326973976) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388921869) (lf 7527136375461634375738) (lf 44535388921869) (lf 44535388921869)) (node (lf 17114718415) (lf 6272613637970259607564) (lf 17114718415) (lf 17114718415))) (node (node (lf 2214731785) (lf 12214255627) (lf 2214731785) (lf 2214731785)) (node (lf 11437512784544503578662) (lf 125357211287616) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1098997070630109380) (lf 1008918480139583564) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 1121531563521802424) (lf 7969759136447480545306) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12550660251) (lf 837769590141796363) (lf 12550660251) (lf 12550660251)) (node (lf 69823216705591) (lf 7527136367765052981292) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321741) (lf 9371972933313251541088) (lf 6510321741) (lf 6510321741)) (lf 3211535)) (node (node (lf 2885984291) (lf 1117018059967332363) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 981896874993221684) (lf 55531042086981) (lf 55531042086981)) (node (lf 107598678076773038304280612) (lf 134701315325990) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875))))) (node (node (node (node (node (lf 90117) (lf 3326271) (lf 90117) (lf 90117)) (node (lf 11476967587) (lf 1144050653854679160) (lf 11476967587) (lf 11476967587)) (node (lf 117111478853827) (lf 1144026463994478644) (lf 117111478853827) (lf 117111478853827)) (node (lf 134155788370116) (lf 134702926594110) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 110510650499205) (lf 3285391) (lf 110510650499205) (lf 110510650499205)) (node (lf 792728653582860428) (lf 1026940568519524376) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132727140365) (lf 9150449853951027707962) (lf 51132727140365) (lf 51132727140365)) (node (lf 17181819056) (lf 8781388846397831544844) (lf 17181819056) (lf 17181819056))) (node (node (lf 5436219409) (lf 1638535) (lf 5436219409) (lf 5436219409)) (node (lf 101717107957927) (lf 14228717652) (lf 101717107957927) (lf 101717107957927)) (node (lf 14967054547) (lf 981901280421822548) (lf 14967054547) (lf 14967054547)) (node (lf 1007709) (lf 747685504442744864) (lf 1007709) (lf 1007709))) (node (node (lf 120407194820755) (lf 954863182198259723) (lf 120407194820755) (lf 120407194820755)) (node (lf 106115691405495) (lf 9150449846254446313516) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701903) (lf 134700510175258) (lf 69825498701903) (lf 69825498701903)) (lf 3178773))) (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 125355869642914) (lf 94561490010136) (lf 125355869642914) (lf 125355869642914)) (node (lf 7822338331541218279556) (lf 1144040757645852724) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 135805726941383) (lf 7969660047360073564168) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 9887652990688889487364) (lf 3219847) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 9150539925943575281722) (lf 6375989323) (lf 6375989323)) (node (lf 2007267) (lf 909804097522712588) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 15435874315) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 125358553464916) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1108007568621060294) (lf 1144040762612105318) (lf 1108007568621060294) (lf 1108007568621060294)) (node (lf 141304358887647) (lf 828759099599880230) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 103364831690892) (lf 1144016568389681163) (lf 103364831690892) (lf 103364831690892)) (node (lf 9371810785588751548574) (lf 8412697176895033917484) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 17114587343) (lf 1103489670241091596) (lf 17114587343) (lf 17114587343)) (lf 3293467))) (node (node (node (lf 2483101701) (lf 3391829) (lf 2483101701) (lf 2483101701)) (node (lf 1035927981061849222) (lf 126450682724376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8486430125394151096454) (lf 954873084379824182) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15973761226) (lf 101164197412872) (lf 15973761226) (lf 15973761226))) (node (node (lf 253963) (lf 196619) (lf 253963) (lf 253963)) (node (lf 106114751783085) (lf 17046683700) (lf 106114751783085) (lf 106114751783085)) (node (lf 1513262256791076880) (lf 1144024269400817728) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 2007253) (lf 855785094202769428) (lf 2007253) (lf 2007253))) (node (node (lf 84022336846697872777953286) (lf 981879282806915083) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957843482) (lf 136354877866086) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 16711950553) (lf 9371954907919625748556) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 855785096081817648) (lf 17249018081) (lf 17249018081))) (node (node (lf 12819112095) (lf 981896878281670732) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 1035927976698888244) (lf 106115557171377) (lf 106115557171377)) (node (lf 141302345490649) (lf 1103500666028621846) (lf 141302345490649) (lf 141302345490649)) (lf 3244331))) (node (node (node (lf 13221666949) (lf 3342687) (lf 13221666949) (lf 13221666949)) (node (lf 1417261) (lf 1026926274868150296) (lf 1417261) (lf 1417261)) (node (lf 120410416455883) (lf 9150539923744552026166) (lf 120410416455883) (lf 120410416455883)) (node (lf 2089199) (lf 8191020978444014092300) (lf 2089199) (lf 2089199))) (node (node (lf 1433735) (lf 125353386082328) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 119859250413626) (lf 12282388627) (lf 12282388627)) (node (lf 48933972369429) (lf 9150566950839874437184) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577781943) (lf 891813891356016662) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143619751945) (lf 116553870114827) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953559213) (lf 8264961094718503436332) (lf 12953559213) (lf 12953559213)) (node (lf 122610245066907) (lf 9372062998708729348180) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211529) (lf 999917876880851032) (lf 3211529) (lf 3211529))) (node (node (lf 87046201075363972919787536) (lf 1008926172627337306) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 5033746499) (lf 1008911876090232884) (lf 5033746499) (lf 5033746499)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (lf 3473717)))) (node (node (node (node (lf 155655) (lf 3440961) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 12214255640) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182403) (lf 1035944469373550644) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 16443179088) (lf 1892455) (lf 1892455))) (node (node (lf 109960357789828) (lf 3359091) (lf 109960357789828) (lf 109960357789828)) (node (lf 1433647) (lf 1144037459110920216) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 1026930678686318650) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007735) (lf 7969759128750899150860) (lf 1007735) (lf 1007735))) (node (node (lf 10805715081) (lf 14227767307) (lf 10805715081) (lf 10805715081)) (node (lf 135802505339063) (lf 15436677222) (lf 135802505339063) (lf 135802505339063)) (node (lf 16577716441) (lf 1117009269243183188) (lf 16577716441) (lf 16577716441)) (node (lf 2105533) (lf 972878685319921696) (lf 2105533) (lf 2105533))) (node (node (lf 10805797013) (lf 1116992772206690358) (lf 10805797013) (lf 10805797013)) (node (lf 106115691372703) (lf 7822338316140471222316) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913288357382577569822) (lf 1103472077786349576) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3326229))) (node (node (node (lf 1335431) (lf 3195211) (lf 1335431) (lf 1335431)) (node (lf 125355869642884) (lf 981879282806915096) (lf 125355869642884) (lf 125355869642884)) (node (lf 8412670172896167501956) (lf 7527109351664846848054) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108016365720846534) (lf 7969669054559328321544) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 112709673787525) (lf 3441021) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819226795) (lf 139649520484396) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 9371927876426256826426) (lf 7449862223) (lf 7449862223)) (node (lf 2023635) (lf 7969669061156398088212) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 16644137080) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 123159932829786) (lf 136902151184567) (lf 136902151184567)) (node (lf 1108007568620961942) (lf 8412670172889455689804) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 140204310388927) (lf 909828290939273254) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 2214846491) (lf 1116998269764829248) (lf 2214846491) (lf 2214846491)) (node (lf 1581121) (lf 9150593961442522431532) (lf 1581121) (lf 1581121)) (node (lf 53332690051161) (lf 1103464382010146836) (lf 53332690051161) (lf 53332690051161)) (lf 3244321))) (node (node (node (lf 4630618117) (lf 3342681) (lf 4630618117) (lf 4630618117)) (node (lf 90067113590792198824411146) (lf 864791188308672536) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119310502109321) (lf 1035937877672640566) (lf 119310502109321) (lf 119310502109321)) (node (lf 130857051963562) (lf 5903624713299868942348) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 647199) (lf 100064618266648) (lf 647199) (lf 647199)) (node (lf 12953460909) (lf 112162400469046) (lf 12953460909) (lf 12953460909)) (node (lf 5704933443) (lf 8486421113790339317824) (lf 5704933443) (lf 5704933443)) (node (lf 8121147447) (lf 7305766418486741418004) (lf 8121147447) (lf 8121147447))) (node (node (lf 10256632915856606773254) (lf 1116987273641295883) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911276715) (lf 864785690750517292) (lf 105015911276715) (lf 105015911276715)) (node (lf 136904298930377) (lf 9372062994310682837068) (lf 136904298930377) (lf 136904298930377)) (node (lf 17248821441) (lf 104465953325118) (lf 17248821441) (lf 17248821441))) (node (node (lf 14966579355) (lf 1026932871938015243) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695665) (lf 109963645501492) (lf 141300197695665) (lf 141300197695665)) (node (lf 140752589668568) (lf 134702523695130) (lf 140752589668568) (lf 140752589668568)) (lf 3391789))) (node (node (node (lf 319495) (lf 3514795) (lf 319495) (lf 319495)) (node (lf 24741897609229) (lf 119860189937688) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698520779) (lf 8486511180285328752694) (lf 14698520779) (lf 14698520779)) (node (lf 16040911055) (lf 6051225687487578062860) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695919) (lf 136348502523928) (lf 1695919) (lf 1695919)) (node (lf 1387172460461703204) (lf 136351925076026) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 102762974726248130400632900) (lf 9371954901322555981888) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693419988264583272) (lf 972859989864153110) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10330573015638421454856) (lf 126452897726516) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 35738356244535) (lf 900822191598682156) (lf 35738356244535) (lf 35738356244535)) (node (lf 122060489244826) (lf 9371954915616207143002) (lf 122060489244826) (lf 122060489244826)) (node (lf 3326217) (lf 972881980096708670) (lf 3326217) (lf 3326217))) (node (node (lf 12953329809) (lf 1117012563415990362) (lf 12953329809) (lf 12953329809)) (node (lf 15235326147) (lf 116561655005236) (lf 15235326147) (lf 15235326147)) (node (lf 1876069) (lf 134701180911652) (lf 1876069) (lf 1876069)) (lf 3408183)))) (node (node (node (node (lf 548875) (lf 3178821) (lf 548875) (lf 548875)) (node (lf 8338730055520019054755) (lf 13690830872) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 125908377215173) (lf 1026940568519524404) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 12349038696) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 221195) (lf 3375481) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 11543150636) (lf 7449485359) (lf 7449485359)) (node (lf 112713499443340) (lf 7822338323837052616762) (lf 112713499443340) (lf 112713499443340)) (node (lf 1007715) (lf 855785093665898508) (lf 1007715) (lf 1007715))) (node (node (lf 1204243) (lf 15033491552) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 119860458373196) (lf 105015642841255) (lf 105015642841255)) (node (lf 16577667223) (lf 1035947774485250138) (lf 16577667223) (lf 16577667223)) (node (lf 69826438225983) (lf 828753601907441700) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12684845205) (lf 918836587893719098) (lf 12684845205) (lf 12684845205)) (node (lf 105015911309487) (lf 9371864818334892130348) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025195679) (lf 134699302060040) (lf 123710025195679) (lf 123710025195679)) (lf 3277079))) (node (node (node (lf 1597579) (lf 3457357) (lf 1597579) (lf 1597579)) (node (lf 10847144907794593103878) (lf 1116987273641295896) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1468229558381068294) (lf 8486340043499488362550) (lf 1468229558381068294) (lf 1468229558381068294)) (node (lf 66527500755045) (lf 7969714090555602108424) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11610988677) (lf 3359103) (lf 11610988677) (lf 11610988677)) (node (lf 16040583343) (lf 1638452) (lf 16040583343) (lf 16040583343)) (node (lf 14966972615) (lf 9150620990736868098106) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 828750302298767380) (lf 1728691) (lf 1728691))) (node (node (lf 46732801155093) (lf 819749693805658123) (lf 46732801155093) (lf 46732801155093)) (node (lf 16644513974) (lf 139652607492186) (lf 16644513974) (lf 16644513974)) (node (lf 53332287332377) (lf 8265123241897275113548) (lf 53332287332377) (lf 53332287332377)) (node (lf 1153061708850118846) (lf 101166210678822) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 2080595991) (lf 123158724870151) (lf 2080595991) (lf 2080595991)) (node (lf 175926222913568) (lf 9371981911925203976236) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 134700107169812) (lf 53332689952801) (lf 53332689952801)) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3490139) (lf 9463472261) (lf 9463472261)) (node (lf 11745468587) (lf 864793387331960856) (lf 11745468587) (lf 11745468587)) (node (lf 972888033719779464) (lf 8043699250522946633782) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 105562176487448) (lf 1187975) (lf 1187975)) (node (lf 1466419) (lf 125356540198966) (lf 1466419) (lf 1466419)) (node (lf 14295916739) (lf 8265096213702441074752) (lf 14295916739) (lf 14295916739)) (node (lf 17114800375) (lf 972858890352525332) (lf 17114800375) (lf 17114800375))) (node (node (lf 12282224791) (lf 100059182432267) (lf 12282224791) (lf 12282224791)) (node (lf 855787295844221098) (lf 1035922479140732972) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 51133398278171) (lf 9371927890719907987540) (lf 51133398278171) (lf 51133398278171)) (node (lf 3260675) (lf 972885284000301124) (lf 3260675) (lf 3260675))) (node (node (lf 8191210140627843104918) (lf 1026937269984591883) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 9445602264933595545776) (lf 1008908577555300404) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589619360) (lf 134702523744288) (lf 140752589619360) (lf 140752589619360)) (lf 3211569))) (node (node (node (lf 1368199) (lf 3506533) (lf 1368199) (lf 1368199)) (node (lf 97318390292645) (lf 136352864600088) (lf 97318390292645) (lf 97318390292645)) (node (lf 8043708269824413548682) (lf 9371981917422762115126) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718439) (lf 7305604284502109274124) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214731789) (lf 425995) (lf 2214731789) (lf 2214731789)) (node (lf 1499191) (lf 116561118134336) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400518164) (lf 9372062987713613070400) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1153058410315284696) (lf 7231889373497756303386) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10404369013426299748362) (lf 139647037456436) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 69823350956079) (lf 8264979109117012951084) (lf 69823350956079) (lf 69823350956079)) (node (lf 6241869909) (lf 9371981937213971415130) (lf 6241869909) (lf 6241869909)) (lf 3260685)) (node (node (lf 1008911880453079184) (lf 1026943867054456843) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235375299) (lf 136352864600116) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 101166210785318) (lf 57731139018789) (lf 57731139018789)) (lf 3391803)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 15301640216) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 1035951066443415604) (lf 117111747289221) (lf 117111747289221)) (node (lf 108203214755541699262988326) (lf 16442523728) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1269899) (lf 3473785) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 13423181868) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 9371864826031473524794) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 972878683977744396) (lf 811059) (lf 811059))) (node (node (lf 1812127763) (lf 15301927012) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322663) (lf 136353133035596) (lf 135802505322663) (lf 135802505322663)) (node (lf 16577716423) (lf 1117015866312949856) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544365527102) (lf 855785095276511268) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12684894349) (lf 1116994971229945914) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866527) (lf 8486457131592242069548) (lf 140200551866527) (lf 140200551866527)) (node (lf 140202833862815) (lf 1103466580496564236) (lf 140202833862815) (lf 140202833862815)) (lf 3162395))) (node (node (node (lf 7158066364012550996100) (lf 3260753) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127005875298467) (lf 116553870114840) (lf 127005875298467) (lf 127005875298467)) (node (lf 127007486189767) (lf 7822284278442500816950) (lf 127007486189767) (lf 127007486189767)) (node (lf 16040878283) (lf 855785093397463048) (lf 16040878283) (lf 16040878283))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 15033172020) (lf 35737416605713) (lf 35737416605713)) (node (lf 53331750395921) (lf 981894682815184960) (lf 53331750395921) (lf 53331750395921)) (node (lf 958549) (lf 828753600833699860) (lf 958549) (lf 958549))) (node (node (lf 116558232961156) (lf 918828887084204043) (lf 116558232961156) (lf 116558232961156)) (node (lf 34638576115739) (lf 139653010145376) (lf 34638576115739) (lf 34638576115739)) (node (lf 15101272277) (lf 9371927886321861476428) (lf 15101272277) (lf 15101272277)) (node (lf 2105599) (lf 7969786166841337839658) (lf 2105599) (lf 2105599))) (node (node (lf 6375596055) (lf 139651399606398) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389089) (lf 109963377033268) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 1103472078725873686) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3309863))) (node (node (node (lf 10000375941) (lf 3244383) (lf 10000375941) (lf 10000375941)) (node (lf 11745452195) (lf 1026922976333217816) (lf 11745452195) (lf 11745452195)) (node (lf 99739700883462732043010058) (lf 8043735279319965663286) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1648386740299874350) (lf 7305577262904345001996) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 1302667) (lf 116557292929048) (lf 1302667) (lf 1302667)) (node (lf 3959840803) (lf 105565599039546) (lf 3959840803) (lf 3959840803)) (node (lf 1728659) (lf 9371900858127027437632) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 720658410730946582) (lf 17114783975) (lf 17114783975))) (node (node (lf 48929945346069) (lf 105562176487476) (lf 48929945346069) (lf 48929945346069)) (node (lf 855786745484361882) (lf 7084369473998944649260) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 104576584825608357357895706) (lf 9371954912317672259668) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3514795) (lf 972888582535184458) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293649) (lf 1117009265149542484) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602263833815416992) (lf 109964048203828) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1876195) (lf 1103473179177041956) (lf 1876195) (lf 1876195)) (lf 3326257))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 95119232770189) (lf 1117004865827602456) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 7822284280641524072506) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 6272631652368769122316) (lf 17114718383) (lf 17114718383))) (node (node (lf 3288473609) (lf 12483354682) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 126456722931776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1098997070630109332) (lf 1026932878649098316) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1040507) (lf 909828290133966874) (lf 1040507) (lf 1040507))) (node (node (lf 14698143899) (lf 109963377696822) (lf 14698143899) (lf 14698143899)) (node (lf 69823216672815) (lf 7822284272944942678060) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 9150621011627589025888) (lf 6241820749) (lf 6241820749)) (lf 3244303)) (node (node (lf 2886000675) (lf 1117018061242564708) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 1008918473160097844) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 107598678058756990325784612) (lf 134702523826218) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162431))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 1144050653250650123) (lf 12013838499) (lf 12013838499)) (node (lf 125907571876035) (lf 981901273039798324) (lf 125907571876035) (lf 125907571876035)) (node (lf 134155788370084) (lf 134703329247300) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 79174032212100) (lf 3309935) (lf 79174032212100) (lf 79174032212100)) (node (lf 846773498580123788) (lf 1026943867054456856) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 59928820162573) (lf 918844287629230138) (lf 59928820162573) (lf 59928820162573)) (node (lf 1949872) (lf 828753600296828940) (lf 1949872) (lf 1949872))) (node (node (lf 9731940489) (lf 1638539) (lf 9731940489) (lf 9731940489)) (node (lf 101717107957911) (lf 14631370842) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564352199) (lf 1008922878186094676) (lf 14564352199) (lf 14564352199)) (node (lf 893021) (lf 855785095008075808) (lf 893021) (lf 893021))) (node (node (lf 120409073901723) (lf 981884780365135883) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405487) (lf 9371810775139363586092) (lf 106115691405487) (lf 106115691405487)) (node (lf 69825498701855) (lf 1103463281693196296) (lf 69825498701855) (lf 69825498701855)) (lf 3195157))) (node (node (node (lf 1597573) (lf 3293511) (lf 1597573) (lf 1597573)) (node (lf 1026915284114751620) (lf 109962705862680) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412634141899923931268) (lf 1144050653250650164) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805726941351) (lf 666607518621007880) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 9887797105876965343236) (lf 3375485) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12819243183) (lf 125355869110316) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 9371900854828492554298) (lf 7449731147) (lf 7449731147)) (node (lf 2007251) (lf 972854492306014220) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 15436177510) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 126458065109076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 999917878626533526) (lf 1144050658216755320) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 141304358887615) (lf 855785095410728998) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 103364428988556) (lf 109964048785472) (lf 103364428988556) (lf 103364428988556)) (node (lf 9371810785588751483038) (lf 8486484153190006341676) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 17114587295) (lf 1103492968776024076) (lf 17114587295) (lf 17114587295)) (lf 3326235))) (node (node (node (lf 4630585349) (lf 3424597) (lf 4630585349) (lf 4630585349)) (node (lf 1035927981531652230) (lf 136347495333912) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 981894682144096310) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973761194) (lf 7969849198544423469064) (lf 15973761194) (lf 15973761194))) (node (node (lf 385035) (lf 1138712) (lf 385035) (lf 385035)) (node (lf 11879702701) (lf 102266795671606) (lf 11879702701) (lf 11879702701)) (node (lf 1513262256791060496) (lf 7822338327135587500096) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 2023543) (lf 101165002522644) (lf 2023543) (lf 2023543))) (node (node (lf 10256524826167014998022) (lf 1008900880973791243) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104749883086422042) (lf 139653412798566) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 16711885001) (lf 9150611993433217990732) (lf 16711885001) (lf 16711885001)) (node (lf 17249018049) (lf 972878686393663536) (lf 17249018049) (lf 17249018049))) (node (node (lf 14966595743) (lf 1008918473160097799) (lf 14966595743) (lf 14966595743)) (node (lf 106115557171361) (lf 1116992771199516724) (lf 106115557171361) (lf 106115557171361)) (node (lf 123710025179297) (lf 134700241584150) (lf 123710025179297) (lf 123710025179297)) (lf 3260715))) (node (node (node (lf 13221798021) (lf 3408225) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131685) (lf 1144019866924613656) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893214411) (lf 9371900852629469298742) (lf 13893214411) (lf 13893214411)) (node (lf 1958095) (lf 666609717644263436) (lf 1958095) (lf 1958095))) (node (node (lf 1695879) (lf 125351036649483) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 123157785346106) (lf 12550824099) (lf 12550824099)) (node (lf 46734814781461) (lf 8412724209487914467392) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023607) (lf 972878684648833046) (lf 2023607) (lf 2023607))) (node (node (lf 48930482233365) (lf 119852807651339) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581245) (lf 8486322023603420708908) (lf 1581245) (lf 1581245)) (node (lf 122610245001371) (lf 8412724223781565628506) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227913) (lf 118759604682840) (lf 3227913) (lf 3227913))) (node (node (lf 12953329823) (lf 1026940568519524359) (lf 12953329823) (lf 12953329823)) (node (lf 13356277955) (lf 1035933474257109044) (lf 13356277955) (lf 13356277955)) (node (lf 15504007331) (lf 1103489671851704356) (lf 15504007331) (lf 15504007331)) (lf 3506485)))) (node (node (node (node (lf 548871) (lf 3506497) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 12482723864) (lf 15235080355) (lf 15235080355)) (node (lf 117111747322053) (lf 1117009263874179124) (lf 117111747322053) (lf 117111747322053)) (node (lf 57731273482279) (lf 134704671424600) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 109960827576454) (lf 3391859) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719403) (lf 1144039658134208536) (lf 3288719403) (lf 3288719403)) (node (lf 13758972100) (lf 1035937877941076026) (lf 13758972100) (lf 13758972100)) (node (lf 974947) (lf 765688909446594572) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 14228217940) (lf 11879456905) (lf 11879456905)) (node (lf 101717107859607) (lf 16644636792) (lf 101717107859607) (lf 101717107859607)) (node (lf 14967054487) (lf 1144030867007455316) (lf 14967054487) (lf 14967054487)) (node (lf 2007229) (lf 999900283084193824) (lf 2007229) (lf 2007229))) (node (node (lf 10805797005) (lf 1144014369970962486) (lf 10805797005) (lf 10805797005)) (node (lf 140200686117047) (lf 8043699245025388494892) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101321435) (lf 134702523547656) (lf 15101321435) (lf 15101321435)) (lf 3162391))) (node (node (node (lf 1597575) (lf 3244363) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 1008900880973791256) (lf 1368103) (lf 1368103)) (node (lf 1630279) (lf 8043618185729653817398) (lf 1630279) (lf 1630279)) (node (lf 1108016365720846502) (lf 675614717875765256) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 11611021453) (lf 3473789) (lf 11611021453) (lf 11611021453)) (node (lf 16040452267) (lf 12214255668) (lf 16040452267) (lf 16040452267)) (node (lf 13893198023) (lf 8412724206189379584058) (lf 13893198023) (lf 13893198023)) (node (lf 2023603) (lf 675621314945531924) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 17046757502) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 125358956118106) (lf 12886417590) (lf 12886417590)) (node (lf 1108007568218308758) (lf 8486457149184428113996) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 140204310257855) (lf 101166210482214) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846487) (lf 1144019867529101376) (lf 2214846487) (lf 2214846487)) (node (lf 35738356162593) (lf 9371954890327439704108) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332690051105) (lf 1103469879568367636) (lf 53332690051105) (lf 53332690051105)) (lf 3277089))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 10994466657705893576714) (lf 109963377033240) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 118760746303684) (lf 1117002670965456950) (lf 118760746303684) (lf 118760746303684)) (node (lf 7315693645) (lf 6051198665889813790732) (lf 7315693645) (lf 7315693645))) (node (node (lf 647215) (lf 102263641554968) (lf 647215) (lf 647215)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 5704933395) (lf 9150503900445091135552) (lf 5704933395) (lf 5704933395)) (node (lf 8523800679) (lf 7969849205141493235732) (lf 8523800679) (lf 8523800679))) (node (node (lf 100615985488019) (lf 1116987274916986924) (lf 100615985488019) (lf 100615985488019)) (node (lf 105015911276699) (lf 918828887084269612) (lf 105015911276699) (lf 105015911276699)) (node (lf 1117015867454554312) (lf 8265123246295321624660) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3187075) (lf 972881985465417790) (lf 3187075) (lf 3187075))) (node (node (lf 12819095703) (lf 1117004866834595916) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695649) (lf 918836583665713204) (lf 141300197695649) (lf 141300197695649)) (node (lf 123709958062240) (lf 1103492969715548186) (lf 123709958062240) (lf 123709958062240)) (lf 3440941))) (node (node (node (lf 581639) (lf 3391845) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 123158724870168) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 9150593966940080570422) (lf 13893198019) (lf 13893198019)) (node (lf 16040911023) (lf 6125012663782550487052) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842271574581133446) (lf 136347495104523) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387172460461703188) (lf 139650460008506) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 102762974726248130400632852) (lf 9371972915721065496640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693419988264583256) (lf 6272613645666841002010) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1269787) (lf 136348502523956) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 7527109346167288709164) (lf 69823350956091) (lf 69823350956091)) (node (lf 122060489179290) (lf 8486529214475047567450) (lf 122060489179290) (lf 122060489179290)) (lf 3178765)) (node (node (lf 15100813457) (lf 1117012562409111563) (lf 15100813457) (lf 15100813457)) (node (lf 13624729795) (lf 119860189937716) (lf 13624729795) (lf 13624729795)) (node (lf 59930162520133) (lf 1103500666968145956) (lf 59930162520133) (lf 59930162520133)) (lf 3424567)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 14227767320) (lf 1351717) (lf 1351717)) (node (lf 117111478853765) (lf 1035947767908483124) (lf 117111478853765) (lf 117111478853765)) (node (lf 56631493189671) (lf 134706147819630) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 352267) (lf 3408249) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 100067101294636) (lf 3154468903) (lf 3154468903)) (node (lf 13758922892) (lf 8043699252721969889338) (lf 13758922892) (lf 13758922892)) (node (lf 1007699) (lf 891813890684928012) (lf 1007699) (lf 1007699))) (node (node (lf 1543675923) (lf 15033171979) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 123158993305676) (lf 105015642841239) (lf 105015642841239)) (node (lf 14967005383) (lf 1144034165542338650) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 7453250307880231714852) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684845197) (lf 954865381221548043) (lf 12684845197) (lf 12684845197)) (node (lf 105015911309471) (lf 8043735273822407524396) (lf 105015911309471) (lf 105015911309471)) (node (lf 17114603743) (lf 666609718516678668) (lf 17114603743) (lf 17114603743)) (lf 3293463))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 10847144912192639614982) (lf 1144008871808172056) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1468229558850871302) (lf 9150422830154240180278) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 1621361843598311524) (lf 720650714149552136) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 13758472325) (lf 3383707) (lf 13758472325) (lf 13758472325)) (node (lf 8781505959783715651750) (lf 13690830900) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040714439) (lf 9371981919621785370682) (lf 16040714439) (lf 16040714439)) (node (lf 1108019663920054450) (lf 7969714097152671875092) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 10182981044251920580612) (lf 837764092583575563) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 136352328261814) (lf 125359358771296) (lf 136352328261814) (lf 136352328261814)) (node (lf 66526426865689) (lf 8412697194487219961932) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153061708849987774) (lf 1071957877524906022) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 4228112411) (lf 123158725189728) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421881) (lf 9372062976718496792620) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332555800657) (lf 1103503964429336596) (lf 53332555800657) (lf 53332555800657)) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3539291) (lf 10000343173) (lf 10000343173)) (node (lf 102815948431523) (lf 109963645501464) (lf 102815948431523) (lf 102815948431523)) (node (lf 118760746303624) (lf 8265060179407863906358) (lf 118760746303624) (lf 118760746303624)) (node (lf 69826438291535) (lf 828743704692031500) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 13422878744) (lf 1302673) (lf 1302673)) (node (lf 3691421747) (lf 126456051843126) (lf 3691421747) (lf 3691421747)) (node (lf 14295916691) (lf 8412670166292385923136) (lf 14295916691) (lf 14295916691)) (node (lf 16712130791) (lf 828750302432985110) (lf 16712130791) (lf 16712130791))) (node (node (lf 819742003734659206) (lf 102263641554996) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 855787295844221082) (lf 1116987273641361452) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 52232909840411) (lf 8412724220483030745172) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293443) (lf 972886383511928902) (lf 3293443) (lf 3293443))) (node (node (lf 1318945) (lf 1035944471856726100) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595545760) (lf 1035930175722176564) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1859683) (lf 1103489671583268896) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 1630343) (lf 3359079) (lf 1630343) (lf 1630343)) (node (lf 103915728511147) (lf 139651399532568) (lf 103915728511147) (lf 103915728511147)) (node (lf 1679437) (lf 9372062982216054931510) (lf 1679437) (lf 1679437)) (node (lf 16040911055) (lf 7453178237092054122508) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288473613) (lf 1138740) (lf 3288473613) (lf 3288473613)) (node (lf 34638307581975) (lf 119859653066816) (lf 34638307581975) (lf 34638307581975)) (node (lf 119311307530437) (lf 954875284611039308) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153058410315284664) (lf 7453250302382673575962) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 85232590957989897410068490) (lf 139646432870411) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956063) (lf 9150422824656682041388) (lf 69823350956063) (lf 69823350956063)) (node (lf 6241869901) (lf 9372063002007264231514) (lf 6241869901) (lf 6241869901)) (lf 3326221)) (node (node (lf 1335331) (lf 1117015860944044043) (lf 1335331) (lf 1335331)) (node (lf 8338874188302428700867) (lf 139651399532596) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 59930162274341) (lf 134702523793446) (lf 59930162274341) (lf 59930162274341)) (lf 3440955)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 125905692565667) (lf 15435874328) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1117015860944044084) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407143526599) (lf 5460866824533992112136) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1400971) (lf 3506553) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 112161729380396) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 8043735281518988918842) (lf 6376005711) (lf 6376005711)) (node (lf 679987) (lf 999900281742016524) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 15301640203) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 139651667968076) (lf 135802505322647) (lf 135802505322647)) (node (lf 14966907031) (lf 1144037464077221984) (lf 14966907031) (lf 14966907031)) (node (lf 141304358953199) (lf 101166076461092) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12684796045) (lf 1116994970222805003) (lf 12684796045) (lf 12684796045)) (node (lf 140200551833759) (lf 9150539918246993887276) (lf 140200551833759) (lf 140200551833759)) (node (lf 14967070927) (lf 1103469879031496716) (lf 14967070927) (lf 14967070927)) (lf 3195163))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 127005875364007) (lf 119852807651352) (lf 127005875364007) (lf 127005875364007)) (node (lf 15503794375) (lf 8412580088802280210486) (lf 15503794375) (lf 15503794375)) (node (lf 16040878251) (lf 882806691161735176) (lf 16040878251) (lf 16040878251))) (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (node (lf 11215908654132681342992) (lf 15301640244) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12396644407632502292496) (lf 1008916280579457088) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958517) (lf 7010510426915794632724) (lf 958517) (lf 958517))) (node (node (lf 1237015) (lf 954857684640038919) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 126459138850916) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368585) (lf 8412724216084984234060) (lf 14564368585) (lf 14564368585)) (node (lf 17249067233) (lf 855785095679164458) (lf 17249067233) (lf 17249067233))) (node (node (lf 6375858207) (lf 954875276826345483) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744825) (lf 954863182198259764) (lf 141300197744825) (lf 141300197744825)) (node (lf 12986944728738600517664) (lf 1103475377260806166) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3326247))) (node (node (node (lf 11074117765) (lf 3277151) (lf 11074117765) (lf 11074117765)) (node (lf 12550791339) (lf 1116994970222805016) (lf 12550791339) (lf 12550791339)) (node (lf 12175202411205714526218) (lf 8265096208204882935862) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 7453151215494289850380) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1433739) (lf 119855827861528) (lf 1433739) (lf 1433739)) (node (lf 3959840787) (lf 13423296570) (lf 3959840787) (lf 3959840787)) (node (lf 14698569923) (lf 8265123235300205346880) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 828753600967917590) (lf 2089207) (lf 2089207))) (node (node (lf 18143619768329) (lf 105562444922932) (lf 18143619768329) (lf 18143619768329)) (node (lf 12953559227) (lf 900819992575393836) (lf 12953559227) (lf 12953559227)) (node (lf 104576584816600607743361050) (lf 9150611997831264501844) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3547567) (lf 111063023288394) (lf 3547567) (lf 3547567))) (node (node (lf 10625612834976808763408) (lf 1144030862645379156) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1597507) (lf 918839882200645684) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 1103475378200330276) (lf 15369789635) (lf 15369789635)) (lf 3375413))) (node (node (node (lf 1188959098322862084) (lf 3162479) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 103915728511141) (lf 1026937269984591896) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140421) (lf 8043645209526441345082) (lf 51132727140421) (lf 51132727140421)) (node (lf 140203773452495) (lf 7010501415318493364236) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 12482723851) (lf 5435957257) (lf 5435957257)) (node (lf 11437512780695877238806) (lf 136352327729216) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9002984002601856041108) (lf 1035940077903855692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007707) (lf 101165405372442) (lf 1007707) (lf 1007707))) (node (node (lf 12550627475) (lf 918834384642424839) (lf 12550627475) (lf 12550627475)) (node (lf 96111964126363120197550110) (lf 8043645201829859950636) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1826911) (lf 9371981940512506298464) (lf 1826911) (lf 1826911)) (lf 3260687)) (node (node (lf 6644097059) (lf 1144039658134208523) (lf 6644097059) (lf 6644097059)) (node (lf 11953940561512599404548) (lf 1026932871938015284) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 107598678076771388835266596) (lf 134701583564842) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244351))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 11543085080) (lf 15235063971) (lf 15235063971)) (node (lf 117111747289283) (lf 1008922871206674484) (lf 117111747289283) (lf 117111747289283)) (node (lf 1099004218327990436) (lf 134703463465030) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900799099506311300) (lf 3342703) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 846771849111306380) (lf 1035951066443415576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100344827939107644646129676) (lf 954873084648259642) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 17181819056) (lf 828755799320117260) (lf 17181819056) (lf 17181819056))) (node (node (lf 10805715085) (lf 13690830859) (lf 10805715085) (lf 10805715085)) (node (lf 105015777091751) (lf 15034024032) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564352151) (lf 1026937276695609428) (lf 14564352151) (lf 14564352151)) (node (lf 1711434936395595868) (lf 882806692772347936) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 120409073868947) (lf 981884783653765174) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405471) (lf 954873083708735532) (lf 106115691405471) (lf 106115691405471)) (node (lf 12913153249393756454942) (lf 1103464381204840456) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3227925))) (node (node (node (lf 1138823) (lf 3342663) (lf 1138823) (lf 1138823)) (node (lf 125355399856260) (lf 918828887084204056) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670170696942895236) (lf 7084387493895012302902) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143297191) (lf 828744803935240200) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000834017446539126980612) (lf 3391869) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468655) (lf 126455380754476) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8412697184591615311930) (lf 6375989319) (lf 6375989319)) (node (lf 2007219) (lf 828744804740546580) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 16644104312) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 136353669906516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1108007568621060246) (lf 8043735291414593568844) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 141304358756543) (lf 882806693175001126) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 103364831641740) (lf 981890281211904064) (lf 103364831641740) (lf 103364831641740)) (node (lf 9371810785588483047582) (lf 9371927868729675431980) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 9371954918371161129118) (lf 134699570298892) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3178785))) (node (node (node (lf 1409392645) (lf 3490133) (lf 1409392645) (lf 1409392645)) (node (lf 8486322024707295297670) (lf 139646432870424) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 110514274869385) (lf 1008916279908368438) (lf 110514274869385) (lf 110514274869385)) (node (lf 15973564586) (lf 5534689831825006821388) (lf 15973564586) (lf 15973564586))) (node (node (lf 647179) (lf 94560952975371) (lf 647179) (lf 647179)) (node (lf 12953460911) (lf 105565330604086) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 8043699256020504772672) (lf 1728595) (lf 1728595)) (node (lf 8523817079) (lf 972878684514615316) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256632912558071889926) (lf 1026915279751708683) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 105016045559979) (lf 139654620758136) (lf 105016045559979) (lf 105016045559979)) (node (lf 123709622493385) (lf 9371972922318135263308) (lf 123709622493385) (lf 123709622493385)) (node (lf 2105569) (lf 882809992917844030) (lf 2105569) (lf 2105569))) (node (node (lf 10671579287) (lf 1008918473160097803) (lf 10671579287) (lf 10671579287)) (node (lf 106115557105825) (lf 1144014369366392884) (lf 106115557105825) (lf 106115557105825)) (node (lf 141302345490593) (lf 1103472078994309146) (lf 141302345490593) (lf 141302345490593)) (lf 3309867))) (node (node (node (lf 73735) (lf 3440993) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 112163608428568) (lf 26941055131661) (lf 26941055131661)) (node (lf 120410282221763) (lf 8412697182392592056374) (lf 120410282221763) (lf 120410282221763)) (node (lf 1958063) (lf 8781316788803793485836) (lf 1958063) (lf 1958063))) (node (node (lf 1433759) (lf 126452897726488) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 125356808634426) (lf 12550824083) (lf 12550824083)) (node (lf 51133264076821) (lf 8486511185782886891584) (lf 51133264076821) (lf 51133264076821)) (node (lf 2039929) (lf 101165136936982) (lf 2039929) (lf 2039929))) (node (node (lf 48929945329673) (lf 123154362794036) (lf 48929945329673) (lf 48929945329673)) (node (lf 1548461) (lf 9371765739143089799212) (lf 1548461) (lf 1548461)) (node (lf 120410684874907) (lf 8486511200076538052698) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260681) (lf 1071975470918910040) (lf 3260681) (lf 3260681))) (node (node (lf 15100813471) (lf 1026940568519524363) (lf 15100813471) (lf 15100813471)) (node (lf 13624713411) (lf 1116998268757737524) (lf 13624713411) (lf 13624713411)) (node (lf 1859779) (lf 1103490771363348516) (lf 1859779) (lf 1859779)) (lf 3522869)))) (node (node (node (node (lf 155659) (lf 3522881) (lf 155659) (lf 155659)) (node (lf 12013887651) (lf 12885426200) (lf 12013887651) (lf 12013887651)) (node (lf 125907840344261) (lf 1144030862041055284) (lf 125907840344261) (lf 125907840344261)) (node (lf 61029942616135) (lf 134705074077790) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1138699) (lf 3424627) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 1144040757645852696) (lf 3288719399) (lf 3288719399)) (node (lf 112713499443340) (lf 1117002671233892410) (lf 112713499443340) (lf 112713499443340)) (node (lf 974931) (lf 8781415867995595816972) (lf 974931) (lf 974931))) (node (node (lf 11879587985) (lf 14630469643) (lf 11879587985) (lf 11879587985)) (node (lf 135802102669479) (lf 17047289982) (lf 135802102669479) (lf 135802102669479)) (node (lf 16577667271) (lf 1008926176720978010) (lf 16577667271) (lf 16577667271)) (node (lf 17181868220) (lf 101165808025632) (lf 17181868220) (lf 17181868220))) (node (node (lf 12684894363) (lf 109963646132282) (lf 12684894363) (lf 12684894363)) (node (lf 140200686117039) (lf 8265060173910305767468) (lf 140200686117039) (lf 140200686117039)) (node (lf 123710025195727) (lf 134699301863432) (lf 123710025195727) (lf 123710025195727)) (lf 3211543))) (node (node (node (lf 1204363) (lf 3342667) (lf 1204363) (lf 1204363)) (node (lf 56628540203047) (lf 1026915279751708696) (lf 56628540203047) (lf 56628540203047)) (node (lf 1468216364241534982) (lf 8264979114614571089974) (lf 1468216364241534982) (lf 1468216364241534982)) (node (lf 1108012517094375590) (lf 828750301493461000) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 13758505101) (lf 3506557) (lf 13758505101) (lf 13758505101)) (node (lf 12819226791) (lf 12482723892) (lf 12819226791) (lf 12819226791)) (node (lf 14966972619) (lf 9150593969139103825978) (lf 14966972619) (lf 14966972619)) (node (lf 1859795) (lf 6272586620770541846548) (lf 1859795) (lf 1859795))) (node (node (lf 7748434236364146507923) (lf 17046683659) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 126458467762266) (lf 136352328261814) (lf 136352328261814)) (node (lf 1777753) (lf 9150539935839179931724) (lf 1777753) (lf 1777753)) (node (lf 140203773386943) (lf 972878685722574886) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 4228128799) (lf 116561655423060) (lf 4228128799) (lf 4228128799)) (node (lf 175926223028272) (lf 9150611975841031946284) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690018385) (lf 1103472078591655956) (lf 53332690018385) (lf 53332690018385)) (lf 3326241))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 918834384642424856) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 972888033719779464) (lf 1144024268729729078) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7315693613) (lf 6124985642184786214924) (lf 7315693613) (lf 7315693613))) (node (node (lf 81605370723245044590002182) (lf 102258473893899) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460881) (lf 119858981978166) (lf 12953460881) (lf 12953460881)) (node (lf 1745107) (lf 9371864829330008408128) (lf 1745107) (lf 1745107)) (node (lf 8523800631) (lf 8191246162823429537812) (lf 8523800631) (lf 8523800631))) (node (node (lf 10671546515) (lf 1144008872681259052) (lf 10671546515) (lf 10671546515)) (node (lf 105015911211163) (lf 954857684640104492) (lf 105015911211163) (lf 105015911211163)) (node (lf 1794139) (lf 8412697198885266473044) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 999903583229689918) (lf 3195139) (lf 3195139))) (node (node (lf 14966579351) (lf 1117004865827602443) (lf 14966579351) (lf 14966579351)) (node (lf 141300197630113) (lf 954865381221548084) (lf 141300197630113) (lf 141300197630113)) (node (lf 1153045214564909216) (lf 1103500666297057306) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3457325))) (node (node (node (lf 1122439) (lf 3424613) (lf 1122439) (lf 1122439)) (node (lf 11068532859376786292748) (lf 125357748158488) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698537163) (lf 9371954895824997842998) (lf 14698537163) (lf 14698537163)) (node (lf 17114718415) (lf 6272586616372495335436) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 139647037456408) (lf 1187857) (lf 1187857)) (node (lf 11363716796102272647188) (lf 13423345728) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 102762974708232082422267924) (lf 9150620994035402981440) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 1693419988130267224) (lf 7453223280784909303834) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 10404224882845061103626) (lf 136347495333899) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738356211759) (lf 7822257251347178405932) (lf 35738356211759) (lf 35738356211759)) (node (lf 120410617757850) (lf 9371972930014716657754) (lf 120410617757850) (lf 120410617757850)) (lf 3195149)) (node (node (lf 15101075617) (lf 1144034161180262490) (lf 15101075617) (lf 15101075617)) (node (lf 15235342531) (lf 123158724870196) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971973) (lf 1103503965503078436) (lf 59930430971973) (lf 59930430971973)) (lf 3522871)))) (node (node (node (node (lf 548883) (lf 3227973) (lf 548883) (lf 548883)) (node (lf 55528894275619) (lf 14630469656) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571875973) (lf 1144034160575987764) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1103500668712976446) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 614411) (lf 3424633) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 102266124582956) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 8265060181606887161914) (lf 1695823) (lf 1695823)) (node (lf 1007667) (lf 909828289194442764) (lf 1007667) (lf 1007667))) (node (node (lf 1812111379) (lf 15033524320) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 125358016593996) (lf 100617327796375) (lf 100617327796375)) (node (lf 14967005335) (lf 1026943873765376096) (lf 14967005335) (lf 14967005335)) (node (lf 14093884496544902529086) (lf 7969759141945038684196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10805747853) (lf 981886979388424203) (lf 10805747853) (lf 10805747853)) (node (lf 140200551866551) (lf 8265096202707324796972) (lf 140200551866551) (lf 140200551866551)) (node (lf 15101321375) (lf 1103463281961631756) (lf 15101321375) (lf 15101321375)) (lf 3326231))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 10847144912193109417990) (lf 102258474123288) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736546106338197510) (lf 900825490804703286) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 197919140266084) (lf 828753600028393480) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 112711552835717) (lf 3408255) (lf 112711552835717) (lf 112711552835717)) (node (lf 1450033) (lf 14227767348) (lf 1450033) (lf 1450033)) (node (lf 16040845519) (lf 9372062984415078187066) (lf 16040845519) (lf 16040845519)) (node (lf 991349) (lf 720657311219318804) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 837764098019508268) (lf 14295408787) (lf 14295408787)) (node (lf 16644571321) (lf 126458870415456) (lf 16644571321) (lf 16644571321)) (node (lf 66526963769369) (lf 8486484170782192386124) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153061708313116862) (lf 7969849215037097885734) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 6375596059) (lf 126457260073062) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421857) (lf 837769590141796404) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332555800609) (lf 134700107366420) (lf 53332555800609) (lf 53332555800609)) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3162463) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 954865381221548056) (lf 11611234467) (lf 11611234467)) (node (lf 118760746287240) (lf 8486421108292781178934) (lf 118760746287240) (lf 118760746287240)) (node (lf 69826438291503) (lf 7010429357724455305228) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 13422911512) (lf 1433745) (lf 1433745)) (node (lf 3959857203) (lf 136351656640566) (lf 3959857203) (lf 3959857203)) (node (lf 1794259) (lf 8486457142587358347328) (lf 1794259) (lf 1794259)) (node (lf 2040055) (lf 7010483406417541988374) (lf 2040055) (lf 2040055))) (node (node (lf 18143619768341) (lf 102258474123275) (lf 18143619768341) (lf 18143619768341)) (node (lf 855787295844155546) (lf 1144008871808237612) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 104576584825608357357961290) (lf 8486511196778003169364) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 108864000032838) (lf 3318163) (lf 3318163))) (node (node (lf 35736342700049) (lf 1117009264881107028) (lf 35736342700049) (lf 35736342700049)) (node (lf 9445602264933595480224) (lf 1116994970222805044) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913040483) (lf 134700912476192) (lf 6913040483) (lf 6913040483)) (lf 3260721))) (node (node (node (lf 1122313) (lf 3457383) (lf 1122313) (lf 1122313)) (node (lf 97318390292621) (lf 1026932871938015256) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921925) (lf 900825491073138746) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040911023) (lf 8781343810401557757964) (lf 16040911023) (lf 16040911023))) (node (node (lf 5435957261) (lf 12214919222) (lf 5435957261) (lf 5435957261)) (node (lf 11437260579116744491030) (lf 123158187999296) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 119311307415701) (lf 981896882375311436) (lf 119311307415701) (lf 119311307415701)) (node (lf 9445854497302812229816) (lf 765696604417376282) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10671579283) (lf 837769595309211702) (lf 10671579283) (lf 10671579283)) (node (lf 34638576148527) (lf 9371783753541599313964) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321749) (lf 9150612004428334268512) (lf 6510321749) (lf 6510321749)) (lf 3162383)) (node (node (lf 2617548835) (lf 1117018060974129252) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 954875276826345524) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 134701315129382) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473723)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 125905692565637) (lf 16643981336) (lf 125905692565637) (lf 125905692565637)) (node (lf 125908377182341) (lf 1144037459110920244) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143526567) (lf 828739306377019400) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1663115) (lf 3539321) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 116559775957036) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 8265096210403906191418) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 101164465848332) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10403094675) (lf 15301959780) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 119860995244116) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16577716375) (lf 1035953272043389028) (lf 16577716375) (lf 16577716375)) (node (lf 141304358953183) (lf 972867686445547556) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 87971266199692) (lf 1116994971498381370) (lf 87971266199692) (lf 87971266199692)) (node (lf 7084410014100092207262) (lf 9371900847131911159852) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 17114587355) (lf 1103472078054785036) (lf 17114587355) (lf 17114587355)) (lf 3244315))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 819750800901554310) (lf 123151745187864) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 15503777987) (lf 8486367065097252634678) (lf 15503777987) (lf 15503777987)) (node (lf 16040681643) (lf 891813890416492552) (lf 16040681643) (lf 16040681643))) (node (node (lf 385041) (lf 196615) (lf 385041) (lf 385041)) (node (lf 1369121227842879504) (lf 15435874356) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1513254010252525584) (lf 1035937878343729216) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 2040053) (lf 8191102047635353419796) (lf 2040053) (lf 2040053))) (node (node (lf 30238247673875) (lf 954857684640038923) (lf 30238247673875) (lf 30238247673875)) (node (lf 11585104751532957909034) (lf 136354743648356) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 16711885013) (lf 8486511192379956658252) (lf 16711885013) (lf 16711885013)) (node (lf 17249067201) (lf 101166479114282) (lf 17249067201) (lf 17249067201))) (node (node (lf 10805829787) (lf 981896874993221639) (lf 10805829787) (lf 10805829787)) (node (lf 106115691323553) (lf 981884780365135924) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 134702523662358) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3162411))) (node (node (node (lf 13221601413) (lf 3293535) (lf 13221601413) (lf 13221601413)) (node (lf 12550758563) (lf 1144016568389681176) (lf 12550758563) (lf 12550758563)) (node (lf 12175256455500821782538) (lf 8412670160794827784246) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 13503584176538181550126) (lf 666609716033650700) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695883) (lf 123154362794008) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 112162668904506) (lf 12550856883) (lf 12550856883)) (node (lf 14698569875) (lf 8412697187890150195264) (lf 14698569875) (lf 14698569875)) (node (lf 17114783927) (lf 855785094336987158) (lf 17114783927) (lf 17114783927))) (node (node (lf 48930482233367) (lf 13422878772) (lf 48930482233367) (lf 48930482233367)) (node (lf 12685107373) (lf 7527091331768779194412) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 9371972926716181774420) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3383707) (lf 118759604551760) (lf 3383707) (lf 3383707))) (node (node (lf 10625756950164884619280) (lf 1144030862041055243) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 4765294659) (lf 954868679756480564) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 134702523777060) (lf 15369789603) (lf 15369789603)) (lf 3391797))) (node (node (node (lf 1188963496369373188) (lf 3244399) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 97318390243469) (lf 1035944469373550616) (lf 97318390243469) (lf 97318390243469)) (node (lf 59928820162629) (lf 8412580091001303466042) (lf 59928820162629) (lf 59928820162629)) (node (lf 17248936113) (lf 7453223273088327909388) (lf 17248936113) (lf 17248936113))) (node (node (lf 3288604689) (lf 12886007872) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 139650862661696) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1098995421161226388) (lf 1117004871196672076) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1007675) (lf 972862188887408666) (lf 1007675) (lf 1007675))) (node (node (lf 14698111123) (lf 918834384642424843) (lf 14698111123) (lf 14698111123)) (node (lf 96114251527134608588390430) (lf 8265006130714777223212) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690034767) (lf 9372063005305799114848) (lf 53332690034767) (lf 53332690034767)) (lf 3293455)) (node (node (lf 3422904355) (lf 1117019160485757030) (lf 3422904355) (lf 3422904355)) (node (lf 11953940565911115702276) (lf 1035940071326974004) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 107598678076773038304034852) (lf 1103500667370799146) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3277119))))))
set_option maxRecDepth 524288 in
private def p37630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228441a84bea1f3019c21a50f78ef6421c03e47818f02033a87ac7130b1543ce3898380828b019c0ae8144a1e3091416882f307560df2877c2f3047d43b62d98f98a1d7421c41c475180ce1d42874c777019d08ae1158232911b22a4446869ea1cf0db4562407980ce010c03c50e5a10e1f52871c067008a01ea870c3ad0581437e2d984c2a1bb1c4c32e50db81720a1a817c06720d621843dd8231002a001c817506b80ce1da43ca906aa0c7418c11b50d980ce05740a447ff91061ffa81cc0cf2072078a86bd0650f3d1f1e43087c6902f224440b50d58446089c869c2030509209e4028826a1a30ca419947b38f66033a867c05d04f6433610182208ef31de40675045867a033c822816ea1970f2419b4f99819e130c7cc8776a1930a9c34050c782120b42862c2cb050941561009054a187019c07880a300f643068438770a17f046c0a1424b867a092a80dc073203542f604a824aa1431adc85050bb86da0eba85cc1bb0372401c1a090b7916e1fce45487f2a16b41943d547c591061f12859c83f100a1dd2858c10904fe0b42857c897101542b602e81a48eab21843aa50ab854608fa854c6eb214f1c1c44a88a9114d429602981a68ddb1adc26485350ae61bb280dc2a32035428e43385bca1431b1c375484f9152213a84fc2b71fef194c34147f19fee1fc244bc899112d42763bf80ce908722a4421509b8d7a0b5c176509985ae0baa84bc1c9075142563198f82a1270b641bc8340916722d445990068f0b1e144518762a12312dc2d3507f8d7a41fa847c071039a0c240aa507f85ae41fa846c06b0efa1ee406786550471410e12687c1819e410c3e047bf91421efa845c8910f6d42263d5908791221d92842c0690289420e0ae81dca0bf01a482f50818206033a83fc2eb1fd20d0283ec8b50fe141ee35e82eb200a1baa833c7c120ce0afa043c055010d1dbe451876ea023408415f4f878d3e1c1c7c3888a8e33404438c50798d6e4044803475f8ebe22cc7f6507791461f02831d0630f6d41d60f783daa0df01ac837505b8356033c05287b38eee22843b6475780a601540d2474d8f661eec3a687570ec2209482d48218ef6033a3a8c0cf0eee1dec3a687510ec2208482dd05b00f941ce4488820a0e31f6415f506f83f608ca836c3e3086d41ae03c8005028541a605182bd0ede419e45187d2810b01540425061a0c2033a832c8910f21418e448877aa0c31df47d68142a0bf033c3bd905d8ea21e440a547d98eae1f6282dc00908611e36450878ca06b01a481a505980d2010c07c815d20af01e480fc0cf203e1d8282ac2af00e60c1c11f505391061e82815d02b0f6541460d98142a09f0abc192504d91421eca3cec8a30f39412e450881ca093033c3bd8751104210ba823c0cf208b1e74821c8a30ef141061df83a4a07f1d3481ec7a703bd40ee3d988a10f4d40e680f87a6a06f03541685035823640ce067877b0ea21e440a25031823a05523c9c79311061ee2817c14300f240b63c6902b91421d82814c7a9204f228c3c250258eae1eea115c7bb019e1d5c3bf42238446008c115418981360622811c1fb046106260928188a043033c3e8901f91421dda80ec0d501ae0ea280dc201047d022e037808aa0333de43745017804a405601c8220a0271c5c808c8b30ebe22964528706a01f042c0424f7b813606221d1c6c71ef50e861d180e70741403639d86690e651fbe361840d09f11d763ae87ee9fd33fa43f8500b8d8614fc37b475b8416083435a46ed89da211c376875b11394026361870ea00f1b1c7f64fdb9fb61fc2802c8950fbf22a43ef4759912e1d6440583ae9fdf0adc1d745bf8e0e16fc7f788a6a0071b6435f874506561bda800c6e50de71afc3a086f29fff3e9c01d4ffd80ba08927fdc6cf0e313fe60ec83b09fef1d7c40383b09feb0ec417d8ff3900e1fa645a87e89fe3210c7f7c8a910c93fb637d87188fc31f841d8875910153fae4598fe9916a1f727f3c2ed1f531c1c7d487e09fcb1adc3764fe38e8a3f5a447c88f0d3d211644c88449fc31b4c3994fdf82561ad23ccc75b0f313f76420884d916a21327edc8b511253f6608782d09faf1afc3794fd583de174a7e9c7590fda0bea7e8c8990fc13f3e16782c701d93f363518f8a9f970aac1304fc988d612327e3c5bb10cf225c44c88668c071b043014fc58e721bd27e1c6cf06e20be27e0c021006e108a7dfc20504060d6213cc20304f209827dec51d0a2a04ba7ddc06f021a02127cbc3ed1f2d3ee61af83589f6f1b5c37c47fb91421fea7dac73f06c61c3a7d9c0750dc2110a043c06f0216021a7d8c009000a000424d842f028a3ebe4118fad91061e4a7d5c70710de3ea644c88aa9f4f081410386b48a4b1b842928075095a110a7d2c6d70de53e8e25b80ec9f43042c7cfc06f01093e76085806f0896021a42bc8a110ad3e6e25e881d1f33228441a4f97813e12b4239452b8a561aac2924f958e0e0ebc45388a910113e4e36585370dd93e463528f8f86ce1c3a7c6c6a51f170d943874f898aae1c1c4268f87916a22927c2c20904c13e0e35b86eb0bf23e0644a886d915221b27bfc6271ed93df62b885589ef71bac38b8f7991263dde45a88b29eeb1adc36586ec9ee7134c26a803a9ee31adc376869105d53dbe37f82d906d60cfa7b6c2090552091a374c6b70dd1) (ReplayFast.packedGroup 6 0x21ac81e50d7a10a435c0b8519190c2196a8c7c7c30366046c3d0518d846209441798339073d462e3ec82c0a31345340405187867205ba8c2d02b2239460e843807ca3031724387515381f6454a8bfc0571f3d440e88187c2a2fb0bcc196517b8c2645e61ef8436a2ef0eec19651758dba1cc28b9c1cd206145c60d9811b210945be159916d896a03b28b5c40f0c0545a67d69084a2cf1cbc15983a6a0cf0a3483351659f5617f28b1c78d20a1458619c83ab073d457e8329084a2bb0a340fc9067a0ce09328adc707101e0ec28acc3eb07d21ad28abc1b710d5455603d902d20a1454e24f84be8e4b0acc39283a6a2a31cf436e85950e61453e03d914d8ec2452e3c69084a2931fa43ee51478aea21f28a2c10b227301547cf511f915621a42dd510d8ede028a883c7b91f5a052a881d08b223943d60ae9050a1e31b9419450e98dca0c82870c2510f861e86832814a864f045c3d0431f863e1ab419350df807e028a86ec11b02951dee039877aa18701cc87850b989564372849c1b720694236033910ca0d30244834422b80d608aa831c06b20c51c6637d8718a0ff0a74846505b81e6416a83cc103097d41b60d990b88e9b01b43a65059835a4162292c5250a4d1e8614b87a087b301ac1ec424b812a092a7fdc0fd09793ede24e90de9f4b0a448704f7d812e447a45ac4ab21e922c614d9106915f128c83648ad8df641e2454c09121850e8e37d83a2914f1afc7d248a38d7e3eda0a2c1ad028910c624d84309143024488148998dfe41fa448c6ff2125223e030822091131bec7fd407d80ce01f203fc06700fd01ee033807a8103019c040455f8dfa157a2adc6fd0ab5155e37e85568bf71ae42fd45fd8d7217f20b7c09302dd08c60358230814f0244053424d812a09320b8c09302e105d60498174886701b421940a38122028a22ec09708b910be036842e886f01b421b443580da10d211ac06b046908e60358238846701ac119423780d608da0a5c0690295051e0348146829301a40a4414380d2050a22dc09708b5117e04b845e814b024405240a9812202a2177c6bd05dd0bb635e82ec85e31af417844ef8d7613ba279c6bb09e513c635d84f089db1aec27642eb8d7a0baa128c09504a1118604b84608dd71adc37547158df61c5219fc6ff067d157637e855c8ab31bf42ac48878dfa3df21a2c6ff06890d0e37f834286831bfc1a046ef8d6e1bba275c6bb09d51c5e37d87168e371bec38d424f812a093a0b9c09302e517fe35c85fe8bef1ae42fb45f98d7217e2442c6bf2271021603880849107226444747ed91321fb2437c89910dd21f645488a6906322a441847cb91521f2a3c3c8910f0d21ae45090e89053228443e4811914220a2407c811101d1fe640887f88fcf20443f3486990d621a2429c86b10a5211e435884690ef222443b4833911220ca438c88910e11a7e45a869e90eb22d443a4805900a221a43dc80510f5218e402886290972014425483f900a20fa40dc80510352186430888490f3218443c485d910621723d6c8830f591d3e451874e902b228c40a470791621c1a455c8af0e0d229e4538706911722b4383475391561c1a34fc88b0d3d006e3a9801a8e9f1d3c00d511d80d64472828c11b00d24142877c1ab21dd42ae03990aaa1331af484c500b8dae402a7e5c09d1f953f1635f8fc484f3027413c4473813e11ca05dc0990175181636086049eff01cc7bf423f80e608fa123c073048d090e0398242848301cc120424580e60912130c09d04c13e1604e8f8489f71b0c27d444380ea110a0aac07102a90236037808c8c131b0430446078d82181a280c6c30a0113f636184fc89f31b0c27c44ff8d8613fa044c06f01111bd635f86f48df31afc37c46f78d7e1bda8a1c6d50de53e7602c8f9c9edb01cc7b6500f80e2403a8a0c1c1206301c481850ef812643ba886c5b9221944fe2f3803a8ecb1d9444887d505811f3e44487cea27b1d1c344513b80e207040aa51398a8a3e923c8c07103821e423d0c095036a0cf43d0816ea01f014c807505d812606d419e811b00d60a6c0fd82f520b944a607f9128a17f06d403582f5217d44de02981051f3d4176128905d0f851ff683287fc8f431e8412851358b4e420626b856ea047198c3e2c73b0e6d1e863e287a0900341ac3dbc86110010f6614d81b5067a408c1c087b711221ff21e8c3d90e160f42417c805105d40fe02b8fba8f3722843cd47bb812203d4136804901451d5600d87550f751dde07f8097210216e481f8776a267070407651318402089a3bec43d0a51033e067877d110621742c347c18f820942897c06f00ae0222896c77d019d420624c9080a257015c7d050ef822e05ba3c8c1550042403a3c4c8830f111dee03380cf00ce1dec448879121de050a894c3ad03b9449e2e28528a24b025482f5123a0961d8287dc0cf21f61dda890d0b503c5447e1f18460a0c7418c067511d852a408a88dc16903bd446640f882b914620aa88bc09d054203b288ac067019e1ddc450876100fa001c1155113859a03b240ec81d1142444641a84c2a21f01cc15180eca21b0204885d08903c5441e0da8093220d442617a902ea20f046c17a905ea20b11d425f5103807e029a3bfc0cf0efe2184442865ca203421c3e150ff8932019c836443180ce10c287ec0ad051143de87b80cea1f7)) (q (ReplayFast.packedGroup 6 0x42629bfc09f013212429bec09f013616442b6537b83de068a9bcc36526e31d149b85373813200bc00f809b26e54dde2999375899213b29b9c13b03494dc635f870ea6df027c04d9364a6db13b49b5c2ed26d31f9c42453678132026c0d1536589a215ba9b1c099013a0a1a9b0c73f0e694d7e1b18099003e02740188fb526bb488c143535b911621c42fb5229894248a29acc28726af007c0188226a18b026404e90c4a6ab027c04e91dca6a71b2c9a94fd39fa622e29a0c7e726814d4e17d8fe50eba227a9a8c847113a3dd29a7c5810ab14d3601f807b218222829a5c6cb05b20bb48a482faa6931b2c16c836b1fe94d1e44188b8a68b198c343534390da21f434985f8a683227c375533f85520824120533d8be62c2299dd0e3267340b40a1533785464cba99ac05f01754cce10782110d694cc604a828d21394cbe1008240a65b043c1e482d0a657185c21a5329812e128c4355327853606f4410532582c20522991c5af0b114c86084827701754c7e3668716a63b043c98dc1c301d94c660879317838a03b298ac2a104e6080c13053138762202440587df112e3dc2459c8b311254c467c086eaa60b01c4982530fa5e603b404d8358a61b11e423b8e58a60f4c1c19a530b8d6e429c7ba53078dae070c983521ba43610ba984ce6102c2391a983c1f30a861d0c19686f6a60b01d42955303820e397a980c49b05ff448c21a42f785ee1a4417f517d877645f297fc03f08f202928afc11702b2457a97ec06102754bee3138246a5f30a941cf52f7854a0b4297ad0eb097d46660279198a5e7027415580eca5e31e1c09a478589d21e1403d52ef82560d347bd859f07414bb608a811b1c911e163c28134a5d704ac7bd510da21a1d8a819c0692065457e0d9915f0f3e05ba974c06500754b9e0fc826b21794b9614681f904ca0932971c4a90c1e10da95ec4ad25794b860e4834f05560e7a96fc34f1f954b7629d854108454b6e08480baa5b33f4440552d787060b7c1a952d586f23dd47bc8feca5a702e40d352d1854a0ea2967c4770b754b362eb85f8a59716f443488baa593211445c52c78db21d0437a52a58c9a4a92962c2ab074d4b0e26884f8a5830ab413c52bf8d7e4aea95ec3ed088510ae05c828888431084012842aa5771d0438752b980be122c95bc3e708454ad616a87e705d54ace42388aaa56307542e752af8b0215c42de52ad89a213ea955c6fb10f94aa6421886d0bee1a6427552a78af64a961fc8486a547133c29d84faa543134427f529f86da0d0a94ec3f723bd4a6e05c92998302069294bc6e50a594a563728322a527104c28052918e8e174a947c2d506e20bea1f4c6af0c0a180c03283e908454a3626784faa51715f480352898832181a908c46b24214a1e3fa8fd121354a163a3870ea50709647dc52818afa15aa93fc5db0c8549f60f783d4a4f70da41aa527988d615a293bc1810ad549d62ef803aa4e71c2c340455b8b02156a938c847113a3f92937c093012e48e42648851108a13b2936c6c71fc949ae15583a4a4d31d24387526783b21702932c13909fd498e2ef85dd0075498629884eb07ee125292fc18124bb135c2b55113858a444a92dc35f0e1d48e62b99238a4b319c43379257a49e174292ac67101d9494e85783b0a4a314ec2e7524f83da079c076524d83aa1742925c3690761492612c8644a48f1c1c3458fe4a48b176c302524384b20d4a920c6630e6548fe16b8344a47b429c7f2523b912e3f9291cc4c90ab9425e155834f212d48de035882520e640944108011046548d604b84a510d548ce04c810701d948c60108220a45f0cf41c0522d80c2089a915c76f103d48a61f19227886e448e891807c915f01a44578faf0295489614883ad06f9488e3608226a443011490fc0fb00f948762f08642a437448c03d52198b3a485e26b8568a42b1ad47d3803b0bba08a2909c1b905ea050a908c4d70b1a15a2907c0f7009612040535071a0e21e528aec26522b948360cc9180a417066c387520983820efc0f9513f8bd244fa903c61d0c461ad2902c5950b95480e413842ea08b025414b90448f83025414b833d0f81480683b8250a05740ac11950bf85ea42fc3c98230878f0f3c1e3870ea3ff133c27c51fd854a043c1df82d0a3f707dc03c902b046147e624e886aa3ef0f0c38751f5807e120403d91f3a18202928f8c07b23df1dac8f6c83f098547ae0e78154a3d319fc38751e78cf21cc28f2c10d2271478e1dc839ea3c300847cf51df8bb6180a8eec6630c8d47561d283a706c247528c6c29503f602540358821213a422c3e3918ca26701c489951db8bae17f28ecc33d052e1e6c3df91d7002a09428ebc33d036a05ba8eac2df06b1474e1c380eca3a307447d151cf8bc219228e6c53d099e1fba8e5c5b9097947261ef842ea38f199407651c586ce0a1a8e1c60b088547068ac8426a37f15ec38351bd846646ee00c8436a3730a3c30886589f470acc7d151b78bb619228dac793046d46ce3cd8170a3630b5c19f51af890202928d6c44b011546ae179839ea3531e348b851a78b72077a8d2d0851f5a006a8d1c3e50845468601c8424a33b21ac3c08761104e46728cfc3bd0e1d467603e919b801210ba85ac5b103be42d484251938202464a833c10320cd46662748134a32f1c2c34451958e4e1c3a8c9c5b9207b) (q (ReplayFast.packedGroup 6 0x549e0498095247d549625b82ad01d9548e10c8270aa43151c2e5551f83de1742a8ec18129d5546e100823eaa3316342a085caaa2f151c9615515871a4fc2a89c2a30489544601a8021044d543e1818242aa1b0804121550b90d6489e009842e846b489c11a55098d6218baa83c15d28c154163598324aa0740b403d530787764c1aa80c3c929b553fe1ef84328e9b489c3a654fd896e074439785a6a7c707ec9f154fb8dba135c2cf8522a9f3167c92e54f78dc6176431554f58dca147419254f387f22c022b1c12d0ac53e8e03781051f4553c62dc84c2a9df1e4c0a454ed83ee0a6c118422584060892a75c4d10ad553a62f2803aa0331b1c80c8714a9cf0ea41d3835d06b1539609685671ef5538e02885f307f9538625785650b4d537e092908ea9bb179c2348642a9b7043c0f982d129b30d9c94254d7804a0f9ca0354d58dc218aaa69c1cd074d534612c8280a99f0a8c12054cd8902012c07b849b07be472440f9073102a20e41fd85330979532e1ef849b241e1dc4a64d073085d531e32685f6a7971b242eb93cb0dd53e1e16a8f86a98b175c31986eb112a21b444687010bed237e46f8531284623aaa04c6172811530e2b984c909d5233644888cca9831c547bc8fe4a81f07dca0754bf8eb21bba13cc34704f152e60d694b8a97b088430354bb85e64b82a5cc0ff206552de39d870e901b21a440654b583de509aa59c7ab03bd52c60d694af822a4212a56c1b103bd52ae0dd9084a9534ab421154a7812a07ec3a754a5808e03cc05254a3808e04d2a50c1350f0e1e7aa4fc6af09fd527626784fea93701d403986e10c5d5266370852ca92f1b7447751f784da029a277c84309dd0f2e1e591f6a92b207ca49c82b08b952464318586a91f01d403886af0d5214b2a46c7e705e1522e35986ad0a595226375900505d9521e07d828f290b21ac8198761000a01eaa41c1fb04555206327821905e24e1e9c385fea0df0a54837547f91664282a3ed08b046551ee3698fd6a8f3057c0d681e2a8ef00a400e86c3027551d60c082df06a951ce2b99374a71b4e3484d54718d220bb2a37c7df270951b644a884309e551ae36b85430e863f5aa34c82320e63eb4410800f2109519e2ec8604a8cb1abc3548528a0b7024c82d54638bae17daa30c29b2211517e370942ca8bb1d249e4545b8fbe0bc2a2cc0e101a607ca783c1ad1c8d3b86770815d1e0d515e3c68142a8ab1b0438754538d8e1c52a28c6e10bc218c2a27c46b0c85513605c8494a8970db4803544986c20e9222dc3e308b540d60d99034a88f1b74a164949929225b410c89f6a88b2254a21c7df05d54e4e9c986eea8831d247c5543f81c2034c0f99426a8433f14a1052278032001c913543d8e824e7a4dac361136950ee23a8428a84f01c40379426a87315c438c53a58ec2412c217522ba4560292195c6d906564e92a1bc2f511ed50d603c8761045e21aa7f1c6d71fc550ce9c382eaa863439415f5423a84650be36b86f2a85b01d403884cf0a5150ae720815f1c4d509ea1294271c4201c4037942982ae389aa13c071284a01bc7175425a84a05740b18ea6a84b3acc0ac8ed4a20f441c11c54238a8a240aa10c0e301c201cc038831f0db20c949d282df0749507e1b88889283b0ebca0dc80f11794b4e1b392d2936b06040d048d5936a23540ec89a49e134da484d4ee380ea01c40378ee31c7e05747844fc58da63f128ddd1bb045550662ec862ea6bb1c349ae5417804608faa0ac767104610bc004807aa82718fc320862aa44b06bc9125411a05a0522a07c28f04551d363a682329feb06cc0da8ff4a81b0b7c1af8354a81707dca04c29d0465501e27c813aa80b12f4a01d18310714f6e02993daa35b01648d65401896a110a9ffc73b23cd4ff607480d903e54fee33a85e10c554fe624593f787ce11ca9fac0d501ae167c1d453f3822e05c29f8c6df0e654fbe14980f51041158e2b18f7aa7db1d6c11f53eb86c21c3a9f4c55502e943ce0de829f21e543760d990dca7cf01a40dd909ca7cb15947cb53e3852a08e29f0c1b902954f7e2319218a7bb06cc08d815721ad4f6e0828088a7b308cc9ec87bc8f9309343e493d9900a19629c1d3830cb14f5e0ec93d5a4a61bba9e9c63b0d694f461b381a3034e047c7bd53cf82da0d0296bc35d25ad4f360398241006203b29e5c89510da17da9e4c35d0e1d4f1e33486db8db61cc29e2c4cf27871b9435a53c180aa022a9dfc69b05dd4db6347869126d94d8636f838d26c14ef626b8569257a14b29ddc1c325e54ee636386e889cb1a6427285fca583176c8db92c10c854ede2358492a76b176430152b78c0a180c03292b69117176c12986448913222c4198488a7671b9429153b18ae216042ab53af86ce02e414253ad880a105c01d53ab86e20ec28e7c09f013a473a7d4c6bd1f514ea62ec93a7887a18ba9d2c7450de94e8e3a98fd105d540ae815807ca01b1b6c80653a18e921a0a9cfc6d70de94e762eb86b91f0d4e669cb9398a737211c275539986ca4dca9cbc36527214e563298716a72722543ef909aa7231b0c934538f85da4e363f3889f1fc94e2e04c801f013a00c41138286a713151c27c538790e21f8a862c36321894e1616a82eca6f70d9404c809b26f51df6370877ca707218484e4925923e18cc4924fa99f5242629c0c8950fbe) (ReplayFast.packedGroup 6 0x55a27eec5731fb959d6b3283529aa315c46a856738d8e1b2c3648c72ace312bc25895e4acdf0d84b2f835503860682853c6b7214d59b62bc857117f159ae1aa8357013a5992b34c09b013a0d5ab33c4cf2b6d4d9e06880db03e64d9ab32c2e505ce00eab31c09b01320692b30c5df04253f9e35e8fe6acbf06840d2810703e5491e44f9246acbb0ab4399565b826a40a40ef56598e7e0e2439a56578d8252dab2ac6c7271d594e29b8a74aca307ac1eb55a7898e1a74ad3541da83a1c5ab1ec4cf2c79554e0989552ac9f1b049f555a7ab4e13faac2c16d0ab91f36ac287ccac9b0b7c1cb8354ac970b7c1cb8352ac93176430355e58e7257926b5cd6b0d161a5c9c75647a14259167c188950d36510aa19c69128655606ac086eeac87227c7ba56418c9e4f2ab1dc64f2c7558fe10c8aa2ac7b14fc27c4d399a7215d42b88d409a7335a42bc8d3887ab0ccc1ea563b84324ad2b1cc6e30bca1ad2b1bc219155130465fd85751821306e60d85711829557605a841b0929547e3a4951e9ad71adcaae4d3b9ad615c42bc8d3aac6b1adc91e4d6b9a8615d46b55633ac6633242ba8cdcac6715c42bc8cc6ac631cec9f5562f8d620d4ab16d0a31fc958ae16f93c4ab8f018c212555dab8e1d4c348955cac530dc4b1385b70b560ec4a0d8888ac4f0dc47ba95af112616b4b12cf771111588e268962180ca018427f561fa00e49ee0b6927aa56b1af495a561d86e23e52b0dc74127d531763a4868098b7316c2b88c5cac332e542b88b96ac2f1af443e561584322c8a3acc7590dd5579e15b95e6a737193c43e4873a73621ca54cc2191531584e4308824ac2308fc318560f8fce582ab06c3f92551582e34882eaac1315cc2bb8c109a6715cc2bd85771a65581e2b985771ad558160999542ac0714c463456018d5a1ac431553a38d7a4e8aaffc879104921d643a8892abfb075492555fb8c9e57e610c90958bae1b2484a55f785aa1b4434f55f58a62306a93ac6090c0a107493a55f386d23fbaaf8c2b70d1157be32995e0abdb1bec36395c6a193432434455eb842a1812af4c2192b8b57147ba5445a88a3f92aebc3610302575aaf3c1d5076557963698730abc71b4435c863321511bce2a586f2ab971b24ae555e1856e1a12aefc5312b8d577610c95db85aa0baaa96c3612a595236a468706abb31d0434043f3807200941f955d78ad65756352870ea56b4ad438354bd86ba0b7c1c1835487e70fcc1f394bcaba70adc14055d18a62550e9b69542ab9f12c434355cd89be061c2b544e589ca13aaae5c6330dd51a563f287e7108e1c1c34a84f0ab9319349e55541aa8213c2ae3c6bd24794ace95984f29f573eac2fc55c585aa5112ae1c0b70509570637086b4ab7f56047f255bd813e3dcc27c84fb07ce04dc01d55bb81d20e9aadcc68f1fd956de36e86b4ab6b106c9324c218d6e1ae461055b386d65582ad8c7392a9156be1b89560ab5b1adc35e896cab5707241d2480d901a0eca91fc16d247d56a601b80250275498629892610ddd569e09882ecab4b103ca2655a382661bb2ad0c3371bbd567e36783710e2d5676098959b82da0692930c89510864982accc85311761c52acbc7470d0156568898686ab271b843184fe99fd246c27edc36d21423f6c8d85005a1364014850559187e6563e1f38602ab1b08441018604aabf557c45c558b9fd61c5aaa1cfe5112a1f7c421954289db1a742765589a88a1bbaaa8c6fb2aa151c643e8753112a3f44a3886eaab0f4acc27855859fa20bc2ac1c1550a595606a2d8894aaff13249d8557d80760b9cabdc4db0d693f7626492391fba13aaabcc4db02a24a5aabbc6af02a204baabac4db025d55ce2c0947eaae3040c87d556f804a089aab6c7470ba155ae350870ea9f710f4a7d55698a6213ca433c8670ddd559e91f8fe9213122ce4598fe4aacb019424a556388221252ab0d2531ee9557e44b90a0aabb3f44176555b8d6e1aec6065559837e03b2aabc2cb2741555620e8494aaa70854178555190fa225485050198c264062aa7c36d11314ee637d887d112a4ee2aa6c8950dd13ace7628eb30b663b22aa5c4f326d20bc2aa4c6d30e69551e1bc88912a8b42dc38b554389da550634e82ecaa7f1bec363923ca14f429c3774bc78d8e1b2c5e3553d8a622fca522c5310a662912a02c0fd28094f5e29b93d6a5ab1b3c96a50b5836242d2822c1b520891f060da87c0a11b03f4846506981ea41a2a9dc0fd29e14f2e31993caa82b03f4a0a53ef81224fbaa9cc10305814c9e0359326a23703e488d5323893a4c8a980c0fd26014bbe0e892ee915f06ec457522f852e48ba85fc29b217d41e624f9078a0db1bec8364fa381323e8a904c10f2411528e08b94a2a3ef01248fb54a780d6529a9bbc57326ed4fa60db93e8a78b1b0c9e2532b89524caa8d7c0f7235d4c76152931c8ab715c42ad529b86c24a6a8fac0f723e9092e14b824a9f6f04047db4fa581fe3e9245ac1bd116922a601f88a887471adc1d1550f8416543aa70c1cb29c14bee15892faaa6f0dc4444516783a2459a937c57324dd228607888a0aa6b185c4914f938d6e3e4aa8ac73f2a29158e0e5856284f30aac13c547b8e7251ea9e3c73b278d3f8639c8fe09f0b0aa47c255338c2e1d32a98d4031f6d54be0c0856caa5b0604a95c56b0d660d62a94c53d23fd)))) (q (q (ReplayFast.packedGroup 6 0x180c19b97470c06194c36092850c0a0854120974511f64eb419b8413029e1114ba1876d1ebe3a6c7a28f5b1e5e0e840068013001203dc24c828f1e9a41a41ba9010829f4a141fb865312aa35ec0a785a7108e069409887e50245211e26d816d024a5cf429686c5185e551445c923b15d5053e26d8177029e07140d2852d02621f96362971f05e21f743f28f77108e30bc61d87169af704440d1817701d925561718d7b2af123ee4aa88ff1fd223eaba2c4132e895d1e225876d1eb60f8c2238f54ae8b2d1c5948b4516662b0c51081330d921bb2ba1c6c100ea5d069d697378dca136c17186b489eb23dca9584f5248a1d0498a8688985f1c5c617871489eb0d9c33088f704ae094c04e82490ca654ac2ed97370c061814032840b042a09ec27a852f12be5cfa27ac2410816027412484f512065cfe7b9803b026e13ea27ac5db0d8213dc27a81a7034a06fc0b695ab1ef604ac09286b50d8a0cdc18f973d2e7e55145758aaf2b8a2b12b9fcac32ace2bb2b9ecab12ace2b6ab9bc6c106ce4a1447b863f2a56176c13186030c0a09ec10a82490a9a5cdcb9dd72f2e5a54f4b9d8fe9191d5cee5818fe92e7314c4644573780ca108c1ee9315066e1db674d8f451eb63d7c07a847909321db27b8cb4716063dc4a618b329ee3212442387e7113a3dc4561546d9fca51b458157358afa557ab96cd252e5a34326bdd4fd0b4e073c8784c2fab3e0db46178581185935c638d931f1ae216046bd573381721242b98d3b30dca1acc190554586da55141a1572f998232e42988cbcae5b14c468e572b86da0cfa52fc36b14bd31ee031813a98775cac63d8379187530d61b8836d18695cae27994c30af6331ab94c153252d338e671858119d15c9e3f688b88247048409186b4ae4b2cec5108537168d5c7e5048ab715821bb455c498f838a06823b6c45d0eda02a24afc95f137626947f4898ead830cdc1904fe9a1320db47f4496b85ae0b54617495b83e6067a47bc6532a560d9c2ed86c10c92027c258971f0c0618141f38065042a0874330866704824afc4ad84730e1e19fc14288f7015a00ec076817f09be16842b548f792aa23dc19b967a925b4e0485048f7925a23fc47b8967ad82567a4adc36723d24eba4aac96712aa25cc4ad896b06da4c7c45e880f07620764464572382a6074ab90c1270a511f060fd87c0ae3f0d9c3609284acf701c407083a5063d4f4692780ed015a4f42ac7c4df0ad5185630a869eaa570d9c2ed82590c8a59ecac781812a560d5c159872f03a24752ac7d71f0bb6096432286490962563c239571f8bb60964322964f0cfe4ebaaafd55f28a55c761a981790e49165e2cb85cca3a702b41424385870a474ab8dc367015a0b24142571988b21242512cb870a6a2892b8bc6e10c594e1e9c382eaae2b14a48f58522ac8f0864b235713830215bab88c337063d5c3e06b80d5074d5c362e585d30b32493ab85c36125095c2615283a6ae0f0dc41d757058a824a42902c73d24095c0e2c6925eae03152c94846f38db21bcab7fd41b0e2d5bf62be956cadf70d841cd817906a933de1fc8cf68ce30e6433887328e6f166439b52598e7a4964398565d873259741a956f98e920f5ab7bc7491f9e0f6aa19d4330bf15bd637086b529d3178ca7456ed8c9e5bb2b70c6b90c9e5b82b79c83f0f5d5bc6264961f912a224c4278f772c3e1562459c6c711655bbe2bb8b1eadd30d840c096e924bd5bb635c82190ea65bae4378fd105e20bac098869b2d8f5b1c27f56e98b424b12b73c52f2519589e29e928c98b715c462d962719a15b9621e844cac4b1604b128840adc742cc25e56e18432491ab6fc73b0cd21a023b6c8110ed95b7639d8732966f18cc59b5369a6d213c2b6dd65101d95b661fc8cf8ad971d04b655607ac0e356ab6bcb150aea2caab6ac21915555b4e1b092beada315dc2b88d52ad9f05b40d056cd8a7e4a32965d2cb1fd95b2e36b853f1fad2116347888689db14cc09987531fce211427646f98a8a1be2b64c57702665232b63c3f70bf9316e2bb8c5aad8b15dcb0c56c3aa6e5b067f595da8f9b08643e68270ad7f1b3438c56bd8aee15c46a74d038aee15c468156bb8aee15c460256b98216069ab5bcff92d6b4b64176516d80ea45b29b2c18126c95a36099968cad6706840d196b180b604eab57c60300ca0882b56cfe51ef21c5a515c1d914555aae26c95b6ad53136421c83f4ad4f1adca9f56a58e822212b51c4d90d695a86813881e90a3214442294c2ad3f5a149bbc05f03494dae099936b26ed5a761fb94c2ad374eb430156998c0a180c80ac065202a108a962c359258a0d525fbc5790aee2fdab4bc87d116e1c6ab4ac57d24bd5a262ec9688ad2704cc9bb53a78dc24e9ab48c2b1047d5a3e21e8454ad1b0b547f3568b8a6a5812b44c43d29a95a1e16a82fa9a6707641d94d299a6634a2938c6cb24e2530a7e3cfc71fc95a160d081a5020e02ea6a6c0230072108a694cd290af215c46934d299a5215d46a64cf599ea15e46825247a48e1f9c17586970d2248f29a7c4c9269d5a0e20486069a37346c53956818a6214d4536567f8bbe0882aaac0b52aa9346e2998d1a9503356c29b8a80acfb0b5436582f8acf71b04a2e4d698aee15cc6b456799ad213246ac553d97de54f45f556778aee15cc66e40278136009cb3555698aee) (ReplayFast.packedGroup 6 0x2baa4d7c49108ca11ac9bf86c1250a1b1c7f28895108626bc9398f718ca6199c68d924f2df93b662ed90150c09326e13283ae9363176c3018ed92ede26c44dd8419083e3c5c7b88b47155613449b785db13761b04302821524625abc90a86c51fca22543ef8b3b247a300c84c8c9aa47b1adc3288579248e48f437f8bd89ee326c420c8f7099571bf437f8caaae97102c26984feacf3198432255ebabd64262abdc26523613b6676c8b0ca0d30db47f4954f213209240b687dd0c8a15ac7bb871b8ca615f438d4fddaef20cdc1d097849ee3107c8344ed98bb626c476c84190c053b662ed8f710c0538aebae8ed91c66080c7154f71aede49b44d88fdd1ee2107c4498f770bb61b0483486052d5e433432286531a62567c1b693c3158941a6bbf92449fbb240c78b4f71aede2bba78bc41f08160d84a60809f1e2e599476c818106b13cee3228f19849246c278bc09f04be5994b9f8eb509ee5d526b8c6e12af5356e2ed86610c8a3e14b8b4ce383865ab40f94cb3813602741ac4ca98e16069a641cc831ab215e46974c838aee15ec6a049b193625dbc2ed97830c0a180c22c92b708d60854b5783f700ca43343228661190630946b1960720d204cc5484c838ca6356c6418ca906da2baa654cca91ae259e2641cbe719c6320cbaf8cb29ab70d841ac816d164e3f7459844f589ea356c2bd8d429d6b027c75a4e9183a20d52745c70b0d053a062bb8b2884d73a0479d8e9104d63c62740ce8104ca09b47454e819d02099c78b4c2f86e20db45ac4b7b86da0d0257fcb7b0aee2dfa4d8caff2ede176cbc186050c064adc10a96af07ee10742358221219a1a2434282010e16194c4d8836906a63dc41b4926d0d8e346c4498f772e965e2461749b19a623dc22e0c5770b8126be4d794c313615e062bb857919895df606880dd05a15de67ad93c2ab1f05fcac753c389ae4f0ab27d1350ad9316e075977c95ff176cbbc955515fe19fc30290cd0c892bfebbc8adf0bb612541fb849108d62bfc30282151ee12bfebbc8adf2ede176ca3684912c9e316cbc086c10e1e11ac7ec8aff24da1b1c4498f7724e6194cbc58c2ea8db0a84153864495ff5de42ed8aff0cfe1814322955521992bfebbc964f18b62bfca33c46b2f05316e2ed94670cc24c543224affaede2bfcbb7978d28da2bdc2bb8c5aaf1b5dbcb2797810bb65e2e30296af266e5e2637296c0a8db5dbc363964f0bb640dc56f86050c0648c41fb8f7b033e04c4a3657798bb61b04bbc870f0cfe4adc93f577986c25de2bc3c2a104c135c66b888b7109e2c9cabf8b30af07176cbc157859e863a4c1368f1aaf0718149dc94c0a06f039c81b5779aef24912bc0d6ad25ed5dfe8668ed8aa7f1adc328953eaefb036416851af809646bab57c6b1040a5ababbdc1c7024a0552bbcc5db256e5d72bbbc1c91ef548c601a9230aeeb43349dcc0650c053ad61f3803a9d571adc9dc4e2b81d60982711ce2b1d6a388c0ae8eaa9007196c4028802aee74214007886a9db3176c32286490cca38ce1f9847294af14c452b4e2b9c6638ac0b18ed89c67055c0ac8e3295bf5dbc56f577185961a22bb7c74906ca5152bb6c3f108e55dae2ed88f6995335c445b87df109e2b0459c9099276232a23f0c7e105d5556e35e955aaed355b4b3d85d2aecf0abc12057658966110a0bbc17703420704097528f8d9e4a3abb1ccb706d631d2bb0c36d07615d7e7f59098aebb176c93f864904065512badc33d14192b7e2ed8adf0c053d8e7b187131ecd5d3e2ee8602a293576c8a4928eae8b05ec2b54adfae8a102c20c8adf00be0264ba793350bb6034c06a80d92cca5d6423994c0aeb30d840c093c525895d5e09b975582fa59baba9c66124fd31366218c470a623132ba8c8b71172210c44b926d2e3d5d16ba2974faa562b7aba6c04326015d2e57b858115e9552e330868498771b8c7ad86b4986b30d461d5069984a552c6b14adfa0d2098c56f87470d124324863574786da30a256fd06904c6017c360974708324cd406c81090d0a1a24329870b0bb6530430293f9042a088426882051f4e2b7c95681910ad615f49e28b0f15922bbcb618ab295bf098c22c805f09ee5a140b68b0f15be323c660836d11322b0256fc52f0d8a0fdc0508fe5112a224c3ef88311eee1c5c56f836d21322ac2ba4c04100f55d1e83482632e8b017c95c94c0a1cf2b64576836b15fd2b7e56f8ae50ca215e42434adb95b6439c563574389a215a2b9cd739190d5b4666c836d1945581eb689606ae7b0c9409486b4ae4b0744295571f9662530c59356ad81ae03541d2567b8a06142c7d355798dca55ea834d06915355516324866704c153062ed8649219a18127adc2e11eb5521e03980e32cf548ee28985070d6941a6922827b0c0223de47b86449eb70b8c01d4adb86e20de456d4f45856209026bdd68114d214dc6824d318d8e5ab2677cf411ed60cf477f4cb38e2a1c6c3668cb306da33ba68dc6c72981342e03594869883177c302498f931e597a61dcc8306f231024aacd1b1a1523ee0bf856e908f0db47f690b7068513d62bb85791a6100361b386650cc223dc31f825704a60274124952b0bb6098c27a8605262a09ecb528605042a1b04942800d2e4a180c20987e5108e3fa457e8af70a6e283a423cabb148a2ada3f2caeb029f283429b8ae4801b)) (q (ReplayFast.packedGroup 6 0x235636b89aa919b5e4c014801d0dce23542be88cd11a6269437293050a7a0cc409d943e919b235448988cd135a23742c09496935b1b9436289131fca227c40786e72f260384069807300e207647fc81f306623c04a1b8ed4919b1b144898fe5112a1fcc46a857d0d5615ac0b68f0d03b226b435586dd24ee23344774f0d91aa1b147f2889f101e0ec41b4857d20461aac2be92770d8a3f9444f880f07623c34ad7836b13413c36355857d24ee1b944c6836d12ed3b8e16c93ce935315e443e497382060eca46ac6e5122625ccbc990a301a603840f986e700e600a400e83311dc6509c09d86e11e1a076446a89a90a7a3b2e7658f2e9e1b3c342858f0aa14725ccbc988d311660dc44d6c6e5119525ce37397930dca0cc44b9943f292d25ce36e801d005204ec09886c512265e4c7f288950fbe1aa435680e112e626b4bac977093df0d841aa49ad935a23bc4f78fe503b215c48515771a1362682b16c4590c8556b61b488b2a63f1fcc7675019ab92238a767c2d706813b2e30b901883bb03e40ee908900f53afe0b688909d7b1d24bb849eb8aee14c4b16484181f206b40ee87ab210e419403d8005210918564b6898b05aa244c50189d72b5a01d40398029003a23ac09d81331d7a185492f89ea8c2b04cc37d85812d26132475f8ecf0c2a210275ec98b1406038c070807500e6266c1d4909b06f21f7475e8ecb1eee185c98f579386ca1a8493457918dba01d403884d70b3e14b271ac15902ae38d2bc7c07300e21ac435483248d3f1f7c37f82d72b4e1a7abc6c2d906d60be2921c35f24855e2e92482592c5d5e26385867f05115dfe3138f44a82b126ca0a5539852654e2917c1b5245d52c60ab94b0aa9302e42494fa383a23e8aa68c35f29a147de07a91f6a9af1ce4aa44cab8df632aa610c6bd18410fc61f894d6a1870a8c8614f878d7a3e1aa1ac06b286942e614f90b8a98b1ae4a62506180d241827fac1ab1fe9424e0499092a8d301a4a3457698f721d9c03d80070465486e0ae94151f5a051400b800524355d8e0499034aeaf015c7ff539b8d724e6a959c6bb25654d0e35c934285870b2416180ecaeab15d43a956b58e7a5ad2aa4c6d30e620accaa4575380aa0222ba8c59b0ba1494e92986eaa4ab19bc92a574f8b324ffa1c8c2a726310e3e1c8838f01d95cee0f883d6ad6b16442e84ec7ad6a5d82720cec71c820564772571f8b022222b51c059011518c63228f850c615a6604c809f092559b604d809f0add562e0a88324aa7b3d6cabc54c186161ad24adc09b0132034406d895aa8b31acc94a542985ae0db43f054258d561ab40975367815e1242013c3610136027406d80dd23aa009a961c10501753046b368c10a563177420586028fcb1f94663857b19a148563ce87629db3189435a4cf986ca07bc0d34cf58afa173a524c36d14912b7e0e883a492bf15a42b79219039603b247bccf50aee15ec67c476d8dc618ba1f9d665242900363b6800d0832477a006c3f306ce1b0494283f31db2003430482152ede2b7c4af85db049223da56fc3f306ce0034304821d2ede1db49b3821f1ee613fc09b974f007500361f983670d824a14bb783f306ce1db49b3890307e62b7c1b3840b202a107cbb7803b026e06940bf92b1001a1a12958c6c107e60d9c205841f15be405401d8137034a069c0df976f058a536a90ad757007540562ef821d0c093f762ec92b72ea51db61f9976f15be1db4922901506ce3f74142476d87e62b7c1b3976f066e3b6492286c1043e4a1490a82850492153410a82630bb6180c95b842307ba5cec3b6523d837e3dea90ac3f32ede4052834d3150d0d4056139976a99e75d8c6794fddae663dc631f86849e2f00ec0be966a9db354ac1f94e338dca5a8a428c8512afd26be1b6958b21310c4618886b487e71b041f98747135e14bcbb785d303ce4324a6d86889c57199ca3686869ab706642e949b18afa4ac41d849558b1a49723f2c5730aea33121f9c3f3135e14bc3f283f3135e25542978d7b0fcb10648ff43f3935e0fcc5a3965316750fce1f9976f135e14bc4d887e525865cbca9e8d7b09ae176c303821520d2323a3f2c9b12ede3b644d784d10bb60fcc302821515de1f948348ab2936338ac1f9c5db0c060fcc4d78419111f35ec4aa43f3aede2b7c1f9818113610fce2ed8361034606941f986071f7e223a1f9c06329820fcc21194591e2d26c6bb785db0c063b6420f8f172982039471949af8d8226c4b858d5b135d3ceea128e2f285238824d7cadf1ee23f744d78b471ee226c479d84d1135e1b0494283610bb61814b5782150d6a1b147f288950fbe324484c8bf49ee326bc4dd89b10bb62b7c7b8937f0922555423286c10e8e18148648221249e5da27b8c5db2d3126be56f89af1ee23f7620c84949ee326bc56f976f13623cec360928506c23dc47ee8ac1042a13442ed8afd20d22baa7eec5db0d82181c205841f15522b044dc8afd15d60b5c1b68b430d9a3f741d78809100e1fcc7bb901516f53f769b782b71fb940567f6816d0afa53aa7b8c5db0c0626c4360928506c2240c4d78f3b26de176c20f92452eba43342378f710c893cee360928506c238ae2ed8e2b0c0926be2ed860313621b0494285db2ede2b7c1fb8ed9092211ac4d78ac115fa40541b68b432ea25c7c98f88410ca641f479d501586c2) (q (ReplayFast.packedGroup 6 0x18e4a0d887b0ed5606e782815d1dbd3b1e16b8ec6b0330cb4a1e581785be32cac0ad05302e14e6606e80db27320e7aa84c6ad2a11604e72685f31cb1604629f8426b01f133c29d8528b01713dc21357f7a0e610da426c82710995fc604e809b2d8f0d741ab492b92565a94482549f898e1a64b6352898832527c94456ff86be09dc1528359039203b2161c36705855b6e2ed803704b20b9c92491b71f7212c40c38472ac7f027404f91b6ac3f167c8ba561586da5bfcbb056138566191267cccf9181953162a09204a88711943215341896a44ca67cc3f918012a3643694430d3617ea52dc64d2865291e1dd9166889f14742274a438d964d04aed4a41ac7e2cd251ec5fb14771a6c175490d921a1b0c54f490d8d821b0cb0a433b8676243451e85350a6e059c0b2813114761b0c5904a3f830252f251ec16702ca28f4bfb8a3e946f1c3451b81a6947f1b0c35f8b26947b04c451dc6bf14fa07bc67c8a37a26e362219dc33b0d7e287a19dc90d0a5e1b04353870d0d7e1b0c52d8a3b148a290451f84e909c6139c9028a39148e603c363857d0b1a28f4bf88a43214251fca6288952c3e213c51b833b0ab1296e52d8a8c85870b0cb6d4a8d8d86285252dca1114b6243454684e309d214bcc0597f12fe92a36297890d25221afc0f78a7d866e3842531d6130869296e486852f02621b04353870d0d8629f427184e70a622a149028a8d21422254427980f0afa1634a3f8a832c3e156452d816d06da06840f78a62b01f1c242e557e58c9e5f92c06c25925ad602e2eb86c90dd6531444a82e910da17eac04c28f0465601e82588129f373e6c98f5805891610a2915c0f7263e11e49155803837252bac00c10f05115ffe07e90e2affb080cad657fba4aa45429ffc5a327fd5fe604e809f0c915fde35f85330266307253fcd570a6e29fabfac5310a6a2a1abf9c3910d01243629786c1121a5fcc29a8a11143618ccbf88a1cafe714bc48686bf158204cc50f57f18d421a8c21e862b0d4a148c25b8529039e1c2433697f100e204c4386966301d9243636086a30d421c2435f86c30d4a2424591890d164e18cc5818b25087a14a43158523039e12dc33680ed2fe31a240868454a043040c81057ef8dc60ca2bf6c52d0a4e14f4a0057eb8bc21912aecc6632bb15fa67998ee705ea3d42ae9c36b1ede0ebc12495d2afcf1b0c7c757e5843250ca954d2a92a995f8e12a8fb8a343008c8d057d5afaa4a32339c6732a2954f6a9e803a872312dc1c8552f88d654babf0c6dd0b4a1cd2748c1cb1d215f7e26b976cafbb03ecbda41e18b660782bedc06701f60a3489657d98a0e4fb215ec2bd00f1591e363864f2c8d514e2c09452acb704540d6965aa587014c96152718a6249c2bebd2a30a765f5603184f8867f0de416c833eacf31784b3c57d38cc24872be8cf490c263c92640c29b046d30fe6788c8106f230faa99c4a92a65506e078807c909b06bc0808780908b16047bb884d108a1c529d5d41b27555f3e0128088ac6f2cfcb1b8ac093f727ec4a6821912e150aea15816902ba3b92be6c24504820c3c3ad57cb823605c233bc67704b61912be4c36503455f1e9998260af8b12bc2b293f6af87153cbe0c4af27ed43969998fca857b439415e57bf8c261d32bdec3e3094210dabddc03f00f55ee601097b886830b641a057998fb23e92737c095012639baa9cc6012f31408614990212a715ee601b8424a0bb395c7238e491c9e41747285121835a5edc8908142af6f055c72a57b5851a0b02bd9c481294a538cbd8c81b0ee95ebe02b8603044d5eb61b392bea34f04048d357ab84120aa411f57a9aa36015c06b8f9eaf4f597c0e081a0af4b015409d57a3821607cabd0c61128161ef443d8636845748dc21b8013003208aab09d6130cb116ee255849f0b750bf6034806b05f95e7e235856eaf3b0ac4122564586ba15ac2b784af07ce0e14b355433ac8a1a34a195645ac8a1baaa18c0fb286201f2bcdc499097d5e6603282288df31b5c37c55218e8e5482bcbc5e3087e18ba9a3d3471fd95e4e2578472945b5e4c516853114515e565ce8bab0a6628cabc9c5370a6a2e5abb8c58702e21e7442c57598bc218b2b7ccf7309f1573eae786650c850e2e1c583d0add311c42b456c386c60b2cb7c55ad80ca3ad2a4bc59f242d452636791489fa71b3c7e9888880370f84028801aa083070c82050f780ce43da90ac041022e03e40b8921500f551be23b94e2a86f06eca575427894e47229e7c49b23914c7e25090a387c610ba811c117035605c2108c2610422190a7f5c5b10362446a3c2c0410f090ede1e083b70e1d3c360dd814a93ff13a41fd49ad8bb619124d5d31f10112696331864493173cbc17a8f4c91c7181c471491b8ece01ea46ac5e12491234e35983548d8b15dcae845f1a8de22da2dbd5ad0651039636b89130d8a039429b979311a61b7448986c501ca14dc29786a90dca4c142be88ef11960dc4a9b88bd101e23242f885b7076117c61b896c328fe22b410a85f10c0a246a072d7931226235407281d911d518567f5909a81cb5e4c46a86ad01ca038436e8a030c2a15f42d386e52dd2262c4cd953728365d82466c49f03b643ea362d793119a2354a1180e301c2185428586e50dba262c50183a706e20cbc7a646158d8a1b9437086dd260a26e44ff853d0c29) (ReplayFast.packedGroup 6 0x367635f83371b410dde1bb8e1488a30cdc7024377807e09cc1319679266e37dc6fe81fb052a0934880941a805b00b46ce845104fe09dc6ee809500560b34162818d032e371c6d78041022e01d404c80670e121a0425a839100fa48cc899931d1bde1d840d48dbb1bc612743c6879b10d605bc0ac8377028500b613f8de7058a0b3401584511b3a37ac0168de507be011424d82771bba026403386a7031a065c6e38fb91b5e045c03e90450ec6378ca5381c32082376c337910e805b09fc04c86c10d86017c6da8de9017210a4016818d032e0e446e38daf1bde045c0208555036e460c3cf81709bd71c243404dd59b3e12fa6dac05f0d821b0c8f84da388ee4b246cfd493106d367613f8dea88a309fc07e8dea80570b14165802b01f203c46e890b11b3900ae6cf801b0d821b0c16282cb04c600ac6f58e191bae42c41398065217e369c67e943b269900ae6cf801b0596098c6da8da5005637548f68da280571afc1658e090d820194113802b04e6006c16590bf0d821b0c67e842908ea1c3413181a31152114441c8da9a10e0202228cfb7097e36a424b81cb08a147c61f398049c2b0b2c6d24d9f9b3e36d6165827f1b4b1afcad04d9f8596385402283f700361c3424a91f11b4e367c13990bf19fa01ec3b5883f1f6e36a46da84b725923694239856503454b2623b979aa3e3006c16582630d7e56848f6c8a9217f1b0c0b192fd1a3d385635f8e09866e374a6dac6a30c89345614e911488a31b0438682cd2226445c04c935880371afc165833708a2345400d80f901e2374c0cb8da0803700a4017801b2226125c228811d1b7e047c6e581b30126345436095111bbe010c08980350d4e1c3416682c50596098c7048dd302ba36d40d182771f7237ec8ea839f0cde0bcc70a829920c1382624b819703e636842d480a31c1647b43ba401b9a2a1b04a888ddf0086114408e8dbf005200bc01a86a10d4e0b1413180e9003605746e9931d032e0c8c7018da1047e03c40518df50ee20bd484594ec803703a4228811d1b7e047c6e581b30d8254446ef8d1500ce044c01b8021005200bc01a86a5058a36d40e8931d1c1e15ac6e580930d821c3436181a304ee02e46fd842908e607e47028e0900361554c0a4db59b7e1a8435383231c0608fc6fa81f7217d1146014802f0d4e1c3435282cd058a11440bb80ec88a336d468a82cb0d7e0cdc36095111bbe382c07e803700421b0c22884271c0a4cf47084db59a2a0b2c35f83371a3e36d47068e0b01fa019c0898029005e1a8438682cd058a05640b18dbf1ba6049489981c11b96125c9fe85c524b2069413b8dfb23aa42ce8228e0288a33454021849700ee00dc01086c10e121b0c859807b0ed620fc25f847508521142859c4b50d0136d6165833b1a3f1afc19b8db09a3303f48f84d17867636c268ac2cb059a00846884d138f5a52b2688cf9f1a01343e07e8dad2a6236d2684d0b3097d341619b92949a0712ac82c4d018d7e0cdc6c64cfd807200949ae4cfb8c16196267bc0fd00f2438c6f24cbf8cc25d62646d03328d2312e00b842e97db544c538d7ab2cf129265248a4a94d75abc111492b8d6218f4a7348f78b4e593c07648bb86e25d1a432cab115322be2406c65104e11c56333868280671d04453946b006513ce5f7909b191100ce01991df0a5e1d0434086610ca61a2415b90c90afa576435f86d70a7e140c28686f511ee53f4be684f30e821bd434495d90e2a3474b038a75257e0adc1e1880d19851c563a086f50d021984329868910ca22ec68c8d0f0d9a13242b98715116e213c2abc92b0aad22ee3a086810cc2194c3448d03117629c453586cd09921c5445b884f276224ae22c848c91771d0437a82b711761c5436686cf18960cac4068cbe917722dc45d884310d216f40ec892b19765a4c5ed492b87864afa432cd091a0a29a43668d030e2a22ec43485bd03b24afc1e18cb889e72c0c69484f310ca24ac68083f91a4124ae5f683f91256299a5f6cd1119f6347c3668715116e22ec4278869259e55fa495ccf707f233f43668715116e210cb498be890cb5b6468b44f3a59213cc58788650e2923de373892b0a7e00cc7e485a10e821a2429786810cca0adc2be94231f9e284457788f7160e20360ec880d0b7900ce3a086810cca432434494232bb200cc5f681cb0a7e03b4889810928d65384c144beda8d61d0434090c90d120fdc29786610ca60adc2be95d930221b5c84894fd039e14fca8792c910ca2c3c38a84f3160521965f68d1d1a1a3454b038d2329861b444218c4f10ca0cac2de81d919852fb636686cf1a12344c62594c306560ca416f8849197e609464644f3916e210ca618d0f1a0613cc0998beca59329c45348a7514d61b3438a92c9298560463a098270d0100ce00f80332c7e6042c17d82b0d1160b602c8088b0570434046582989225e0c2105827a10211ac31d853f256e1082a87d337248a543c12380230072109aa87c6bf0db21bd4120950f00464702492d63f1249570626795c0b04b203c85d4925813a59e449249d58a8e4a42474c8e90a6a27524f1ccb30d625fe24e4c5372d4d270e4f189c90ae2270a4f1c5750af2278ac11c099013a4712492c92512554eae9d59536b043104ca94581f8e761a02b27c0df01b6027c04d964e99670d7465940278066007c013581d807e))))) (q (q (q (ReplayFast.packedGroup 6 0x345c41c4ed58c2e12a4839908b1da310dc00c94089d93040c14e95329d8b07147314eb3924a399271ec49b1cbd38be308828f1c3200449ec4e19851e01ac9c14d158c22373c68a4e1790c220f2700ce471bff14747314dfda9be39526ebce4b022206bc8e88e569b9f000c008902a9b87025c24c91149b8314747234dbd9c8e4c248844db388ea06a46cb8db31cae06d40dc8e491c8e15940928f7b03da4fac39194e09b6702f406481a91b2e1cbc1db83a50c7e0ce425f8e51240220da6d6cc7f1ca936ae1d68e5694c70a4c307849b14c5364643086589a2f41cc21a4cb185661cbc4954c7f835231fc725913b024e049472481b7036a398c72b83bb260e035cb87839f0b2a59ba63fc1ab2ef63922440c29f093e110c28e85110c16398c7308713037a1974991885d1101297e9438ece868f0d1c1b38fca946f449c296443986ce02b40d343ef8e76495434341dd83ba189c25a92bd08860fbc32441dd83ba07240e881cd0386035406d862700e610e452f831b060e31fc65886af0a0a135c26d8649146e00ec10084b51a2e3e7c09d8f3b1d7238847628ec91d66010c6fe4d1782623e7c0cf93f908ad32c60ee8a5f03a23794313844508920c6c0e6843918fe32c2517ca2f1a1f194453b4cf78c9e19345c94ced8c9a289a658c1dd060e0c4c18d82f3039207340e181a91a2e1ad438696b30226382c6c68dbf1c0a374c07e815d267531fe26797ec879714d429b8d5486df328c2998cae83bb189c1b792bd2d4a077438487490796054c28c85210eb64bea1e5c337079530fe61f8cb506d631ca61ecc7119da0dac6584c31986230f41bc8c7e98630dc41b68c3099e730fc1b8836d186530be28785050d692da66178b5b16d20de45c24c2f985e2d9c1b58b7694cb145428d875a94a329445244a5f8c4e5e72528ca5f14c90f2e31382b1048a4a54105977e83bb0dbc1e581dc949329245284c359e1638bc0b08ed4946f008cbbf47fd986a33ca1e5c627257a0ac48e6853d099e3e5c2d08de5048909ae2d0974483bb0f2c03980db06de0fb431382b1048a054cbbf80231bd20bcc1008035257a5a940d48dc104c6077413597cd1bfe36f4284844508921a2419b813b265a0eac51b426b84c61a9428285151f1a370c81b81d30e1e065413541dd9b82098c03980db06de0fb431382b1048a054cbbf80231bd20bcc1008035257a5a940d487fd0a12111428284490d125f3419b813b265a0eac51b8dab1b72361c0b181dc946f28dc0a58005022a36cc6878d84946f1e5c8328fad107e1eac3b38a3719ee363e07c908299ef375c6d6815919ed28de51b8d8f1f6e36423fec263079601cc06d836f07da189c158824502a65dfc0118de90ffa37947c690370d11370e131932d241609aa3fec2630c4e0ac4122815305e65dfc10081a901aa072c28a97cd1c2e37b46e78dc3052e099419e90dd1c021ff48614dc1879601cc06d836f07da189c158824502a65dfc0118de905e607d46e081cb0a121454be68dff1c2e373c6e18e15a31e092a6e0c07301b60dbc1f68627056209140a9977f004637a495e96a51c2a37040e94e1582f606fc1e5807301b60dbc1f68627056209140a9977f004637a495e85d11b965a9432983372d862a8c5548aab1a3616045504841804603547cf43cb80e6036c1b783ed0c4e0ac412281532efe008c6f492bd2d4a14bc4208de50d4a0f2c3444e098b5e01046fec49d1a310f2e1e583369b83079419b484180e6036c1b783ed0c4e0ac412281532efe008c6f481c50a2a37f4be641dd83ba21040228dc09bfb0cec01a802303520354344801b206e0eac7cf813b1b5a36146d98169211937ee51697949bef148435a4de99eb64a526f2c1531bbb1b942934dcb8e765f826e3cee11c7936766ce8ed108f6397a6cec48108ee397268bc20d2efd344619e825097fb03f4a0192c888a303fc8ae436faefe0834324402b820201a40af85b9098620e441a883b20ca21ac3d6905106de51e200dc2cb0056340435f82cb066e006c68886c10d860b2c6e98db1207e377c68b8e0d1f3a44dc6ce84511c22382c24a85f3090234ac53b813317f9345e68b801b80361b0cbd24db58b423e5a688c02b0596340400d86c32f4a0b2c0ea802b0e1a0b348528d109b4f345c7064d1f8cc21a0267ec6c1226100b624d94f0805700ac35f82cb066d00ae0168277013200ac16682c5059633f40cb8d1f1bf636d46df8da703e606340e18dcb1c060cf48af4da79b8e16a40ac80430e12382c07e8da70b96346498c849b00ea381a6e3c5a902b2010c24b8d191c1536d66fd809900ce01c489981c1092e4ff40c697fb1c16372c8ea80fd022e42ca6d3c5c51b4e1d8403c4da79c1e06ec3c694ae99fb00b4015801b0d860b2c6e980f92d62347c0b1833b1c1a382c03c8cfd0ed61e3441f8da71f6e383a6d3c50d296236fa67ec0f900861d8467e8e0d02d201e267ec8350ec203e403d8fb702ba383c2868dbe86ef06b40a4402d8056010c16582631b3a03c4886941a805700b41658d9d06ee00b470a827319fa1b049ab802b00360b3416282cb04c636d46d3848108a31afc2284da781fa1afc361934d11421dd419b92fd1b4d36d607e86c10d7e1b0c032842908ea4d344508775066e31ec6d3cd1f107e056425f8dbf092e44ca6d0c0f126990dde01683771b4d) (ReplayFast.packedGroup 6 0x3b4979828b055e0a947288e4f1ca607ec8b782330f7a20148dc4e15853a125c25984ad0cba398c72f8e5d01fa370c2c284c29a0703f487b485f838607447258d031cc5165e14c8e67051a394c81591fa889b1134305979c889b02fc2268e532036165c726444d851a10ea11ac613046910eebd58e508057043415182411f3e1b8c72386351c96543c732803d00ae0164c0996491caa0c1c72b8e591cca397c31a8e4b020201a408682a3011a00ac2248e5b09360f7c99d881f20e620549ac83fd1ca2504c6ce402b9cbe392c732892500e6398422685b902be189c21d8a8511ca399c07685cd093e072c0158e488f23043c899445d89320f8422e474f893620e483991c88c6b18d43a78e5a8c6b18d431b91090f2118d6732863700de042c31a8e63038a249425980ed0562443c34246359c8e385431b94171cae399c38981b90c6a39847d0885f1b213e8643086371c2a399c25594171cae1c4c14f865a9c2b18dc25a80512efd36469918e5e8c6f393c31b8e670e9e396c732810b011a44ac2238e4d30265e8231bce4f1cca042c31b874f1cb63644046912b088e604c141c60905051d3e31a918f1cc118d6732810b011a44ac72f84491c9a18d472d46379cca042c31b808d1cbe11243a78e5a8c6f0a9c7278e65124a042c31b8e1507920efc18f93411f41385631b82f300de399449282a702163f641318e5f0e9e396c25a8d91263a4e0c8998e511cae06fc72381fb1c2918de0378e65124a0a9c3c88e470c6e3f641318e5f0e9e396c25a8d91263a4e0c7288e57037e07ec17a8e159c2a39227d0c06f1f42007c1c897308c6b18d48c7915ea82f39541578307282e3e828dad1b50291364625a810b00de02749dd82ad1cae03b4899829b037e391c72482f521ba1e548128d9103ee08c28b7c9250c26184472d916f1ccd36468958e4c9103399c24f81030c160a2c075843d1102391c03481b92b42393c1548e511b224cc2ad0c1b900d20bd4883882120be422c00a8238a20f003c0089106910310fc440550f835a06bc72383191cad40ae04a86271cb601b407780d901aa035c068950f1c3a042c9c18e5f1c96394c24d828d04ca404415f81b10fb6398c41f902b005a3982a87c0ef008601f43b087692a1e1f64729957f851a4432a87ce5f2a1e126c24f8e5b0c4e399aa87ce5f0086182ca8793011cb5543e0878e4b01de019c04a86271cce0a6482c886b1c8e06c46ff54f19cbe126c24e8dff1cb547ee0868e1d021e392c72f80ef01ae47ec727950f29e20902a98d02d21b1543e077810d1c3a397c0878e4b23f6393c06b95311cb6543c1205531821e392c0868e1d1cbe03bc90d550f81de043470e8e5f021e392c8fd8e4f041608340ae81ad00ce365c6178a651cc201e473185b90ec21d9c843878d10ae1eb49ac81490b1251e472b82f30e220eacb8754f19b2e126c24e8e5b14ca398a8fdc09502ba06b414a91fb20b25184179849d093e395472b8e631cce52b61dc9166a94f05748b0c1551c8d42f61468265057a458485e5493a09642fc7bf8f6d1cb6182c21a5483856e03bc0ea81111fbe391c72a830929be5eac7248e4f012606ac035828f1bfe43b624e90eca3c705a4040472d869e158c0e882ab1b2e0ea41cf872d1f6a5f1a3bbc34f0ac601d40e884b325e603bc1558d970eee394c08693151c3a39340ae94831c9e47ec17991e31ca9520ebd5933f0dc60c4ca37c6210d69415672a90551c993f7e0858e4b1cbe04342248e6102be16e489e8a188eef0d3c2b181d11b2e1ddc72e85650a363dec3208fde8eef1ddca1dc5091cc11dde034815f0eed500e3088e64a7b320e441a90652ee54e0e037810d01d94d760d7829110d54d6604a829710414d3672a830d1c9d4ba68ac92e8a67b39541868e46a67710dc971860b0c26399c7278f45259f008c7cf502b835a40aa94ac50d1cc147c63098e648f63042c9818e1d0c0f010c89d4597808648a210dc49f1ccd014601882011c9a430c10480230112399410684470c0e604c141910f1cb201446cb820b185e39440fa91f104c6086c3d887bf0b2e070c0df8e57049639222cbce5f1cc2392c2dc8597166947c610082090046393486180891cca0834223860730260a0c15182d103ba3172141ce511c9a394c14182651549430e6cb820d041630bc1048215021604347298283041239441328e611cbe392c2dc8d9714ca173455148798386536a31bc3c91ca918d61ef849b085e17cc02883df103e2054a378e5d104e1dac41288792276387431a874f0962394c8618636a27703f403e50c38c1e399c3098e4f056201cc413876b20e6249424d806d0206488489d8e1d021603b40d481c310420a4472b4f9da18610da3a7ce55231e39847ce8e59207e39340288635054e0f7c24d806d1b2e0f24a6d81bf038239247238093023610bc40f88150e9e51bc0fc91ed9cba432e31f8e508c6b463c7308f9d1cb20f7c7338a630c1e4b8c7298825207e21e4c0986350dce432c72a518f821610b4297918f089a02328c7c0591f41460e08184c2a2bf39847ce8e58a277025c72e80951ca2298c893c63f1ccd443613282bea2130c3472a5101895210d2861d5ff0c6d1f2614c87c8a17f0c1c72a50b3888e60b2858c095290542967289083a5c23922815c50d1c8d3c2e76a887f0cb13b865318e649a2f)) (q (ReplayFast.packedGroup 6 0x398a1bbc0511c9e0a5486542379cbe39746ce83e11b3e12f20eec81d1cb603a406a97cf08850536305881d1cb6397c0288e4f00d606a4074814d046e110c95e83e51cba025c98690fa829b0144727829b045e395c42081dd029908de7ce823706ee000c3fd4f9d903a396c0288e4f035211147328e591002011473390f71d8b025468ac09723d9207672f881d1c8e071c724809303520144727806b0382392c08081cd1cae0a6c688c1cf21da398a42fc44b1cca45ec72c481d9a2a397c42f8e4b1a22395c0e88e630b66126c080881d0869345602891f11c9d344672f885f1c96126c08080511c9e0a6c8f895a090bf397c24d80511c9e18dc0df81c31c3a392472b80fd1161074e14d8e57108207740e9484183860734725815d1c8d0dde0288e4f06ee398c0408761210e1e3499381d31cad1fee11b80511c9e01ac0d49057012639240e381c90ff5200614e8d1486ef014472781a9039e07440e28e4706ee395a3fdcdbd1cad0dfe31f8e5c86ef541c725424b81fe03ec106ce4b0c6a38720e9c1a9039a07248158e46829b070c0e681c91c962004723405180a2053470e91091081053602880e71b2e053410682371cce395418682450c4a5f620a6c14d00a2070472580f900ce073c73181cd1cae06a403d908703a65eac72893590417127472f41d3a21201420a6c05101ce038406d8d97008601147268e590402090411f86e3062e053497440519c8e074c73380511c3a092c106885f041501460e98e6701aa39940288e5b0c1e0dda028c84103a603a40738051048200ac37186211ca6395473382930c6a392c17981a91b2e0c1c1818e570d6a0eb47d287d10ff60dfc38985151cc50af685f8e568497074c7338e4703523874106820b01f20af4730932503bb3eb43b3808083a7391c06a80e703ba090411f81d32efe182c1798e5b06ee38740ae8e4b1caa06fc0e281c31c924bb47318e5704963c321bbce651f3e015c02c8e5930260f7c72f849b1f39077606a80231f3e38740ee8e4b06ee3b120eece1d1c8e05740ee43778402393402182091ca202540d48e4b0386395c14b8e5f01fa127487b424b8f1e1e5c83b882706ee07d410082091c9a3944125826304ca4cb4729437784825dfc3058e5b094e10d2105ce4b0386395c0e28e63037e3924073820b048208fc0e9860b05e6399c828879510c242e2105ce4b0386395c0df8e49041608248af8e50857b387407c815d1a22399c0e982011c9a010c03d87610f1a0af40d48376a0574bb48424d119c3a057407c81a920b2217c6888003000a010c8308e4d05260a6415e8e5320563942688c15d10be03e40d48d1100f6003c99c4d11841a019c0d480f910be455482b8e49053e072472b484181ce210411f4377a10a072497641d381ce0904732977f1cb608fc179860b035203541bb906b03a6398c25391091a22391a0e9c1cf03a2071472381d31c9541ae7328f9f235a015cb24981314350ddebbf8e5b01ce0904732823f05e6182c06a914f20d6398c0e781c51c8e392c0e983771f3e1e5c02c882729fe3962835d77f1cb6039c11f84a720d6054c723514f839a5c920eece1d03520804726804303ba395c0e181cd0392392c72392ed01f2453a0eec2091ca2082c1b481dd1c9606fc724915f86b65d6a0eec2091ca20a5c1b48e1d04020254726804300ce06a407c905703ba398c73281cf03a6391a0eec4a703ba396a835c1a901ce090411f977f0c160bcc72d8d1182921e5c4138434846f398498481690382392a106ce65046e392c0e09309041a395211bc1691caa3984106d0590ca6039c11b8e4f1a22391c186823f048a083428894d4a0b312a42558e5b0a12398a11bc611053a06a411b8e470382392c07c8d14846f0a740ae8e4b038a070c7318e5705ea08dc3de8805217134460ae8e4b00d2344407e8e5e9a23070c72b829f038a398c38984ab037e392404981a901ce44b43c087ff100a19743058245267e0bcc9178e5090bf0bcc06a80e7047e5eac1008e511c9a025414c8d1110be4b3c70e4d1185e6039c11f820d048a194c07482bd00a253523bdc0131ca210dc305933e857b39940e9c2bd03a6399c70e80f91cae06a407380670ef60bcc80d8e4d00865e7411f97ab00f6189c0fa8e510ec2421c72d829726b21efc2538e6303963444724477b9c3a03e40d4877b1c9a010ca98807a8ef7074c7338e1d01f2463c72d877b0102398c3b081cb0f1a200687a8e48857b074c7338e1d01f2395c0d480e71ca60a441d682bd05e6462c83542bd9c3a395c1d6829101f2546c7268043057a09947288f7f1eda396c305863f245239720e9ce1d01f2395c0d480e722be074c72481cb1cc61c4c82c8e5310023e9417987d52a36421c03c8e4ca0b3387407c81d31c92072c8af8e63095646e4179901b1c9a41648fdd7ab012a39428dcce571cc61c4c255865301f206a483588612172182c3e29337125e4164726480181f20eb4400837ea31f039c313932e8ef703e4253921b1cbd074e8af81a91c3a024c0e98e5b0c1e12a43a841d383aa04f40b681d31b2e29948af8e1d0ef645be24f8e5e8ef7046c04981a901ce1dea8afc0e901aa039c0708e1d017e0a6414f82931ca2395c7298209277607340e48e4b1c8e39240ae902b1c9a010c8aa912b85e608fa815d01b072a4c527d0c075124a) (q (ReplayFast.packedGroup 6 0x3b642908e5708be39541848c7e88bf125c6d68e4f00d604947248093017e42743c08861105e3644733845f095a118222fc1251c92024c05f84971b5a393c0358781105e36442908e571cba399c24b8093017e01ac3c0882f1042421c84e886124fe117c2aa8e630966118672d86170cb1117e24b80370042118422f83e307c211d472d8e59096610947318e5f088e111470e88590101364624b84b5096e12c472d8e631cba15547be47c1a4021ed2290cd910a423b640928e491b5a393c0938129205601ac6cb851f0d6a18f43e045219b223b640928e49012602fc0da8dad1c9e01ac093812920561e044178f9d20a6044c6cb8e6320a239742aa93e9067a394431e86b508c20f8c2908e5aa0a33924035863f0f831f04728502b9b2e40ac73184a70946396c72e90418c7637da815cd970a3a396c81584a11cb940ae31d851f0d693e7676c81251c9206d46d68e4f00d6024c05f94f1225936466c88ed983ba397a6c8ce67024a39240da8dad1c9e01ac04980bf1c2a44b4410885d20e636449958e5a9b23049472481b50a3a14447318e610e26364270ac127024a12ac2548e631f7a396a6d6d1091c2918a631086290d691d466cb82c91cce12a430580931b5a1d42759c035048102fe05f8eb3057a0b8c6cb829f052e399c728863d2af13ace05f828b1c2b00d411f4dd7a7d23972457c8af1c8d0b2630f8ed8817f393c14a8e510536395c164834f006e00bc01480212cca0a7473380351b2e18f405f8e6309b655f428f812e817f393c14a8e51053a399c31f8e5d0536395c164834f1c920ce41478e53005e02fc014931d1c96397c06680c9022616cc2aa93e929221e92164ce4f051e394c028802f051602fc14d8e57005203b414a8e51053a399c01a8d971f9618f41649737073d02fe7278e5f052a39441478e530536395c14e8e67017e0a2c08980511b2e12dc7318dd71c2a0ea482083a505e60b8c72583ab077218f42d9973d063a44847234e15853a399c2588e5d096a396c1f184b71cc60a54728829b1cae03340898339069e39242aa93e90f4a20bc2304dd7853a19e47334513851612742be80511b2e537c184908f1c92044c09384db0a22144c72d86b51bae39742aa931f103e208c3ce885d27d2162c19c87110751375e184828b1bae394c1dc94d30c7637f6af283349baf0a4c14690cb1ccd2166033849d03ba0144730930902d237f472a8e4b1c920c241dd908f0126044c98380d7021e5c3c1cf8e530e220ce4991885910ba1e7489697db27d20a4c72891271cb937060de8c7f0612395a6dac83f230536ae70e85af03ba020424e81dd23dd367e87591829b3b06c487644318c220a7411987bd107e201470a402b8372421c03481dd26b239443b0904b027a003c00b886b05360a447278e530056387499f860b0c4e10c472d402b841200acbd54d1583720574688953103ba01ea688c1b900d207740018009000a010c0a18e4d0f2e419499b88270c1610c472d86271cce320624f829f1041299e21b88a7a0e620e47db484190c6209c72c84c5279e396a188c2e302520c42262c5b903ba08a4731849d03620a0e25e84750eee3e5a114c3ed0b7214bc0ee84572306131424f84751cce18ec7cb82830c7e477c2b08e4d1ca2015c03a8d970a365de47d392fb0452393c13181fb20cd1f5e0ee8e5d1b3a126425e428383aa01d415b8e65124a0a0c6eb884085073994492821500ea0adc22398130fae395c8e8948305051f5e2dc81dd075a3e943eb87ad28f23702420c1d5056e3874088816923a236ac846481d896a01441538eb327051fee14780ff035a07dc11990250a12398c24e93e7216234523bbc54f0b0d18de159806f00a204341dc8eb3074e19bc076423781f205a403d420d853209320e9d469085d05360a683ed07ca39642478d9d14cd053625986351c965d94284851d1cc2391c0a68e4f0c4e399c732892503a6397c0d4c49f0351074e028828b0526074a0d4c1ad00d207742dc93d90985053673281a91cbe12cc31a8e4b00a224940a6828b051e074e9c18e52829b5d94305851d1c8e06b40a68e5703ba42c4bb18e510eee39220d4ce5f0c6a392c28e8e47035a1424bb2860b019a127c733814d1cae46d417991671caa0ef44538332829b0bd4a778c8080a3397c0a6849d1cc6207472d943b00a2393c72f814d093a398c0e88e57039e391c0e28e4b03964bb440e8e5b093239740ee85b902be484c3cb883f098a11d46da414d9cbe07740d4814d041a392c0e98e1d0c6e395c0e681c903a2391c9768e63046e42143cb883f1f6d08de11b8e5f03ba207472d80511c9e06a406a815f1cc21124897982b1c9a503c72946379cbe07740a68237041a392c0288e4f00d606a414d86371a22391a31bc0511c9e397c0ee829b2b410dde0af8e60846f397c0ee80511c9e024c0628e49038e072472395a11cad074e1068e4b1cbe07740288e4f03a6024c001800f1c92071c0e48e471cae0574a81921283a7397c0ee814d00a2393c0d481d32229083672f81dd029a014472781a90c6e06fc0e18e1d1c92395c049829b2229077607e810104190536305881d1cb6397c0288e4f029a387431a8e4b03ba111c2248e651cb2398430885b91cce3b1440e8e5b1cbe0144727806b035208dc1bb912d10d6217441a84bd08ea3e5c2a785a10b0e) (ReplayFast.packedGroup 6 0x4a472380bf022600bc31a844706ee392c72c81ad0b7206a48428e670f2e207441f88631ca613143eb423983ba00dc0a584430252391c03480bf0376127411c8e1d0c6a0ddc72593d91f6d08e60948e47017e044c11c90850cbe40ca11cc14705e604a4723815d1caa392c11c8e4f05ea45f472b4521869e394211cc0350485052e0a382f30252391c05f8113004200d407580d9092e12cc25684b5048e398c72e8e5f1cce393c0dd809703ba0bd472b8e552066052c04493071c3a086e0ae8e4a8297391c1bb85211c39051e0948e47017e044c0a38497096612b47318e5d1cbe06ec04b81dd20bd051e72f80370296110c30581291c8e02fc0ee821b1cc61424730891b1c3a20bc0a393091ca61e547d687a1204a1d9c727807b000e08e248dc635029a057c725482f8436398c2848129028e3eb498487671081086e0ee80370296110c30584db0252391c05f81131b2e06ec24e905f0126441c7248e4f025618a20a5c12902963eb43b3821b1c3a20bc72787a11ca62104984844510b3488472c4841849602023d0c0350f420a8c3e9482f843638740a58fad0ece1e5481280bf100220bc72980c10f41086e0a58797107e00bc31a84470892392c72f8e591cc216e43eb88411ca61e8440e821a905f02fc3e2c7c500f9200690f87c5800e08c20a5c1291c8e052c0dd81ad1cc6392c31a8e1d028f04a472381130a124c240a3414b8252391c089814a8f6b373c83143778c6a11241bb8e4a8f4304a47238069017e044c3da82a50542395c72881b9012a1e8476c88208f271e4c9f147b58252391c05f8113005200bc02880ed270603bc0878e1d1c9605740d6814320c2197e7d680031235117e04a81291c8e02fc089802f006a01440dc845f1ca61ed472782a30cbe443c9c1810f1c3a392c0ae87c520c21f4e8b78e670c4e09023e2c2a30f8300d4895465f88be394c3da8e4f054604a472381b9012a01a405f8035092e12cc25a912d213a398c73387ff10c243cc38982f30cbe182c12347b58252391c17a81fb037202fc08990e088bf117c724812d025600d46cb87b51c9e18a439581291c8e02fc08993e10f1e1e547d690770f6e1d9c9128e4b0c6a3874128800700f91ed60948e4702260bd488e87b91f5a4f8222fc12906d209240b6845f20b9118625984ad1cc6155472e445f812a02fc0948e47037201a4124816d08c244b47d6933110c200d422f8e6719f604a472381b90ea302fc089803520be1cae179824288bf0ac4313845e88c304a401a846125f61296171957488c3399c2558e630c8a1ac47de445f848e0bcc86e435b85ea08c2094c0bf0226365c092812702523924049845f08c20d6c73382a705660ab41588e531cae3944727824b067a01ac2528e5b0a3a398c8208e5d27d2128c82344a588be0d6c73382b11c9e12941568e5103f602fc8f88232894b117c1ad8e670562393c0928e490566395c1568e51067a07ec05f87c086b7117c2528e5305420a8c7288e4f0e561ed41ad860b20dd0d6e39587b508be129472982a31c9e0a8472881fb06b6502472d435b88be129472982a31c9e049472482a51cae0a84728833d024e0d6c3298fbd0f8a398c73287130c2232d2395c1251c92117c2528e53054a395c1508e51067a0a8c72781fb017e4802252c129024e00d46cb84a51c9e1cac72d862902a2090a395c4a51c9e092c3958e1d1caa04947248127025202fc01a830d0ea2090a395c45f01ae4782252c24b08c2117c0928e49012602fc2528e6309561cac70e94030c6a392c035824b213a1f648588e5105563e9472b472b88c214864008e64894b3854125846100d604947248093017e208428e8ed51cb5118622f80d7024a392405f8029005e02f40db81ab036a398c7258e5723a218d41578e671c3a393c28e95331cb5117e0928e490a42396c22f81b71bfd117e017802900a2117c07684a51c964c0c2308e670f22394c24f80ef1b5a393c0928e4901261cac70c44a588c2399c70a84a48e5711847338dad2806393a252c1251c9206ac6d68e4f08c2399ca018dad1c9e02fc017802900a2117c07680ef0a42396c2528e5d0252049c6cb90b11ca219046fb452188c2399c017802900a2117c07680ef1b5a393c0928e49012602fc30b84a90fa6392c0d59237237512962308e67005e00a4028845f01da03bc6d68e4f00d604947248093017e129429087110e56396c30b87d31c9606ac3bf47d381de18d4a998e1c8e57148438884611cce1294017802900a2117c07680ef1b5a393c03581251c92024c09380bf1f7a398c0db882e8a43118473384a5005e00a4028845f01da03bc2908e571b5a393c03581251c92024c09380bf02261cac72d81511f7a0ea47318339036e411c9f4472b88c2399c6d68e4f0c2e2162230c0510a42395c0928129024e365c39584610d6a054449544618e56117c6cb8051024a049c09485211cae118472e802f005203b40778e49017e044c18e83a9074e0ce41d58fcf1ca60b043e9879d27d2147c73144618c7618fc23086b490b300bc014805108be03b40778dad1c9e049472480bf094208ac0d58e4b0c6a1d3470e472b805e00a4028845f01da03bc2908e571b5a393c03581251c92024c0948127017e365c388872b0e5e1ad473181b70c763974251882f8aaa44b442e858a88c31cac18e94e688bf)))) (q (q (ReplayFast.packedGroup 6 0x1f215ec28f049602fc028908721160204400930905530bcc0aa42398496130a0d4ce47037236f20a3c0971cb9030605f805102aa14741798e630e2643cc45a83d90672153c060412d854606a2094d04b263d03067bd8e48817f030472d8e3d1cbe02fc1bf8e4a817f0af47338ec5025a398c76c82391c9e030472d81291c8e01a405f8029005e18d41c88e1d1ca646740a38825104e40943b58801028202020a3c0c11cb600bc01482bd1cce04b473186351c3a04a472380bf00d20aa476c8ec5233a014425b80ed028e392401b931f085e397400c85651b6611ca1bfc2bd1cce3b1476c82391c9e030472d81291c8e01a405f8113004206b490d9033104238740af907306fd0af611c8e4f017e030472d86171e150aa611c8e4f0182396c0948e47017e3b641548e670c2e568472b82a51ca63b8472f42a98472393c0948e47017e044c15982ad1cae39440dc82f5224908e615e860b0252391c03482390546394c12580bf0552394404a82af1cae06e44109073018210d472d42bd84720a8c729824b0252391c1578e5703720aa472880950ea108e60608e5b0252391c08980351d66182c21a88231f5a08fc17993e1057904b601a82391c9e117c157912b0259091e97090970e7e1b6a096c2391c9e117c15781291c8e06ec0608e5b028e3924096812b017e044c01a8d971e1a1e5c4138ed920be025404b80131ca2397421b860b048e190418d86b4894b182c120445f9cae030472d81130252391c22f8f0d0f2e209c83282391c9e06ec03480bf1db2417c9ac877a88bf08e472782f3025203042be81471c9204b401a9499048508e60948e4708be0bd411c8e5688bf030472d845f1cce185c0948e47037602fc0898ed9220e417a11cc2391ca6030472d845f1cce185c252857d00a20bcc72a83b91bfa0e9a252c1291c8e044c15082a51ca2395c17a87931e19117e11c8e530252391c0dd81471c9202fc0898051054e3b64762905f08be0bcc17a8e4b1cae0efc0be839e88bf08e47298ed90252391c0dd80bf022640cc82f815d2f6e0bcc17a8e1d0c6e395a1bfce6110be022a11cc24b0252391c0dd80c11cb602fc0a5d1f10455051e0a382391cce04a472380930182396c05f8029005e01441538ed9029603b49c1810f1c3a392c72f815d093640d20a5c2391cce04a472381b30126030472d8069017e125c25887811cba209c85141479ca6092c0948e47036602fc0498069098a1e04431877920ee051c727814b1caa0bd472b82f308be08e4733816d284a00dc0108029005e01446cb85b51cc60dfc72884a5028e393c0fd81291c8e06cc05f80510e2216241288339073e0eec72585b31cbd0dfe0948e471b2e01440b694250472399c729845f02960bcc0a38e4f05ea395c2da8e63049606cc05f809300d213143c088630ef21e7408986230e22162c2aa837e8c4701441d4863f0672375a2dac02f005200dc01080350e5e32c4abe83a8898b04a472381471c9e052c17a8e5705e6394c22f82391cce05b40608e5b006e0084014802f00a2129c2508e631cba1cbc31f84a587525994a73414b8182396c71e8e530496052a22fc24b0472399c0a38e4f0252391c0608e5b0566395c17a8e3d029508e676c80c11cb612a40a38e4f0c2e04a472381b3012601a405f909d0f0240944138ed0828f00d40a382390496533c729423982da051c11c80350e56052a11cc0c11cb604a401a84a91cce0ac42528246835342fc11f414d8756459a0a5c1291c8e024c0d98113017e417a0a3c0c11cb638f409480c102da051c1588ed91c8e06cc0498069017e44b47d687c121b9051ea1296010c561abc09740c1829a38740a5860b028e0bcc0948e47017e08e472782f51cae395406080bd035a06cc0a08e4b1c920eec9708e5103f608cc82687610101030611c8e4f006e00bc01480210252391c0a382f51cae02fc0a5860b0182117c17980511caa06a472983b9073e599472f81dd216239449709574835304a472381471caa0bd472b814d1c3a052c30580bf0226092c0d483bb1c9605748b497688353052c262861d0c4602fc060860b0252391c0a382f51cae117c1798037004200a4017803500a2365c0d444c5817e092c060814b0c1642c472881291c8e051c17a8e5705e6399c70c84c501260eac84144c584963864160801128fa1f5222fc2a50556394c728824b216108e6060814705e604a47238069006a42acbd5823f1ca63944157824b1cae06e422f933106d61f64bda414d829610f4010808a818304a47238021018238742628e5704720532262c14b028e0bcc0948e4705ea29c4727414d8182387424b814b0252391c0148051029a4bccb3c414d9fbe05341bbce5f093a398a11cc377011503060a5814705e604a47238037004200a4017803500a2365c060930902ba416472a8e4b1cce4bec311861d1c9e0bd472b82b3077606a6abe839e818306a406080808353032c0948e47022645320a5ce5f0296051c17981291c8e02fc014802f0472398c28481a91c3a4c2426280cb035a06e40d98e4b1cae392498e8e530e5a16d4728465f808a07745fe84bf1cba11d49f245b59c3a39840ee8d951b3202043b4876b0fb220fcbee82bf098612fc32885b522b5131611c8e630a1204a40d48e1d261207747238113231106a601b814b0472398c2848e610886) (q (ReplayFast.packedGroup 6 0x30415b80511cca249407686231cca030415b821b1cb6189c342421b8182298c33a8e668183394c0608e6483bb37040dd8e468253117c72540c18452387449280c10c16077472785b5266e3b6472680430436396c3078e6700fa12c43b081291cb9086e1518229048638720eec0c1124a014430886131cce396c153916c8183030449080c100ea01cc038950903ba1b8c19280711c8e038c1148e1d00a2365c10d88c083bb395406081dd00ea01cca2880e300a252b41dc93c7074d07761148e1d00e6393c03a8e5b1db2395c14d8e3d0e9903061158e67124a08a470e8051048e07747279451053a08d488b80ed1ca23b64152906f1cae1ee482687ff10ba1d8404080c11c8e4c240dc82f520b21ed20eec24704562494028910f0882396cb008e5f0452387449280bf1b2e07741328e4d2036080437192e91cb21b6c02288270ed644ea123c925045238741238e4f0b6a0a8c99b8e4d1db2099472d82438486397a154c75b048109961148e1d0086125c17f42478456399c49282291c3a014414e8235222e03b47288ed9054a41bc72b87b9209a1ffc42e8761048e396c254874c848f08a470e808100fa01140608e5926120f942228442846b0a741148e1d092e3b643a68e5b096612b472f8e631cba370c21881b7037a07ec7248e571ca20d3c98a81f71c9908ae49282291c3a01441538e5f01da077424b84b5096212dc72d8e5d1cc643fc04b882520e6209c812876b046a48a40218e4d266e393c33c822a846b249472f82291c3a12c472e84b51cb643fc413876b104a40948398097096e398c24b81dd054e19f41158e4f0c4a08d489d421baa02086a11ac2291c3a02fc6cb8005008a010c72c8e4d2036080497482f3062e22ba115c2291c3a02fc0289327046a020472b82f3294e0e9c1df8e4a845301440378e65124a1dec7338265045608a472982a70cd603b2114ce5f0456099430582291cb61dec7338e65124a01bc028849b05520ac407684b10c6e397441c83e32fed08ae132810d1ca6397c1148e5b0936182c1158e470e5a091a115c10d1ca6397c1148e5b09360994305822b048f345c8c1422b84ca1dec733822b1c9e187c72f810d1ca603bc30582291cb618d47258d970b5216cc7318247051a0a447288e572f5653f418993c2848f06b424d806d048e412c4358013086d091e0d6849b0fa20b040ec9469086908ae1148e5b1cca397c24d810d1ca603bc132860b0c6a392c147822b048d09961148e5b1cca18d472582651c9e184c3c980ef021a394c72f8247051e126c115c72d1e0e08aa3c9c2291cb639941328e4f0c261dec73389250c6a392c03780510552394c15387511cbe03b472e849b096e0f8c5338e628553393c1148e65124a01bc028879301da0aa472f47939cca08a472d86130ef6399c31a8e4b055a0acc7288e570f4241ba282c0591f3d09963bd8e670c6a392c158979d267e3d14997950f1ca2008c7268f9f012a08a472d806d01de04347298e5f051a099424d901084531dec73387930452141472687c11c9e430c7a247c18ef6399c40e8e530f26397c2828e4d0c6a392c3e2883d0fb23e9472b8839211608a406b824b096a01446cb828f03ee443416082311ca20eac17994830c7a5c3c1cf844306965aaa282c77b1cce2074729879300ae1f1441e87d90a0a1f0472347c584521dec733881d1ca61e4c72f824b096a18d472582bf08863f7c7db8e00845339943bd8e67103a394c72f824b124a01bc05f860b0c4e393c14782290faa1f6c845883f046607d40fb8e4d00ae00ec15fc3e507da39649648e5c84531f14728877b1cce207472986271c9e0a3c3058e5f049618d47258505057e391c13187d71c9a1fec73085b904511f5e02b90cc8f8b1dec733881d1ca6189c727828f0c161e4c125906f21161f5488685051c9a391c02b87c19fbe022a3c9c77b1cce12d4732892500de01443c980ec8f43422c3ea8fa48f2718d4725877b1cce0acc72b81af055a394404a881d1ca60ac4727806b0516092c72f8fa50faa1f44845886b223a127417a8e008ef718d43299273034d141631a8e4b017e3e9472b908f1ca9091e147849b0c26460c41c9073211646f2114c2470c6a392c0d6828f00d63994125892500de43b4731891b1fbe111c282849f0932399c72e91d10452395cbcc883c8a0b0a3c0358f98848f18d472581ad051e01ac12580c7048e39840af93d92305091e04b8e5d095a0fb40498e49012a394406386351c9606b4147824b1cca249403780bf1b2e112428492bd1f6614143059757220e568472682f31cae1fec123472b893606b40af872b00263232395c15f0e551d4625882a727051cb631a8e4b0b6616e494a8e628e5706b40e946db893645e231bc6351c96126c25b8e630b66460a154ce5b1c9e0a3c03681dd092e3b8473384b1096e3974731809707c6412405f8051036206ec7258e470c6a387498f8825104e40943b582a90f89188e729824b048208041048e4d22ba3942121c1491cc612740ee8d97266e3934021807d0ed620fc26185af1cc21414be68e54829301442598149054613149e641498a12365c729851d14ca391c98488410ec21e34121824105e60abc0a481b91cad16d602884c5221d162e0ae933c898b544c0878e4b1cbe117e72a82f3061a0c1c7238d151cad0f66021837f81de) (ReplayFast.packedGroup 6 0x1c72682291c3a010c0ee40078012391c06080d30452387405f823f02ba392c981824b0ec20ddc72c80070f7a4094413814b012a025c72897fd1cb9052e1148e1d01820024723815d1c964c0c98480ef27ce398c2848e5b233644ea003c0c10012391c1148e1d047e0574725930304961d841bb8e59000e20d40878e53261203bc11982310c1605040a58e651cb638bc15f84452802399a003c2291c3a001c89d424b825208a470e80091c8e08fc72a815d1c960eec06080ef00ce365c826824710d605040d981bb223a39247318e5104f20d3c8ca96ac848f025404980111ca23924a5d8230847f0304077820b1ca608fc1d58765048508fe1058e530252002472380c101ae08a470e8051047208fc0d981bb035a39247318e4b2606090c3b0876b209a20fc1238e5b1d92399c8b3872f05e60e9488e8520848f03040048e47035a392c98181bb1cc606cc72480d301a208a470e80bf1b2e1454123865f1cb1091e03283e50076146c7d34243818203bc11480811c3908fe1058e530012391c1148d0b1c3908e60048e47018203bc1148e1d012a024c0618e511c9252ec817420b8252002472380c101de08a470e810f1c9606b48178e5505e60ee40a38095012642920a3c0091c8e03040878e4b035a03bc1148e1d00ce5212094c0c101de08a470e80670012391c72b81b9028e208484590650252393c17a835b002a4f82094c1290452387410580431c9a08d610080c10457035c11f420b8012391c72b81b90452387403380c101de051c43587610415051e09480091c8e395c0a38e4f05ea23e20a3d1fb0253395c0a38e4f0252003c00182f30012391c10587610f1a4f82105c2291c3a07761bf80c08253002472381b9018203bc1148e1d00ce21ac3b08e5f0252077442c8e5283bb002472381b90452387406080ef01a6034405f8d971caa0c0c18781751c9a010c87b417584024ba2094c0c1045238740878128828f00247238e570372030407782291c3a51841148e1d01820024723815d1c964c24116831f1cae06e407780bf00a21b9445895a10652392430586b305be3dec0f581470a124ef42a28336828f08a470e80c1001203bc72d9297045615940a34009818203bc1148e1d00ce02fc0288009021e392c0ba904b29e20774a5381690b1639547308e4f0612144472b8e5b035e0a6ca8541dd83ba082c727421b8b6616220eed109001203041148e1d0416393c26286e103b9082e72f820b1cb61444730851d1cc608a46d5420b82ea412c72f849b23e210d20eec1752096030400480d7045238746cb84c50c164fb428c8e5b29e243e20bac0c1001208a470e8d9702ea393c26286e103ba3984283875b215605d49a641dd818208a470e800902ea393c26286e10ec2043c72580ef01a6034405f8d9702d20f648718e4d1cb2406c100831725d105d63b080c10012043c7258e5f01de08a470e91e31cc214442868e5b1cc6126c0d8814b053639542898e568013002472d851d1cc6144473082291c3a394c0ba8e4f018203bc15e88391cbe12742d784c28013394c0ba8e4f051e00243b0904b209a47c411980190865002605f805102aa08a470e8e5302ea393c06080ef01a6034405f8d9705e61b940048e630a2e0f6403e8e4d008a091c7d392e91cb1002614782291c3a0304253814b0362392c981913b1002002490187bc82970304077814a82eb02fc028910902a9030611a8e5b02ea030425981dd1cc503061258e5702ea082c11a8e5b00ea01440608e47036606ec7248e63013647441218e668183397c10582351cb6086c72780c104523874288851d1cc2398c2d782bd107208e2125c175046a099472d41759cbe082c11a8e5b00ea030410d8e4f051e08a470e824b017e014421b8e5102ea3964022837721ee1d8404b8011209a397411884ad05e64bcc72b82f522c105d621b8e51013a397c10582351cb601d4060821b1c9e0a3c1148e1d0496019c02883e502ea208404b8e5d095a4bcc0768e57055a399c440821b1c9e500c4914175886e394404e8e5f046a396c03a80c100a210c40ba844325e603b472b82ad110105d684582291c3a019c060824b0416086c727828f046a396c2568e5d012e1de43ce84b31cc64ca43e882c1075603ac21b8e5100a2117c72b84970e220e9c93582f306720d3c1188e49002a11840ba44978182086c727828f049608a470e8067041608d472d84ad1cba025c3c08805096a196c733445f8182086c727828f049608a470e8067041608d472d84ad1cba025c3c088630966398c99487d1096a399c16083ab0e263e942c48e4b0b524ff221bce5f041608d472d80c10436393c14782291c3a092c0338051012a07ec85893311042182c3e38861210e0ddc72c83e5086250042218e6701d64084128865b07560db48c68e56886308a470e80c10436393c72f908706ee396411a8e5b088a0af21bbc04522750bfe0d68e4a84cb06e40de8e00848f02fc0288155060a3952121cfa11cc9082e72f820b1cc6030410d8e4f051e092c1148e1d0486091c0d48e57046a396c03a849f0932399c72e809f23a1091e1bb82350a12396a121c2351cb614741bb414185e602fc028814122c108d672f80c10436393c14782291c3a092c24d91f10e9908ae033919c8437086c15895e10181086e10d8e5e83bb077472a421b80e6))) (q (ReplayFast.packedGroup 6 0x45ac0064801afe61a223fdc09520851f6e031980a8fb3043c0f947d78a520474b8a47d584be084a177c2d705dd1f4e24f957085530c8c19282af05511f467808edd02ba38da3e2c53f20051f067f982f88f6b1adc85447b18b3e1e8626b92788f271af437d887d115a57b440485b1076116b6a3f85ab0b5a4f5225fc49b097d1e1602583fb2f6202922fcc64f043221b43ef8a3b0bf117562ea868d272a19123bdc1490d5e5e7a0b5c06900ce05aa3b2c36d2d4e49b4459889f0b5a1d923b4c53724d91d9640797608eb73f4c45b88bd0fbe1fcc407909b2ec24f745bd474d8d7a5b22396d38124d91c862bb95de89db15dc35e84ec8d273f3c3a480508cd744fc324465f896e0acc39781d10cd61a4c1b281a70e42197c396809b1f9e1b0c08f97a50221178e2f184948e5b510434947218d260d940d3947728811b6e3a58f8a8d270acc0e8872f0cd60e940c094fd096e0d840d3834f02fa1d1c387812d0d4631ec32495a9092a11ca33ec49b243519e60d681de8cd7068cbe494488cbf1cbc0e882b3096e4744979809b2f92475231bc163242918d635882e305c25a6a315c2d7270d18961c78dcb24a9188e20786088bc7018cad484268b6b2c24a798b028b2f176c2c5d7750c09162633195148a43042c9dd45139912076463b450786d60de466144c59fd6422411b44b582ca469c8149198894b045c3c2405b8346016c0d0449780c242b2230c7530d2617da22fc741201511361b190088877198c21bc6dd2db910ce328864d174510c625893f8883700e413082ad29b90f6623591dc87af17a40a443bd869e158a045c05701150eee12c835f050d0dfe43687df277e17e21bbc6bd1f290d6ebe996791f2e504a1a3c66111a90c6e33391c686270fe4a63430f883613fa17fc6931f050b061b381a0857f178c21f862a857b5fd453f4279813e12bc98b426583963dea125ce4104963a9c0b38e26849705840ad8e20848f3d1432242438e960d9493e423f85960f4a11cc5e71c6508d6a158c348463194c4d6422981fe4042105c11b21ad0826448837902da4a0445941ddabc20eba0d4c2590c9105d618583bd0e420e9a0a5c03b0bd2097c0a4c46b0c91051e01d8f730287101c27f41419ad235446ac412d86c24022094c6b10d520c82060c49d037a21aa05fc2b3263501e65248a5106e20de4529405186ca0f5a015c10123f1002602f8eb4800f00ac17980511c9e00247238007018201e480d8e4d0b2e10ea03cc02b05e6014472782291c3a001c7298293051a02fc7338e511cb63db4226862528263972015c0511c9e002472382291c3a04a4725815d000e0304077802b1ca60a341488e511cae082404080790ec2458c724402b80a2393c00380091c8e03040158e57028239442cb8e4d040204b20a0c02b1cae014472780091c8e08a470e81291c96057406080ef041201e47249155007a010c7268273044100ae0608e5f00a2393c0048e47045238740948e4b02ba001c06680c901de0a7c6888e6700f61d84015945680f310e496f40519caa002472382291c3a04a4725815d018203bc0288e4d00f21dac41f8007052a394414d8e57053a399c72f828f1ca603346cb863d1f6e130c73185a9295a53f418093c280a3001c14d8e57051e394c1dc82951ca20a7473380c10012391c1148e1d0252392c0ae80ef01ae014498a834f1c92198c1d382f3010240b487a4129800e03040878e530522395c1468e510526399c1478e4f019a04a4a498760825303040878e53000e0a4472b828f1c9e1ec482a40bf800e0a4472b828d1ca20a4c733828f1c9e42fc7bf40078012030407782291c3a001c71e8e5b017e0504981849d093e04a47318e671c9e14240d48e55148e395a0a0c229028204440604141817e001c06580091c8e030407782291c3a043c8b78e5f1c96399c24e812902ba398c7278e55295a518472b40bf800e0bcc05f8e4f1cbe12747318e3d1cb6032c0048e47018203bc1148e1d205e142498440bf85e6032c0048e47018203bc1148e1d017e393409493031c960574a088078825338f472d82291c3a127424f8e631cce189c0a440bf8182035c71e8e5b04021f4a003c0071c9e04a40048e470452387405f815d1caa392c1839176817f0024723814305fe050c12187690fb21d8482580091c8e06cc7248129000e393c0a081471ca6052c189831b03ba396c05f8e4d02ea394410492df068e0a220bac0c101de55fa05fc0c12606035c06980d1017e365c10081751cb2129436d41dd8012391c0dd8e63045238746cb81490a2a18a20a5c0c10286090c3b087bf0012391c0d98e490252001c7278141028e394c07780d70452387402881dd1ca2052c82a41dd83d64b820a5c1f92179050e09480071c9e05040048e47018203bc1148e1d00ce415c002804320c2393417982348283002472380c101de035c1148e1d00a2365c04a80930186000c0078e511c9201ec104834f0ec24b7c3c6814308720edc8d540078252002472382291c3a052c3b387ad1caa001c1d583bb1c9606b46c740078452387402880071c9a07dc06080ef01ae04a40a58761209a08c417981410f7e082c72990bd1ca208cc0048e4704724b84a1a81b31c9105060048e47000e39340fb814b0ec241341188e550252030407782291c3a019c0ae81411c9621ac1dd82468297) (q (ReplayFast.packedGroup 6 0xec420989cd101627dc32696eb0e8e496c4a440e3920623fc038806f1302038c29e823481c7240c07180e101a601cc03881f30a8e254417983a712ee262c772497781c603844a882f3074e034c038806f120607cc2a3824b031606640ea88ff00ea01ccc0786ad258a25ec0b08e3b05ea38da4a8c0e101a601c4037890303e6151c125818b033204c40ea88ff00ea26dc4a8898d1d8e25dc96286b30d5a28da4dbd78f2c56521a4c0c07300e201bc014801d027627741258f3b0d8e14bc0ea8fe52b5e227c4c0880f24960c7a4d0c07500e601c4538929692f701c49a48edf06e2268237bc4f718f51bd6a1086f48dab1b5437b46f58df2038c0708fc5074e23fc7e2807500e625ec4dd83710e82412437a86d52fa226da828c7470d0d413e03a806f0a5e1152824c07300e25fa2823d44f0d5e49e2816c25f06b140a603193769b97096494183570d4e1ac416f81d10e1e1c9492443518d6a0d44be342ad8c86192415697c68d2b1a5417686970d3a561a67ec65312cd177e2ef82010c0918961ce8dca886f18941c78436991b11e44504a4194822aea158c367050108ae04d955883a701bc02b820119fa0ac4044822b01a2035c99781d30c4240b41f2953c83a7015c158808901ae4cbc33090288027323400981d29ceb024404b8e749c2f1584257976c8cbb40ac70b849f05261972821c35f06a54106372852928ca1acc71950359ee613fa719ce332a7940ce35a902f89be137401d502d80ae089c2ec97ae8563015c7cf80d7265e0ac4100902d0c3e5eba816d02d20535ea402b8f9f01ae40a4997502d80ae3e7c06b932f0562080431097aea0530804a7b82268563015c10082270562015c0688f9e856340a4158951b0402015c67e806f275a3d1430f9736a053015c67e820100de40b4814824101ba089c3009740a05b0804a86844700ae089c30094d4a057127c2615029a052015c8985029a9ee111c9da50218ba607142e5500b835212c4924500380ba089a65bc6fb0dfe32da7ffc44525793fce2f482570c893fc60b091889fbf0d7c12c82849f7b0274a924fa58126455a7bccf751ef2567a7d0c6fb256908ae11580889f3b5b545614f9980b210a2325c56b0d5e1912290c5210d460edc0e1816d12aa5e8a290c16d00de042c290864b1efa027c05f86449f07358c2998d7e9eff3d6ca60464b9efa070c2b6856f0d5e192c15980bf0e5e593c0f791d49efb037c237856d0ade4744357864a8a43042c037809d0a4211bc2b6856f23a23c5e35786429e1b1ccc1c887349e1717846174f09808203e40b1807a9e0f025414688209dc32b4456b85311599116e22d9119263d26e635686b300ea26e42a085289db71cec9a24e519ca240549d64d4584b226b2316c6ad0d6218b25d7cedb1a8a19445d74edb8c9e19345c84ed98c9e3b563268a9c9da312c49fb49ab82da26aa764c6cd0b023fb23e0c7c107613b1637e86ff17a13ade12483429d67198caf24ea79fe24aba3f8c36b0fe2391a725c1331c9539be35b94709ccf103c8ef4e6591763242731cf5b007617a49e24e6186da395a72fc581187926ae4d583b09cbb0dac16c8f752ac24d4c44a889f02ae06c408a94b10fe6203c8328f6f06820ebc3d58095051a4f7407f94b90afe077a72dc4b108e533d63858809116e0ec467a944a9cb31b2c1b582d926960bb43ee87df0fd241f4404967d06820ec41d7828f1fea046c0af80ff20e2421272bc3b1215e4282728ce510c05395612986469ca71ac4abb4e51a4c6087c3044e4fa02a5a6a726ce4d0f5537a606e8f5b1bd1393683291709bd31b948278de899eb075467a4e4b9e1251ca724c3690645391e1b583409c833adc71a8eda9c7b04cc76648b1916249b23adc36b05b21d6ca9b4e2f83aa3b1a713cec31e0a055c76f4e2185360a5c7904e1d81ca50b230ac6152895386610a954e9c2b1b344d74c3d86da22ca618cc3118793806331961e9bff0de44444c4183563102490c64d1241294e0ec8a528c6f06ac31b4dfd808a1312395c1010e5537de0d690d8805b04040164dd78d8657026e7c3652ca103ee07d808088b7128422d4dc388ee1172226c7490899148603785209b831cec92042bf8dc20afa3a8c09f0ea119de2f286769b7b081ca9c4db381e25eea6d6c03f283536ae37097969b33056ca1b4d978a7a4a4a6cac6dd27fd36460488e6e9b1f133cbeb4189838e06226b4c06f2ead35461b08f1692bf135c4af4d1785c65cf268ac6bd248d1a5635d86949a23193ca9147cd8c9e1f32685c5a92d8933ee2b9934e99630b84b1c4c7f80c23ffa620c0f303bd30d613390de97fb0d841b39786847301c404e8203023a018401d8fcb039a0d2c11c903094ff057c85a4a718d5654123bfc1bd0e261dfa533c139026e53a2532c7470b950abe157824494c715e41fc85312551294ebb090af0ed129461a895c32cc9292612093371881291e3a482cf0d1110ae1b3842a842708ec1094a3b8e96174a2acc4c926ea1564495c1312d9d24862bd960c923710f437084cf0a45235635b9550916b1b0c94248b1a15e5d82457c419276907c62cd85991f9e1cbc92a81f107a108fe1b18749047d22b69e583f72b96225434f88929103606c71d485f8dc214a242cd0e902a921064af846f04d603b2417c36103025a12412c6bf0dae5f7c35a481d8bb6) (ReplayFast.packedGroup 6 0x4a14a6c8a6f0a5e14d45128cf514721f7caee4a6f85b23dd496a8f7911624d4c44a84ab03621fcc4218b7b1cba046ca39977093431b2c6838bf111b629ba439c8790a0e22ec5268c8b190e31dc86189a119123dd42bb889510e62f2cad795ed0d8a07543268131190921ce48988728a4b1534bbd852b0a4a10fc95e50c398ee430c29a8a54a18756bc45990bf83aa5bf2526c879192229346864c378172068a526c6cb17ea29d446dc53511b522ee43c8c4f185230dc45d8c4714a6293245dcc4f185222ec61b874717764a8c29d81310b9615f430a48bb8d8e2eec62188bb11b6293285cc3791eee41f4444857d21720d0285ec581287142e60b694eaa12703fc8494c85a5a63212732d7ab2e2d28ee3a581ef00a122ee6218535149919d60f78a3a8a0f22ec61b88bb0a0e31da256c67527f612b490e48bb9cca0dac45d8c4e9c8b3ba4722815d1e21092e39d86630496370285ac73b21631b0c7c549f78dba27da456c5d70d921adc45650af8e765f9a4fbc73b13ed25261b493d68497252412550ad825e0c3c01d45a38b4603b2786c73f077e3c32855c28d1e410e3e1c69399071d038e07181a4a11f423c55950a988d64d92852c1312119428e1fb9480a11f086454d508da5a6579c215508986ce436a841c1cd0a5940d6bbd97a68e6f1cfc2cd87372e76415239bc2cf0e7e1cda21bcd95086d1cde51b90550e6d007600e90349f7b00747de422b803a08aa820c01d208140ce00e9032a05f00748174e33803a38ca731c01d1cc531fe00e8c7e9e1b00747864e51803a39427bec01d1ef93dfe00e8f7e9bd300746f44e4f803a393a533c01d14cd210600e884083e300740f84801803a2002528c01d14a119ae00e866a8c6b007431a4279803a09e283ac01d24ad41c600e94e8a0d70074b7a4693803a1a4a18dc01d063510de00e8436801300740045063803a56b205fc01d017d051e00e814687df00741f75061803a5bfa161c01d058530ee00e8c3aa0bf007493148f7803a23da82ec01d2df1416600e9674871f00741c75057803a591282ac01d24a90e4600e83909aa300746a8495f803a257a1f9c01d07e53ad600e8eb4a09f0074bbc4385803a0e12824c01d2e7d3d6e00e8f5aa03300749e84fcf803a5bda7e2c01d2cc93e2600e966a9ee7007493a4ee5803a56f2765c01d2759388e00e93ba9c3b007498c4e01803a4bca6e5c01d261d361600e931c993700748894b6b803a48ca538c01d249d298e00e91d0946f00747e740ed803a03b201dc01d0075280e00e8f7293ef198c12c824b0e6127762a1920493af230492449cd803a1cf4b8643d98cc611ac1ec944f04221aa41558dc09377007436f92588b2300749be85910dba49624dcc3af04920adc9d74873a7362daa069c57b07f2034c346868f10e6531a4dbc9212a992686b9c8c8e8bdf17d42f7958893370d9c05c9549034a1164ac246318bc218c24c6c66322a1262e2be924c93031cec7c7801b1db525ee00e873b2e9e56524a4c2ab04222524872497785a204240d1424ba3ba092c4d2496d803a4d546ca8437059e3b6a4a8c63316152526355976d1c2e479a493c35f1b95244e37d890990f22c3a055c01d2f3e061c93c846b069e19ac32391d101561242481c2592c5e06a247fc64106b123c625b913491df1cec70048eb803a40bcb74803a91cf0d8494c414b803a1094bcf81870295232e46086b48a93152490248c1803a44fa43cc663303d092e2f397928463092411840e3a47a069a03ac6fd1f1101ce20384f880e30efc43c406f803a02e421582c5059a4b4c0d2822b08ca5cca00ed423003900a61ef83fa803b01c4481806f00520074071813a80e3240c037947711ce01d41e3807113aa2422038c06f00520074270813a80df230403a806f296a01bc473807500e601c41dc824b11961a9c868424b80de1a84465406f924e240c46088e7122614dc037853d1212244c2bb88c1124e23c409995d080df01d4038806f04960f2471148e780ea238e3a4868891bf19342ac48dd8e960d9483a48db82664e3246cc15d02ae3612465c6db00e923261b09474911b126c21747ef8a9e11ca03ac90300ea1fbc2a289268fdf50bc03a89268deb0dac64d8f6e80eb01d437383368bdb085492245598dfa5d52072c53126a255a2069c64d14c501d648186f501a601d447588db01ca151c8e691ff28be608446c83f72032239a072c0d300ea236c48180e38a7a387203ac07501a62322070c5730ab101d606989030dea23fc07080e5122601d4039807111d6237c2f6857d01c61b1c36586c911de232c473831f2f1e1cbcac940e38aee3f1c7f288951126210c4278f7701c623bcbc888dd0dfa1324a61963507ee11fc2ab88d88bdb15dc35d807500e22684296948f1196131c26b86cb05aa57147ba88dd042a225437e927110fa22341fb85ed11c503862a080e081c701cc03888b32a6e0da407140e180ea01c4475930528ca16542be88ef2936239c82780e081c70c7c46540e180ea01cc7658f5481a7240c038806f0052007406984e101c1034e481807100de00a400e80d301c304ec1258541287d034e06989030a7a511a069c9030dea23fc07080d300e201bc071896d13ae280c29e8235049650ac0f981310332062c763899b0fde26e496247ef8d8625b40398071063e29c41b484f90fde)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe0c96b933f05be52f40e390f083e307c4177892518ba547c1b281ef0cbe4a145318109047907c61778129124a3174164936103e21cdc1e191968593194c3a484ad2a3e3f542be82c8895b13bc5a042ef895a04a475e838d06d2317432984fd07960bbc2da44ad895a317430f8ebd09f9187e3a489250c3d13f609483930a7a47342678c5d0ca61d2449284fd1682286c59a85371a3615f46f286218d1214b63328a3689fb18cc59b84ef0a5a13f44e48a1c895b31743a48925095a187e3378625086e16de51b8dce895b04a475e83cb18ba194c3a4892506ca0bbc5a0926d112a224c3ef8f77095a514c59685b7047a1c3a2dbc26b058e0b3c4af84b101d90bbe27786fb0c662cdc277852d164a2afc5748a1d0aee04cc17745b59a622d02296c6330c9e2a9a291c57b1aa913f63198b370af22c62277c633168912b65208b3718324264656426b89ae09aa1e5c2bd0c660e561e58a1a8727254458442118422191a094c1290dc60e4ca5e817907290e963a4812c872b1d2449284ad0cc228dc341439382521b8cb3c8661197e555c7c243758aee15ec58a43738a7a246a191c6c309a21ad218bc41508ae015427e42c98a5e346a15fc393072a03b211ec7090d1104a6094823b8cc210f419141dd8502400c142412983ba133c36183a50dc608ec3298669161e346c2be81290c4e14b418b82c88253077411d8653074a19a458786e7066e34c41b484cf0dc624946d58321063e04a4a8485111cb908ee53381dd057e1b9c4928337047608f41b996011eb61104267813924e613fc814805f034e08ac087868486e71b9c19b81dd074a1b8c1b9857d1cb222cc2868e4886e7077411d84cf0d861b8c1b983230d86188461743738c52148a11dc6e30c5a187c19281511a4107760ee857d074a08ec32986691a362c3a191c5e129a908ee2db823b057e07742be8d07074a2bbc37186e70a9a0cdc2da8f672dbe2c3c36388b3187a0da41ba837319120c8c16f8c871796295453784ef1909322649281510a3a00ec7aa84a900da11d405a8e9b1ebe024407b90fa8b6f07741d286e328a218b42db8a67adbe2c3a0eec6611a0e1b9c2a681dc90bf006c81b41dda78e341c1d28aef0dce0cdc42f926d1ec6227c40781dc90bf34745fa8a7514de3432336c6af0c4214b230fc6e328a218b428883248b6b108437383370b6a3d4a21fcd8f19110e9629786e71a0e35ec21f8e590cd219b436184cf0c3e0cdc1d2461f8c4e187c42f8153062e4f0c84843a5924a330c0e894fd074a4ab4533962a9cb30afc2678925066e3964771885f0c4239763618e5c9dc708ec15f84cf124a0544bea803a9cb3514431694f4887f341c6bd84cf0d8614bc37189250a4e148c0a8843f1cb2348430e8e5dafaa30ea72cc6e3062e51ba690c4cf124a5c5cbea90709a0f1984acb4cf58e8e57c41d74cc38dc60c8418f851d2a1132f63a38925197132ee29a8a3899732994400929099231b1c2b885811f8d322e2bd968a991310948ff45b78afa14742db4c85950a236c6564c77880600ea277c1331fca56fc9c788950be61a7427749b5abfa26d2624d361096e5452622c6ff2735310e3598f5b185310549324bf182a241025edd09925b242ea5c3c39711911db611d876c96bb12dc1614a6f8aee5812534c137007529862bb968a949b15e42bb8d2a93d71bec80949a186be5e2a26cc4d920d522ee05984249163055cb2d4873827e2c32104c33304111f862b984c926d2426a177c6b71d561d4c9598fd10be60bba3afc53b23fd174e25590108413237412192d103a2547a09fc13f272e174c6bd85d30ebe242456e926d11263ddc1bc8b072e3e2c1444a87f309ae08223afc5d3027e21e44898c4f189230a46218c4d188e49b42bb88950ebe0da49cd8b5d2d860754626926d113a21a43638c47188627ac957857d188a149692e84d70a4a485a3afc879189e313493688950fe6311c459857d0b02311492e816d1d9e2eea2e9c13f1592242456e81ef0e921d7c29785d28ebf4b54376c57d2a3d144e370835a89e711c4321413f90f2141c45d813f0dda144c3af84f3197a298429b876925aa224c2c090b9197513ce279852f251a04c43f08a6d147218542d88ec68fc3294c5f7934b02be3b1a279c2d91eea22c45f89353112a055c52987df09e51d7e45d851305b221e4283813f0dda1b2c3a387e1254614ec5ed81310ebe172a3f0c74705b21f8429792a30262172c2be8fd3275618540af8a388fc31d1c96a88b10afa1f82289c8790a0e22ec09f86ed18ee21cc6448a550a2614dcab0487398ee1b2c3a388730a5e4a8c5e581310b960b543afc2ed0afa1d7c3ee48738e8e22cc2be95af0fc3075492846ed90f232446908cc30dda3474b2995b303b229d2376cc9105b229d437692a317ea04c49a58e5902be08643f046ed85b21b2c9a995b302ae4e3c5fa413f91761b2c43c8507149a21cc4d0813f2e5e32f496a8fe50afa160444a8cbb0fe63b8c92e413f96065a0416c86cb1eea4b547bc88b126a62fc444a84ab0362055c529813f0fe61bb4bb88b7a934321cc43c83a10a0e22ec52686cb134229a465c8bdb11b62982534c2d914de2fac1988a691c0653645c382192bd245240af87e097e30b647ba92d51ef222c49a98895113e12ac3f9880f067e2dec85d828d212529be2d483311c06) (ReplayFast.packedGroup 6 0x9243bd424b8e76198c36e88ef049543fe31980d28497092c39850fd8aee32b287cc57b193d30be37d86b72c5230ba524c11b149143d6326864f171d43c623593671081351e124816d0ef52ec66a38651176135d637d86fd1ae934d62198d34a1db19343278b78a1c723041914ed7881a1252718c57d1c53194c82341cdaef64b140e6835482c305840b4815f1c51058671881611dad38b61a983a71c4b0d4c0e483589ae335c47168e24a1c35e1c74550dfa1be0de41b88c78a1bf30ac1b68c38a1b7060426e84710add436607595baa1af179c20dc41b212534ae1b8972e97332e64326864f17152e665cc86511a5534866908f4c9a1f193c68750d1aff20c6c8304fab8d723eaa865d5450c85420e35686b303a2420a861d7f91c65424e2348648951714d45454f839f062a42838c46f243141ae1e797c89d5b59cc7f24e418a320c9221fc53b0ebe0f9421f4e359642160458f44d9a39e1362142c48b0c820a126b8ce4102c6057475644d98bc235c426c803a9baf17846eb4e2d9c6a38b2732c6611cca59e236ac7450da93d6679781611db93a6668190f701e23a62307c60f0c22184c7ac460f9e52183c79a50618c8a191c04f88c0884f018c213503981e640e269bc041007e001a0f1c0f903c526eebb383248b2b16544dd4629a0be18a243ac8750dd5321e6438d370ae234fa62fc74719712d8e538805a96c321e45fa469996c215dc5b1448987ee12222fbd60318bd11863758895112e21b423044f190da210c2fb869909e1266ea3994c30262266a6aad3db1c6d139e2738d54a0b3608c64d90fd01d90e6e1cd96bd0ae635924e1d36f1385415e2bd8b8ea08303f403d50358af2324a815cbcf0aee2f4a7afc0b91ebd404e1b395a51909400e04693db27825ae27eac5411ec93f1e09c813720bd3ee608e90349f5315347b24f73a89a3ad4b9945a58e76496a2d1c5a50b453d9e08088b08cdb1aa4336413f8dce04fa1c7c389071d034e29880d280df0d9c037439387262c327b1c103205530d60788c3485ff1a2c17f421b893a086a72ec1011cb9078608081e08cfb03e433e490386be240a2cdc73d0b3510262ee84089ceb024c73a414389a6050a2abc5710aad1a7e35e869e9ebf15dc93044618d7211826d1c4991b453d56b36905694a31bec9a343f1806e0fc21a4c34914a11f4e14987d29ea702648304a49836e5dc2420c4d710811c061518a4885ff1c0417f44a582ce1292771c0ff26b900ae0d8802a843706c410d4e9b8d7a57da72ec49b239507860d881e09cb31bfc7d44e4bacd24162724cf51186330c43278b689abf357c2bb8d7898d3317c2bb8c6887375af46aa439987360e646e545478a8e19d24cdc3f713353796a3992af21de33ea6e7c54723fd0dd61ba8b210af22c426d5cc892d225a226c7c70b0501359e0c092c49aaf09fc96d4d3d957614c455b4d219dbe058471d472583921c92679c17d007533962d29174830b0614672856d0d663a42672c1850add30fe6798c3e99ab33942bb8cd48e6f1cbc39b46238c465554b3f916a949b1d1ca90880113a9148e52685231a7931ce6b08535151d31c60948c710c6631ca57dcaf90c662bea68dcd610a6235f2686d5f518152fee370843d0a7a133c3eb962697ef2fdc603857b17f5342e13584d72b1e560a637cc6f0a6231922c9c0d701aa03640f583a90d2507a60f485928cbb040c32e4cf59eea227c4078f792bde5c1a3bfc4ab0efd330e29896a699131b849d445c986ce05f46a881a51f72068405685c907824ff47114c878aea15e46b34c85acae003261ec4cf2dd930be4528f772a6e0dc42d8915a97971b1c38b4bbb86e22c3a597d30b17752c963ee87e91f85060e81781830add08a67ba889f101e3de425595af2e0e06c41144b198d960b540998535271d29be5f1857917b9299e68596190ae62e820e9c1d32831295605884909393017403081a6936b3b2c9da412990f204a24d4d02f0ad116d62da8d3f0af6355a4a8cb051c962b72334c039006e009433443b5876a467a2c9c5930ba1246e36085db2e6d19be0e885a6848f4cfc1234669924a1886765905f0c0504a633481290c42399c49286350dca1b0449285db23be5cdc72786b5082e5e0c86697df09621912334d245025118b61208f45111518a67ad93c48c4b1ac431244098812180a313c60908123dca312d6af0c091886373800d0251166e36f839d0b361cd230fd26d113e203c44a87f306da1cb4abd90ba89fb0e442e54453826213f20e9c1d308a516d62bb85791a5913f64da88c885df100c82441f18c9a26a2094c12903e20bbc2da81e703da13f4b8545b5ae0a0e4a27ec92505930c6c6f541f185de13bc09485b5166a0b2450d81f115f207642568769113a21a495782ef09fa2cb22dac129095a0b240f882ef0c662cdc50e8afb03b21da444e8869255e2cbc27ec8c906d25a5445944ef872e0f0e36f8dc085df0f0c09481f10ca60bbc27784ad298a0e4a277c39309fa1b1c5738af906da1c5c27788bc89fb1b1c3198ae9143a2bec1b68d312c2a14d40ea89d5164913be4078cf485df0f0c0f8812905de198c25643c3ab2e04a40f882ef303e12b2177c2ef14362cd45738a5315f10bbe3198b3715d228745298afa85930b243198b370a6e2872164ca1b0a6e2cd20f8c749124a3174310812903e2)) (q (ReplayFast.packedGroup 6 0x3f3a1d4c3872ff20e1418d944284870d9493486a70e920f4c4f782cf02f21a4a0f4c7491f9a5fe4373859303d2090c1e982c7075209e41c8864287531b9c3a48fcd03d2090c1ea41e98e923f34bfc85930bd607a4111836524d2166467b83a903ca1cdc7078dd31bbe29042d98e0a8e6f1b9c19943d586ca0f52349c7491f9a5fe418d94430d25166684087491f9a5fe42c986e707a616640f2831b288628da2ccc3650dce0f52121c1d1221a0ea20f4d37b03de42041b285eb252255b429782430b321bbc0f488948b33343c2cc87371445090e05c96c30cbe555a0f4c1ef252214bc3a58fcd2ada1b9c71582090afa07bc1b286e70666237412182cf06d207a45d34a59807255ba52bca5714b2327a495d09b12563b3a898d1a12f7200227d5cfab1aa142b6bbd815505ce27ba840cebd1cc93aae7558d489ccb17ac6374e25afca2dba637c22306fd313e63791cd189d11963a483631d890e661fb85fa816f441ca2787f90ca63992058c35f04b20eec05b80b1173202647e28e4b1c4a0e6482a84650c8d25b61af825929a20eec5cc8099016e3f1472590d912d90d2612c8b9906be2684921835723d20d2272ac46b2c9e135c9ef908124f2072c24880b111ee0c6c72a5093ab3e38c4a9b42758e8e1984b3c8687003609d49424b5b84b238b254ccb5b1532290a7fbc5f915613eae12f8e4a978f15f48234b678d8e1b2c5b38bc69b3b193cbf28d9c9d8b11ac38786a50d4615a42b7944f0396295418d4b67afca2d9a6acc6b910fa4d0c76282191ab13df6a299155276102ae23581a912061abc0554f5389a23b56a2792790ca65cd2755cd7d01a63582737c2e50fa9399645e959e92f70b7c732459b8dbe166c331935512f5399692195f329a1372e15b87589b47178461d44618c9a0fe4230468d84925caa230c6b708c21a34345935a9b3b3aac5614cf781ce0aac67b4d6f981e034c6014cbbad4e308a5f5ccbb17d5346e327864d16991746737868b0d2e52220f4c74b22625ad40f485d10d4e0ea42c78dca9a1f1cf4ba847d58bd21f5262fd37f18bd060e010818297371d1ca8c42138bca084a0f4c74b03d12e662f3909280e7134c0394b298ae65bc2565c14321591dfe14f877e958b04046ce4aa787c2368a0c1c0db030501c6152807091d733b44754a9f81b23df21a4c09b069125b60848f5287b70ccc1ed437f92da0dfa524c6c32ccd28ee16a82d71589288e51b93a086ff3af41bf48dd947623741c18332936f15ec32696168ddb3fdca2944f1859644f21bfc37f0dda13c44db81292fca2aaa4dbc4f115850bfe17f8fab0f6913c69cb84f0909b04a48508a23112913c61bf81292142225437d86ed248a13c4b238ed9109913c64db84f10252428444a8bf714471bec9cd44f1825213c24dbc1290d8e2d345a789b70a6a288a376d24516820dfc9cb8129248a1bb21bfc37f129f1784732492189562922278ced90e961bec850889506ca1bb44269647156e2ad4490857b07f213c419d870e909b2a745498a9f0af6585a376cb17164615ec76a46e9954a18cc55345f795562d04bf28ac286ff4e5c1bf452d909a10ba1bfd2450d6e14b41bf84ad07961bec936889506ea3b6443e437f8a5a59cc92286e90bee4c444a7837f148214c469e8b292c8e2a7a1bfc5ff259a343468d90a1112a591c1bf84e917350f4e1b283d28dd314b4b3992450dd222543ef8acb06ea3b545558b412bba2b0a1e9c33307a519d6b798fb68a5b59cc3738b99066607bc12186750a5a0744ab6467584860da433a852f03de0d9492286e9112a1bb45d3c84f108651fc59480e1157235bc2fc8ba686bb0d7451b838507a52e663738b9899db026c04f856c97330ccc12188dd04d65c0c968452d8e962494344852d2b2d253e291894e945f28bc6878cec929f23545a045f797321bac2988895148243d43ef85f72bb6306249cc36728a924de4a7893706da24e28b0d36f09a230ea8afc3612c9526a675a89a885530544154515786d20adca5f51558ca658b2205d63f0c12246c2054fc78bb6192476889ac8c531abc7e384fe8817107c205862881c7008409c80e284270b8410951518d824f0a56cc6c1209d0e2e0f2838a958f2b1c5628aad1fb62b622e4cfc5209200ec27b85c8a29f097c1f9514d821a0a228a4c66313592bb637f8aeca27f0da48d844db89b61b74b9095b6951714c454550c7a8da431a898c74b0e1d44be8c887949db33b648974ed58d8e1bec85087b5112a44bc9cd8ed4a25f2a943288b16a25726b493f826101d64fda893caa30aee2a7a892d14508a9448639184f2971715e42bb8b8a9aaf01746ab4a578a6e295a565cacb15a52c4e58996d6a1ff2be4578caf115ee034c5794a598a6a2962565cacd15a22b2c87f8ad4a23311acbcf856d0d5e1c8ca274b138ae215e45894d598dfa1bfc5b84d0b88d64b022d1cd5907f23502292c6e11a1610f4292439d81da168c1ce97228d570acc56f46a98d521aac8868adea22f1ae48b2473189621cc288ac6fd0dfe31f2889c6af0bce109427f4415882a4a82887c6450c8e179c2394f37a50606441dd4297852e0a5479b4cf7863619125d8ccf71761106e460841b00752b7ead58adf0ad513ce830809d118213cc01d510d85660aac32250e3a6de438a7d5c68d1f5544262eb8618a20f391c6a38f6e8ef7) (q (ReplayFast.packedGroup 6 0x57c76643239d52059477442cd859a1784b15894e859b253c37197d30bd62ff4166847106b50b365fe86e30bc25fe41668c430646144a166cbfd0dc61784bfc97d32cf21b0c37384cf19621ad46d182e302725f5427f913120c60dfc31882532fce0d9c272828919522b1c23782cd045518c637186c30cc259e47c2863121ca1444b884bfd8bc25fe4be98469099e1b0cada8da28e2b1c541018223001a32145fe8eda98c721e400647158d7e1d049f5820304c24c5438a468d98c615dc63645d58d361a342ea4cf79502089a67ac21923b5336635e948c99a7334c29b85351641334e50a85311431334628d85151f4d32f606b80d5073d327e44a8893109e3ddc7be40f581ea3c1a627c49908ee3fea625c34d25d5129e3c6904b094e312ca554c31808a01ecbff80f91e0505860b08e44985f094c1434adb95b6439a0dfc1a7037e0692614c06700da38fa60ecf29094e3cc2314c1290745095612a9660882f105c2028c1d1d95177620986290c050aa636086af0bba0aa2313d0150076087c31342a98dca3d6c154803a983b054459b8de9048106fe0df87d8966f1b9459b4c1b8d7e306a39ac7352899306e39c8f8e980f104c9c44bed881e104c5fb455787ee155a5f5c5db289d091e100824697a7180c30280651c652f0618d868083e31ae40f84bbf87ee4eda5d3cb390aee2c9a5cbc6e32cf23e1465f4b8b9d4e5a4a428d44d2e660fdc22c88508e9b08643a64b778df61bfc5bb4b6796ba2c842b98b2a96bb15c4b774aed8df62bb25adca1307f22852349c693140d2cde171958a95f7054c0e29459252d2ba629e8c2903992b1e09c902909fd2afe6bf85771ac5104620880b5276d105609c8414953356d41f94a8b82a2398a530cc1d0aee3032512ccd90aee33a24bbc2df24851f566a583f91ac51cc65c59057172d1ba616f839724851a4e10c8a088d0f3a0459d4671975a15dc5cf4387acee0e1a337cc1f0aee303a2fbc65324391696c03802889e3095c12144e58166038a177c57b19a50736177905c827f07a40c28367017204fc7ef801b058a47a42d28b5b0d62492209fc5eb027e07a40c2898106ce17ac272801b250a47a47f98bed14463dcc113908900de0924090811d09e213640e644f18dce0cbc1d097e9158d139605c836708560bd654090d4855f253c1c941858bd6061431982af0e8e32f468f8abf0a5e1ba4af48ad4855f061443c894f03d218cc2f58b37095a1ba457d8ad50c9e30bc67a41cd8c6617ac59b84ad15f62ba45298a1c830b07a437385eb030a1d1c9bf832f04460abc1b0970b0d4e1a8c6d28e2b131a07347168dbf2f5637d42728e0305ea2ab410c8a9489cb0d8486c83a71d2241d2157c5eb027e07a40c2898d16ce4dfc3a382af0a5e4a4481086eb03aa07b444a889f0636203c34382b707663fdc54c8b4a855f06140f486e7065e3f520c2c2af0bd6088c37381e9065e19c42788027030a3c74520866f06ba28947d4435d86c2557439b8faa855f07a433884f1004e0d8451182091f565c3c97b954b03d2009c7e283611f5617ac1118185055e13943ea83f306b913962f583690bee22cc8e684e51c6a36745038a9314c22a8a337cf6121b25c3c33792f71ed21a142d980bf1e1d13c62f5813f0dce07a419a86710d26225443684f1151625dc3984a8ba39a0d72278c6e703d20cd433885e10cc213c434290c71dad1cc6398869289e31a4c44a85e10cc2513c2784977874217ac7e483f71ea230fc61894628ce31cec9a2903715160d84b18956b08761a8c8fe89a50ce24b844bb4a8ba5f210ea512ca252fca2faa39bc40708d21232398c1e907423d4465581e90bd630c45b48737214e5f9439844f183d217ac1d08e4909e12a0605a95648e6b02e41b392d30e6a068a511c0b52ac523c612993ae91bb05f41ac474b88d200ea39bd0a7212a50cc60d45938b2606121c3ccd10ae2334a0c2c361070e1abc0c247338d861344854846b2b6a5e7c93c817f1182513c39482ac8e63227c40788950fe61cc42b88bbf17a21bd45f04731913e203c44a87f317c62f0437a8bd28b270d842c995d5070d164e0c0911889e33564272ca672fca0fbeb0496bb180d0af61fc84e52ad1090eac788ea841311a420085e72d5107be5458a8083d307a42788e6503d207bc3738879048608220f4cebd03d218cc1b286e70bd61d24804926904460ccc6ef85f31c0a0fbc7068d1f05790fbe8d6854d088a3634703974d1c1507a61b2939103d10f6e50188ca871f09e4398423fa6be0d9439f956b1f6a1a9c11f8fcd1f2202e496997c9023e164cbbb944f0e5e49e211fc73f06ca0e24b7d965d2cb22d7439941e983d21cfc1b2823f03ca07ac9b9956b1e1a0fba11fc1e90e7e0d9437383db03d208fc167838e8e6b047c63d438f9b2a0e3a11fc365047e07a22c9d56b0e6a072c7bd8565092108fe39f956b1b8107a6840836503d2164c11f83c1077e4ebc2158f8f212e080c24b9222847f07a4373823e8d27428437786eb0d96313a11fc333047d166652c8c7e8b2742040f480b92f920b2cb619097275d0f563a48fcc87a7537432283a984be00ea1c3c46b2e250d763738dfb2fca34f20c2c46b289e54bc0c0818511e107a684086e70e923f34bfc81e9048607940f583330636510c1ae42438e923f34bfc836504860e1c1d480d90666) (ReplayFast.packedGroup 6 0xd9c9c585ff07de0854215846316cd0fbe382943307de5aea2ffcb5d06ce31749c580b90bfe085421584638922118c1358c9a8bff1c14a198d3c87df1bbc7c085fe870f32c405b8207070e04fc512868d14ce164c0a04387996202dc1c3814107de1ec455f43ef8282164c47d8a2506ce2f045304387996202dc10380b90e0a0fbc340838708d64edcbe983f72796339a1f7c20705de0b7c12c83670e0a42241ac8215030250cc1f7468195ca32c405b89810d0117fe3828bbf0bfd1a0617787c90d0226ac60f47c986ce4284730836d112a227c0ea87f3101e30dc65783ae840f31741778cd515fe081c3e48c69195a2dcc60c4caf856e05b475b93ae98d331741cd836703022e1c4648c371abe0da40ea8e5696e731741ca89ab85ae1bbc9c995891356227a3e4c20718ba33541cd8c690b2632b43e48c18840f317466a839b0aee081c634859319421f2460442078aee317457f8cd507360bbc103842b056e2dcc37794bf113e0da440788c9211a3284098939318112dce1ca8afe840f31742bb839b195e2dcc1038203029132be62e839b06ce125c0c0898119652dce62e822695ff35742bb8d7685df0bbc5d34a6791f629843e4c36b0f9123ee6518577195d19c681788fb00750bbe338838705de1a6605c846b092119c609486711a52317409f839a8ce30dd40948c5d130204fc2c98c691abe58a48498cad116e1fcc88340b7816e299c398859307b102de6588d0f14ce1cc42c98b7315fe19c41b68d250afa02dc34c8e290c5102de93c86af016d34966588d0f0d8e299c398859316e62bfc1b68fed116e1fcc69291070d313496094947e9a1f2e742bb8baa99a305fc26f979e996731741b38cd51abe32845e08c08959b2b342bb8ad085df5e041778cc8992f32cc87c8c96996715dc81a44f186ce0a2414080b309e132c635f87410e1e0d9c8934ca9856e3a2a5b9cb6f0aee2dca5f1c6cf06f21c5c45b87f3067e351c4484bdf97be15dc5f14c759eb643a262ec367257e404a621c16d281930ee493952c97fb20747e391de97db09641b09089275e275ea8891e91502275a4dcc6bd22b60ddc38381d5056e1f9c9699553085526ae10a880f214910e61b380ad300210e2158c6bd0dfe1c1c3fc8e59042a0ddc8d882b704920ac23e4c7c90262426c3ee87df20fa20244dc91b08f9302e41b392d3034a07544d545838b061f225e0c36d01722f0440487df0fe6426cace8ece97835d8485d81d5056e30dc215816d1c311a5635d86949777092410a8fe895b7288c7b94ad98bba3212548c6fb2c392a2e2678a8b1bb929ae5dd8ac88da31b443668c74949b352c64c8c011fd23332471c0411a3120962b297928953011c08b809300da12a4149912d0ef2414c3b78171014a153c23a8472825f1abc358812e8cbf3e8c32f4803853e12ac8798713100516de0f580ec87071d2416f8cb3297a0e0c0bc8c5d0cca16dc18d4759a5ae60342cb467f86ca1b0439f870e8c63074470045d3aaf61d6220ec361072e5934b25817d083a097c2e9441d883a18222e9d05f2d0635422b3c7072c1e1ed217cc6cf05f25c9c444436f85aa0dc4b5b4331842a0dfa14ac36d0c6639847ed97e5074651fc3ac80ff03620a642e9427d8252591a123c3691b960772075cd2519820db46474079813e564403c847323be491407580d901d212c47e38bc10d0a09cc3a482d080f301e4342863b0c0a198412380790d121d048cb86850c76180c13e8413190909f613e959100f21a1431f91970c76181430180651c96085433086890e82194c47186310876108c198829515b63d347a18f251e963d447ff844b051e040c7a48e3b09365efa14ad55b1dc21a04367836f0df61c5c7a18f3d1e4a3d2c45b81fb0fbe419c13495db17da21f213ec09f00f21a1431d86050c060194ac88ad880f3564404f86c104fa159c9228079276a17640328c3b20361984b8b40798d82510492293371aae09f42b3863108765384ac8809f0d82563c0c09745262a1bc45358c5b0bb6477ca36864500ca3f649c191e9032619fc8a8832d1e7601e476f8f05035a230c14a480196ea194464c46f1843e087401d467f8bb6027c36086e28a8b34dc03d427d8bb6181433f870b04fa497214ace3b1e9e3cf47928e931e960a5401f849d1d310dbe1bc8a5706de1512340c1ef1f0519fe340867f28a91b8e82781548d0356442ed91df0c8a01947c4931484fb491434090c928aa18ec2d0860300ca09f4257843b013e1b049c18a6b04422094668967b08aa0032318c7470d0218ec21d84b10c064fdc3188b9b256d18c63a3868109624324344809f0c62043c400822b29d518c604f8a4d2ada00cc006454595220de452e44e58d6a3e9c0959062810303e4040435b95fa2bac1b68b46864701b404b84a11041022e08e915918fd0146028808b1e9a059476186f92781022e02883231e9644dc045810d2f0a3a4c78d91ad1e8e483c2408771102e0d6c9e084491ea23d241ef94e286b701448d68f4706463d2c89b808b021a5e140ea8e931c4e1444a658f488647014489b8e9301163c6c0468f9f00b201547a38ec302ca3d342248f4b1ea23d241ef97b28117014437c808a80a30144378982f0a8a01468008050833f069c0d1811f2f49014689b81d5033e4794196874500a1067e0ea83232ef6067a191c32302ae)))) (q (q (ReplayFast.packedGroup 6 0x35a435a860110f2470421287db0a762b2cb6685a7030e21ca323c5b51d0a3cb410d8f29093638dc3238224897f3cb4077874f097d0fbe7918f1307de43048fb46478b6a38dc74286470d0f421c6d6464788ea03ec2da8e851e5a11e479584811e4e0f9c4128ef11c2e034406c80d704363ca43238f011c3a3c8c24d806d1bea142c28686b51dba18ec0d993ef1e69191e71b85231e5918767788607af8a3caa2dacf2d01f6086c79481051c6e041c78085238a1a19f476e44e7820a38dc79480ef008a01ec3b08f2d0507412c9e7421b8a1203ee79680d901aa035c798849d01f616cc780810b16d638dc742821b044b3cb407792f51b59086e07d80191e52035406b80d91e5a3cc42d98f0116d63a142d78f2f1bea11e42408f2b1e4e3c2c7ff401981aa035c06c8f2d1e6216cc7808b6b1d0a043c10d8f2b044a0064342422584363cac06a80d701b23cb42d98f0116d63a14048810b1c6e019c0878f23093a08941338f210c7e3cd414987d320f216148c8883c844b035406b80d91e5a16cc7808b6b1d0a042c71b849d01de3424450421b9e5a16cc78080d501ae03645b58e85093a0f8c796847901de375207dcf3101f63ca41128e8505063c0408580f50cde3caa07ac10b1c6e043c791821b1e5a12740778019097a20dc3b785b5114100660878f23021602440368f2d093a03bc06c80d501a237d423a84810c7e18ec7938f2107ce4fdc14680190f8641dc3e390870ef24f9c1f781b71dba019477881250dc50066133828d00da093497281f500323c4c83194c901ea06dc0dd8ef1024a3b72141c09100da3cb4562821b1e5a127411c8e37021a3c8c1468f210b9a20e483984e6847306c4796849d01de036411c883910b612f423a847909023cac793877727ed08e601f807703aa3cb483990871b6608dc3e881631e5e3aec08e93cf0dee3c9a10dcf3504723c8c0878f0100da3cb41418fb7107220d418e88570cae086a18ed07322010a0e7808091158a3cb211cc09100da3cb424e80ef01b203546fa82931ec62b1441c8837106a3c04843876f10d603047d2810b07de06ec7928ef11c6e19bc76e803f1e560494052847509020554793831d2fbe3e9c831422581f63ca479882391e56041471b8f2d1e620a0c1128f268507313c41b882b1b85089679583e3020e3c040d881091e4601b4796849d01de089479094c91e0d089602f8f2b020a3cb414183ef04f65e0c11243ef9c6e181c789428387c63cb424e93a484733cb424e80ef0986041c780806d1e5a127441c883520e60a0c913802a81f73cc432380fb1e5608e4742828382120a0a11ccf310c8e03ec79582391c6e0434141c2831e4508e607d8f2b05063c8c087823885070a4c14685231e6908e607d8f2b01923cb424e80ef04721d843b58857107e0a0a11ccf01007e01dc11c40fb9e5a12743468839106e421c3b780fb1e460424087810d1d0a3c0471b803f047336cc11b868681f73cb46fa829105260a347928f351e4203ec742847923ee3c4c10191af1e4e01946d68e37021608e41f78f008473036406883e5088e00ec2218fb30c3a048a07dcf211e5a37d408281071c6e3c0407d86071e121f447898ebb04f608e2346cf2d01de12f423c8e850212460c79146479e5a3cc424e807d1d0a041408385cd1c6e3c0479680ef0c8e05a4343c7d10d031444797464780ce20e441a90870056000c03d45cd9e5a03bc261407d9e5a3cc424e80ef012201f476e80690376191a03ecf2d1e62127407780d901ae03442e68f0102161e4471b8f23007e367c03e466f9c6e00fc796849d08f250122e6cf3103620244796849d01de1734323c86b019e20d42a784bd08ea11e432345cd83aa019c71b866f08921734488466f936614442e646479f2e3caa311c51d1e5117fe6d085b584ce148e31f8f2089cf4c7c231c63f1e5510ae28687d087df529475d43d59e0238dc3e8816320623aea1cdc5df2d210dd665e8e00866320d4a9d41419b6e1c3a05bc37516ce1ec41ba80b705e60cc41b0859307aa0e6c09f92bf02810f561ba833106c20e1e95f881c86632d9c05b837506621a1c235837917c6194c82386470afa092444490b7067d02de566887916ce593c1ea86d906ea4afc35f80b704c6164c23583ef070e17a431e90e087df334423581490cd61abc208803324f10f561ea8129174d0f561ba80b704c60fbc1ea85b487df188c00643d586ea164c1f78375016e164c1ea842b11f628942918a61043222646a38fe888570dd405b859321425f94449902b08c63ddc1b6944b1c622f2a1f7c3d5016e33542158aff07de0db480285ad09ce187a2dac0b7157e357cbf2866e8a470f5447d836d144913d638793b7014206543bd8d1088c72f7c1eac3d508c602dcbb7852303d204a4bf28bf687ab0f545b3446396ce0d949b88c8307ab1d247c6966d07aa1d2471590f086632b942bb8ae0816f2d9c05b8331224e118cb27846488c708fc7da935f03d607943519055289d10ae87e8ca087df30642bb8c08870f135c1564331816e1cc4bd68c83085604a41c388950fbe0fbc64b8bf706624262215c1e92ede148a1f7cd29147e07a4a958522816f02dc1ba43879a52320c37590a10dde1b2427a85b50a5e53ec44742ef834a092491f42078302096461d40b799622e9c1c38cb1016e081c05c8c5d05de) (ReplayFast.packedGroup 6 0x1dbc281400380263c9c0218f2d1c6e032c794849b019a049c28691eb1e5e0c54a668f2500063a12066c0131e4e3cb471b80cb1e52036406a80d70fa22dac7428481097d032e284851d1eb1004e7968013019a032c24d8f290a1214747978edd02420c7c0f18e371eb205120f1cf2507ca010c068810d0216016422383d11f8a5d948068506828b010c35886ad0d6603bc06c80d501ae03446fa8e37028a3c045b58e1d1d0a3c8c01f8ff12862046c13182671de205361a88f20828b38dc79685b903c602060408e3682433cb4009849b1e52147476e85091e5e127c79a8f3301de0f7471b8f590662022c780879720ca16e442587ab0a7251e4094814c8027010c79680d5044a051479785090a1a3ca476e8121002638dc07d94151e023eb42e291711de20d3462581eb0b3e338a009c1211e52010c07780d501ae04340858f231e0206b40098293051a3cd4790872f041e0d2c1308ebd24d504868d680431c6e056475d81210ded051611280430a5e0f7471b814502d23d640b38f01062a450475d43dd8a5e010c35686b31e5a0344086810b00b23c8c78085b907ba14a41f284471f8a3d6cbb2901d0c161c44397865d1e690f7602186ad0d660c54093851d2e29051611280431e5a035471b83311e02051476e83150a3a3ca4a0a87ad234e06ac778834d27ea312a0a2cf2d06623c040458797107e54ea045c3311e0206b40218f2d01de37dc0a2917105e6001477892ef0756022a198c04301b2035406b8b6b1d0a36cc3b0878d06623b748b88ef1069a312c0f5859f2b550cc60218315024e47aa112c0430d621ab43598f2d01b2035c0688df51e4a000c74282251e02042c70e8e371e460a441988f2f08b606d40dc8ef11dba147479484831b661d84825888d263e0f74795882509ca11d41f7448382ce062c75d445b9c6e00fc04880ef21ed0cc679280d101b2035c1128f011c3a3c8c14880031d0a042c71b803f012203bc2868edd037243da112cf2503aa089471b810d00b20f4419891ad1e5d0cc61128e37021a3c8c1d68291035e000c742809100863cb406a80d10b720cc40b2815f1d763b7428e90311e523d6c03683dd0a590cc604888d1207108960d780031d0a3cb401f80fb1e5e16e410dc23703c71d9c3d6911a80073cb407781050212041c71b8f231e020eb40d780fb1e5e022c001833081f714242918f28811716e40b4910b046d010e79680fb008637d424f849b09323cd47948f2b0a2a146c9e94043844a3a1410d8f2f08b638dc0838f0102d23cb42dc8d1903c63c9c1128e85020e3c0422d8e3701f63cb40688df5000a01040218ebb1e26120c794867d1dba147c28b808a8907089474281071e02116c71b821b1e5e03ec077851d1dba06b47f8433180ce3b8c19841e384363cbc22d8e37044a3a140838f0102d23cb42dc81091e4603ec2738c310ece1dac3d6883f1ec63cd42e680cb03c60eac1d68f250e5e53d4b87422588b638dc10d8f2f01f63cb41128f2709063d64a66862289070894793848301a2036407d80d709523c0470e8f2308b638dc7968db31b421d843b58267102220fc79091531e6a18fc6e18f2a844b120c06880d901f6035c2548f011c3a3c8c22d8e371e5a12146d98da10ed6099c41f8f2122a63cd431f822509323caa242c48301a2036407d80d709523c0470e845b1c6e086c7978f2d1bea3d640b38ebb023a147c28b915918fe0fba241c0d101b203ec06b84a91e023874791845b1c6e0244033857d1e5a03bc6f9847508f2120c24284811e563c9c1f397c1104a3bc43428f35093e0a4c32f8db30ec220a4435865b0cb206d4b5f465f88b638dc10d8f2f01a237d47ac81671d76018c32f811d11811a1623a80fb1e5a11e479584811e4e0f9c4128ef12f82385c06880d901ae12a47808e1d1e46116c71b8df50c7e18ec79086b5051a099c3948607049e1a1c3e1465f81aa0344031811d0dc5181e6fa8339067a3c941db86aa8953116c71b803f04363cbc07d8f2d0b7208dc0b487630ece1dbc3d68c411de2197c79384a908ea11e4303465f88b638dc10d8f2f007e08dc3b1876f0b6b46bc796445b820a3a1479685b51e4e120422d8f2904363cbc0858f010b7203ec07791af0ee61dd43d6883f097a032c8d3815f0c8f147476e45b588b63ca408680fb1bea0f9422397650a2a481c342445b820a3a140858f0104363cbc07d8f2d01a237d422d8f2700b216d423a84791e560f9c70b97c1104a153c77881ab0c8e05c4089811b1196147c76e46478f4a20fc01645b59e5a126c0858f0104363cbc72e8839106e41cc3b7919b0a07041474284a981de029222dc10b1e0204147428f2d09021d3c72e421b81f6086c79485b51d0a191c2548f27021a1a140368f2d093612042818f2501de116ca7e85a90e9e12f2281c10b1e02043479180911e5a03bc14881af21f5116e7968481093601b42a785031de2159422d8f2a8a07012c796848102163c040868f2320b60a4432f8f248953191c0858f01021a3c8c2da8e8501223cb410d8f29093601b407d80ef01b20164225850308ea11e479583e72f822094211854f1de213dc0d58ebb204612a48298f35225a18fc85545038c8e043479185b51d0a3cb410d8f29093603bc2818f131a1247da281c64701f6036406a80d11bea112c02c850b0a1a140cb3d9159064a)) (q (ReplayFast.packedGroup 6 0x3aec03e8e3702ce3cbc0cd8df5230101f689b800280e33ca498f84351e5610c43074019800644dc00180131e0200640cb8eba803338dc0ac81670d023b72001cdf500323c9c0018edd00e203a40668e371eb2056475d84f700fa0f9422284271f66110c2ec81230ded01f674280131e0201c40e28f31019a000c76e8e3702b23aec0e18f2500fa01a407b80911bea3ccc077819923d1033600c8f2701970004282407180063b7403e80191e4e3a140098f0100e203347978f5902b638dc75d80871e66111c07a8f25054a0efc1d380cb0fb103d67948925008601a407b8091037203d479883911e6a183c18e8c8081eb3ca407b80910b5e03bc3a88f2b08f23e6a077cf350c1e1dfa066c0191e4e01f40018edd00263c046fa91ad1c6e056475d80cd241a1f62066c07d00263c041e78df51f1501c60098f011bea01c418f40cb939a02a64928f328007004c78081c100323c9c00080a902aa40c40108ebb0006144479781671c6e0326223808880073a140098f01038202a48188ebb008e01f40aa802f008603dc794806d000648ac795400380263c040e090311d76011cbbd8ef102aa044c01a800101923c940da90451e420a848568002819307040aa802f054a0efc6c2920921b21b7439e838e815301f40098f011bea01c479989251d0a0064793807d01523aec0238b3700263c040e0885905c203241f2851118ea3cbc02c81671c6d0326799892500023ca49158f2b1d6a016471b93010c1e0a9c2589132814738dc01f83e7014502a600c8f2700c62cdc03e8e8500263c046fa8f33124a04a4054803907ce3cac03b8c7b08f2228c0e6840719fd02a6031807118e9029e1f880a387ca3cac9158f288117027c0318df5119502069ab859880fb3a1400080191e4e141471b803f1e4601f478987bb218244ea03ece850002006479385051c6e00fc79180f700ca36b43b1876f186a028c7908263219901de08e86f680ab03dc68480a480333a1424083f700263c046fa801900ee036c06e807100aa536a03bc0131e02010c24080f71a1246ba02acf250136027404f97f11de23c84247833d1325006600c8e371e463a1434384810ee220b441c88a120f2099c79a8f210c7e117479540199d0a01dc02b80551e263aec79985f300321204025807d01023ca440b844907fe13a479740818ee246ba03ec48100960f7c1fe82831025010e24f849d1e6a0e4479840138002004c71b80431dba055c89c8eba80ef00047cf404989021e12021c0131c6e01240218f2c8093004c71b80011e5e05940428eba808714448d6850d1e523c9c79888a7279d00ae89b8e8480330004046401383aa01dc0b487d11e5e144403b81d502d23cbc2158c1d1e52058c75d87d1023a03e437b8f27008a448c8e440038122098431f82631e6a028c14f87b28003000474281091e46000c79880131e023cb42d9849d003236d43d7401980023a1404081091e4604140018f3100263c040d88f2d0b66010c07780d503c2077c1d68f25062a0f52000c0031e62004c7808f2d0b6612740778091003212f441b883510761dbc3d681e1014a0004024803f00563c4c71b903f1e460ae405440199e5a1204793807d1e5a036423a847927ee3caa009c0031e62010c06c80d501ae2dac0878e851e46022c75d80190f3e029c131826700263c8477881b7041e098408b9186814f00643b880d501ae03645b58e85021638dc01f807d1e5a03bc9078c8d014e3c9c795847527ed00660458ebb01aa035c06c8b6b1d0a042c71b80031e6241cc8438db302b2059c76e8f2f0a223ca400c931f01e9022e0018f3103163bc40db80430116081406a80d701b22dac7428091021638dc01f810f1e463cb40018f31093a36b474c876305220a4c146876f1e4a3cd4790834b04c218fc1318c8d1e55022e06a80d701b22dac7428091021638dc01f810f1e463cb40018f31093a3c4c6d68e9904da1d8c149828d0ede3cd47908c8d08c501f62a78f2d00063cc40668e8501163c040858e3700fa16bc00c8f2f1e5203242888edd020e5f2c0658ef0820f1a1c3cf40cb821e3c8c0858e370026062c45481591d75032600180191e523cc479685af1e5e06ec2888edc80fb022c780810b019a3a140018f310196032403e866f1e5203d607a8f2a819703bc79680031e6212742c3885d1076130a045c0cd1d0a3cb40018f31093a010c07780d503aa16cc0d881071e4a032c76e81271e4e161c42d886320ca1ebca5881df1d761f440af808b1e5d049e24096e3235d041e0018f3103623cb42d981d5019a3a14077810703be07841d68f23021a38dc3e88feb1e5e144411c8f28820f000c79886751e59033679680031e62127402180d50212041c7918f010b6606c404080cb1e4a0eb40f087a710ae161a065c127062a0552040cf2d00063cc40838f010b6604140778edd0fa219e43d590870101022e22593c08027010c35886ad0d66035c6fa826304ce0532001cf2d00263c9c00180cb1c6e5ffc3b0876720961e343d693cf1e52142428e8f2f1dba022c8b88f251de2600c0dc8ebb019a04860c58f00819b16e488d40cb8006004c7938f2d01de041408580cb1d0a3c0479485090a3a3cbc76e85b90b6a1dcc3d686788007000c0858f0101963ca4284851d1e5e057c76e40cb80263c9c0828e8500963cb424093cf103e) (q (ReplayFast.packedGroup 6 0x14447988edd037652bc7d687671b6646b471b40a99e5a03040548e36818303dc794849b000a3aec02383e70006505403d878920a61d843b1876b20961dbc41f842f002e03bc76e850d1e6203cc78080c11de206dca5193f3014a22a40b784e10a9e11d413183391a9a1084768912a81e716cc03140c187ce3ca407b8003000a3aec023807b0ed620fc24d8761209610bc00b80ef1dba071c2868f3100da024404f800101e612c407680bf817e0a2c0608f2481e73ca424d8003000a3aec02380f700f61d8482584350c1e3cca077c003282a3eb424d917129563bc479891051049032694692b881530004c16404b800a3aec08b87610ec61e6c3b78171000206dc0da8f311e4a12bc7118d850095029ea1396a12331028ea1b8edc80ef11d423c842300be3a12022c003039e071476e86791e01010ebff90eb189d004e0228236800b004c7428005033a37d4942403fa16638da009c0050b52010c79380131c6e00fc7808f2d00c703c40018db301ea1d9c6898f3080973c8461a8f22807f004c71b803f00863c9c03180050006062c778804b1dba04748a089551e5a028c014847508f24b74795809f2f822a2c09d404b823606cc001914b1c6e000c3b08db28027004c796800500863c9c02580010b52000c03b8f29093601f40428edc80fb06b433c80fb0f4d01de03180c8809703dc7964043808603c407980131c6d010e00080431dba012c00191f51e59012e0428e368087012c001807710461dcc02180a51e5211d423d8f2b1f2e153c03e8ef1010f06cc105407d800a37d40c9928480ef00142d480031f5a1eb48b8867902423bc2021d3cf1e5900a66d980f123e50016014807d1e4e018c0a280a91dba01dc7978043010e3cb400285b9224a3c02021c0871e5a01f4793800500ee3cbc2dc8f01024e000c24f849b093212e40218f351e523cac79184471c6e17fc0774005800a3cc403e8f271e5a00a400080a7029a3b74083849f09323cd4795866704f105360318145823a04ea083c0a7024e3ca408381b302b5049e0028f31038a01f47938f2d010e000c000844709663ccc71b892501fa03b41458164820f3cb40018fb101f61d8408390411c6d041e8a280a780fa3c9c03b8f2f1e5a021c00180011e02029c22380851e523b7424d81ad01f620d401640fba0961e3421780172109029e71b8f2d1e020014798807d1e4e01dc797800301ea3a140c88ef10356469c3d59065014e053207ac101000600fc6d987630ece1dbc3d680a525fe310423a861c814f38dc0028f3100ee3cbc796800303223bc40d591a70f5a1474a0a8f28800b00a40028edd023a01f463d8f26800b3cb403b8f2f000606ec0538e3701ea1e3407d90851e02001426240a780ee04f42be807d1e4e029c04340fb8006041a07ac0fd093a16bc88840a7888e14aa03ec0771e5e3cb4000807d1e62029c78080f51dba02146fe8e3681eb040424e85af01ea3bc408d8a7e81eb06440938e84814f056c03e8f3100ee3cbc79680a71dba16bc1fb80870052000c8b88797109614e479996e523be0f2a053c001010a029c71b407d81ea3c048a28001010e01dc1fb80f51e0203ec76e8f2d000638dc03e97fe820f1e340b340f587ee01dc043800101ea3b7407dc085089d03d60d68f2d00ee3cbc00191a70f521dbc8d78e850322393477840cb9c6e000c6d440779e5a00040658107000601dc79397ff0ece1eb4780810123ea3a140c88ef10356077c2d980fb1e6101de78080f500ee3b7207ac087088a3ca4225867d1c6d032e796808701963c9c22584451e5a38dc07e8f290006065c0c58e851de200fc6d987610ec61e6c3b780a525fe11d479586f700ee044c76e81b3094e05c4be18f308197029c8a28e36814f000c0cb80a6810f50f404340a7a3ea3a12043c08700521532045c2d5164a4e12043cf2f0052228c447407d83161d848d48ef08053000c0658a6d1e5a021c71b80291e5e01f476e80030b723c040c58ef122e23eb43b380f4810f032c000975280fb00a47978f2d00fa3ca406580030a3a3cc42d78a6c80fb032c0148f2f1e5a138400184cf033604740aa85b90b5e3c047988087032e450428f8e371d0a235c0a2803f00fa04e479380a71e563d6c045419b899e00a47978f2d085a032c76e852b0a5215f437286dd033638dc0438f010b721cac5f78d1d188e0dec16a82f88337000ca0a867d1f5a3c040b3d17102b50596bb1815b83163bc20aac0cb000629b20a6d1711db905169e7804b09021692065c02911464734a94841300c63ccc4928f2f1e5a000c09b81cd01961154b478145029a3cac23c8e85032e3c042dc8a85150e18cc544414d9e6624940008f9704d62104460825b21a1032e0659528828b29dc53d863314f100a629e8028820f44e471b40299e5a00a429f810680533cb427b8f2709c2000c0008a6d2ea638dc02297ff0ec21d8c3c6881500520fec794801710f2142453a85111e6216148428edc820f13dc793852f0262000c23e847f147235ac53940f59b6603be0cb8e84819b5d8c76e407d87c612849d28db280332844001c0031e59004e8a28f0080070064794849b0006004c7808001032e063475d8ef100fa38dc0ac816700823b7479781c1019a07cc07781b70a1a3cc2077ce37012637d41db83c71e4a3c8c1488d02819b000c0098f01032e) (ReplayFast.packedGroup 6 0x4c71b804101f208dc02487671c421eb47de80450b723cb2009c0051d763cc40058f35000200b4792803f009600ac7108fbd03963bc408b81cf1dba06bc0148f2f00063cb400b85b9096a3a1403e8f2700263ca2025cf3100da3ca40348646805700b479280291e5e06bc0048f2b012e21ac3d38003234e3cb2005c00b005501260338048801700b4792829f035e00a479780091e56025c0028ebb001638dc033804101f2012680f82368017002c793802d1e4a0a7c0148f2f00263ca40368f2d035e002479580970006464a009c44727b5002e0148f2f00123cac0028ebb09d2004c005804908ee3cb2024c0091e560f840028ebb009e000c1fd88190f1204d2009c0291e5e00b47928013007f0404796401380123cac04b81af053e004c71b83e1000a3aec274804f000620843bc92350f0e205c83b87a707f611d423d8e8500a64b0c131912923323c8c00a9321041a3c82009c06701f2407c009402d80523cbc0028ebb00063cb42dc802d11c638da016c0291e5e3cb40008f31002e3a1404c8a631e6a04042dc803f1e52002479583e31e664b8c8398839005900fe000809914c63cd40e880091e5612cc076828b054a3c8c7b1883d154e2184793865907ca111c8e140299e62142479480091e56001475d850d263e00a476e402b802e3a12014cfaf2961002679680551e4e000c00487612ffe009471b400980aa3c9c004904b0f1a4f3c0148f28804b005c0154009800a005c742804b00a600240128f270916111c01f40258096012477880251e6206dc0028ebb022e005c7428f2f000646643c1878d1b323b7479684b500b100260128f311e5e3ca40028ebb00923bc408b80171d0a000c05380091e4d012e01280471e61009600b8e85004a02e40254059a01e3c02025c0051d763cbc00b8e85004a122c79384e9009e11d40248ef1022e000c8cc878b10360ffc2f58223000a005c742802509163c9c75d80491de2045c23a80031e5e466402784e90f16206c1ff8f130be63cca012c4af000a3aec0248ef1022e005c7428f2f0006000402a8f27009602ec96180251c6e466425284730f0602f42a791b28097001475d80551e4e12bc0248ef1002e3a14001800104c6012c012805300ba11cc71b8f130a9e18dc78082790516094c79081f9049a1f0c84397ff1e59012e02a8f270096001475d80491de2045c797800323321e0c1b38ef1013e00140008df505821c3c13c82531e4247647928a630e4e0f0432290611ca60e8202ac01700123a12025c049002e3a1479780051d760004025856100c601542748f2709164cd402f805880c7012c2b08049002e3a140028ebb000200f40278f2709164cd402ccf55124d01560028ebb00923bc408b80032942012c2a78339000a3aec0248ef1022e05ca025c339095e012477880171d0a3cbc0028ebb000600049fc8f27009e13a402a8f01009609e202ac117294243ba025c0051d763cbc00b8e85095e4fe479384e9009e0ce40248ef1022e027c00180010516097479081350f061efc8ec8055049e3c940fa81f904c6298c78989ad1ff901267968f2f002e3a140248f31095e15949fc8f27000a3aec274804f00963b740c68f010b723d9a02ac28b067209741288f20809701247988565095e027c0008125031247ac16f82bf21d1012679680171d0a3cbc00185af031a3c040d881010cea077a023ce371e5e3cb40028ebb0006382201fc3e729523e5a014c50900e23cc200bcf2d01ee001475d80470006028c79780291e4e13a48d780490ee2005c97840299e5a001475d804700523cac23c849900a900a605283e501463cbc79680051d76011c00180291e6216bc24e80551a3211d471b8f9700b2111ca544029814a028c7978f2d000200a478085b900c600fa014c0a507ca000401f809f000a3aec02380031b6600a423a8f97104a153c0258ef0814b028c7978f2d01ee001475d80470142000c794849b00aa11d423c8f2b013e0f9c0528f010152209470b97c11de213ec2a780bf1c6e012c2a240bf87ce148403c8f9881533cb4794849b1e5e000c0008f310b5e34642828e36814b126c0028ebb008e015423c8f2b08ea03dc00185b9005a20ec3d681df188206c477888251e61028e79680051d76011c05180a51e5202a48d68f268153126c05440a581ee001475d80470006112428485111e623b7403881150f1e1dbc81391af014a04d4793847509c201648d140a989020152051cf2d000a3aec02380031c6e47d4793802908f202a47954071800a3aec00185110145002604f80010916017c0388009088a4af42848f97048619dc4204071800a4a3400080050192017c24583e708521be4797809f266a01c405f80c11da226b486792448183563c378905f0c0902fe000848b266a017c1f38429013e001400188251c2e5f0477882c129f22104a95825311163c843038a5714b901c66fa80010916536499a40098002122c99a836700124ae4898853f19090026794805f0916000499a83e7000a3aec001844b0a7a38dc7968f330852010407e849b202a01ec06580090ec220e4089904b01de01c476e850d2b1d02a61f3809f0006000404880a9088a112c7948e3718523cb479980fd1b66126c06587611072412c2178435002e183c07784b11dba143479880f31e0202fc89940a9800a3aec00180a90a12))))) (q (q (q (ReplayFast.packedGroup 6 0x7a443c8129161e24b41c18adc824b04944848b0d028a3174584813f02520d9c09a8b070e8e29f43874145826a2c1c5868a9b00f62c240c2827d156504d62d48ab3161a04d40a68155115e2c2c36486eb112a227c3ef87f3101e05120aacb0702aa14dc5084155826a1b0c5778b092fca2a6c48289ab17da2b720a6cb0d026a2bbc5838b03016e14c436286ef0262225444f87df0fe6210c427880f028a2c24bf28a9b008602e44d58b0511ce2b720a2cb0d15de1b040068c5d0e765b7cb188a9b16162b7436490990ba61bd4331836927e22b2209ac129159204fc09a8b08824b2c34559812502522b240f48b0900f604d68ef9245083208546bd95c4824b24243888125024f00345844125961a2acc85088931eee1d24bf28a9b06c60b2c89e8b07120a3b143768b04824304a4850411785aa567ca9b8fa11f8612ac0d8940e80ef01dc922411598d635f41b88ce68227210c4278042809359e412986611fe65f4c2f083472dbe4ed495b8ecb0092144a083c2d30d6904066e095f31db503f6a948b2081f749142ee8715229103e62cb914881ef177400640f5b0420032079c0b711a903c62678ae881df4524124913f087503660b68a5e81af102431340cd843e176c86140cb8d860ed2064c337137503065198b5502662e7205fc5792dd902f610c8e58815307c444a40a7a1322822052d3b709a24a840c8979e814704dc1d44083870607a203fc4d107d101f69dc860480f701ec2ed916b131a51ac006407b8d825c2ca35898d001a176c922913d0c062e6c98a8fc680ef41a44d6407196ea2ed41b68b8280d33134695972c80c72ab454a821915a501867ce8b4080bb58dc6ef40598d26286a02bd6371e3901560ed89730b81014e2ed81a9043a087cb6d84710075013e2648c9e809713446688f532b6a2302024c07909be2b7a023ccd108d61244b9990f1016a230420d825b029101169088592808713244cd40418e5a49b410a8895007f1fcc01ec36701720bbc844402d8d9221d430c402b9eda544c140402986da18a2012c6c9052900661b8941c802f2c1c2998b028027400c0cf8757010608aa005c00b1912491400196a50d820bcc59b80012c7e006400981290cd22d0c3098017158200a47438e1f1d2a4474012904d00761d8401e806100fe365c0038133164d00a60058003002604a400082f30bd600a471c911d0f7a21ec31c4029802604a42f5981c804b1b941028e411f4d004e00c800b00020bcc0018e43002e3a7c0098f3e8033000c00592452c7e2cdc37286c100ba417c727901704423d6c7d383252476146422a401780163224922963f0406105c8ef4013a30a36b2005d24500060804005860b087a36ac1798c290026026c04e8099013e249474f8e431e7e3d747ab8efd01e25ef4250882320e63eb486e8ee706323d440da935880271b0400585d9248a08046d597371369002e922950d265e037410084170c064914a86932f01ba080499b82a900ba018407380d71e8a44f43418e8b0e9207cc0d34003a48a58fc02b8003148e3e7a001c00300ae417c3018621040600e48b5800b0d8245fc0868689232e004c8278fc680271cec101820500265c747df4013874201e4335400b8006015cb1f905f0c42080c32240098d921b42002c02f006a2fc2001c0031d7a48c2001c6c123be112c223860109b6103c02b8f9f207e035406c913d232e5cdcb87807900063ee429540038b4e05fc89a4001800600047984003804a005c023400180163c0400280131e5a002479584791d0a000c0128e3701fa06347788f33124a126400081c5096603b428e828b0199001600180251c6e001475d80411e5a03f403d876b107e0024bcd8f2a802f00640128e37002600247958003088a3cb479380fd2ffe1dac41f92c88027002c78080171d0a3cb4009802b01fa00a2015c0091e563ca498f88270ed6002c78080171d0a004c0028ebb00065d24014d00f1c6d004e0048f2b1e52004c98f80091e560f8c250949480273b747968475000a3aec08a80091e563ca41f1806d00163c0404b8003000211e423b8e851e4e4cd40c68ef10366004c0818f2304ee09fc7908f131f6207e48d240138366001475d81151e52002c78080091e56004c3c790650f3a0c8c0b8828b0aaa3cc40e28b6b096e3cd414982991e4609dc79040138366001475d8003295d002e001800b03623cb408085b303be1eac015800b1e5a16cc08080171d0a00a47938001005a11d402f80bb06ce004c04c857d03aa002479580051d760f9403b842509c25d0ca2a82c1007e3b7445880411aa900fe0c481251f8a17243788254805b002c79685b30202002479584a30362000c26096f303bd00ae79480091e560f8c839888d1e5900a600980171d0a002c79685b300123cac00180431aa9004e0058f2d0b6604040048f2b0946001475d800300523ca40098f27009e0f8423b8043097a38dc41c8449102e27fc797401380523ca40058f2d0b6606c40028ebb088a111c79780131c6d00a60058f2d03620024795800307c600ac79380291e5e223441187ad234d00ae0048f2b07c6002c79685b30202128c23b84bd107241cc446402980163cb42d981010362000c22580cb2965004e020821a80170024795800b09323cb2005c00b1e6a00b479281af00523cbc79880091e56025c0028ebb0002) (ReplayFast.packedGroup 6 0x28742eb86c9212a572c9e5821500b2225444983f7007e282434f84f90a0228343598f36807f00fc50a416f804a285405b857302dd010e01f8a15143e029c1668a1a807f0094270857b0ae602dc5099211142d00960538a1b004a284c01f804316b6061450f8cd32b92341c50e4185804a029c50d804316b62854509864d14121a540538a1b004a284c326803f0a5e51ec51086fb0d7222940218a151412138c3a091431fae287436c85d71d36282a021c0a714360094509864d14125b2c50f82cd143a18cc46a8a21215e016452d403f807e5a9400b403f943e009450480a71436284c32696a71442345402c873b2fce2d6cae496df1439009650480a7143600fc5078185143e04fc09497e5140e02e401289ab141a010c0989581042a0eea021c043142a1b0c01f8a0f030a287c0538a1b027e04a401286ef113e203c50497e5140e26ac50692d3211a075410a931306d20d22021c03f141e061450f80a7143604fc09480250dde227c4078895109e210c50497e5140e26ac50680432a86114c50b4025830a287c0538a1b141204fc09497e5140e0d9c01281312dce334c19d9284804b14bc01f8a0f030a287c0538a1b141204fc09497e5140e02e41b38337031a334c9428025252229946d88a0d0316249a0c6ced7002d00960538a1b141204fc09497e5140e230c45f82750b3628740128a20830b061435f80a7143606343278a0706ce4aea0c6ca21007e283c35f80a7031a586c506418d8df628241b68e59137201620c2c6bf1412029c50d873927d6306c5068a0700b2193c72c403f9412029c50d9379143e04fc094803f2fca281a01fc0a714364de450f8083141a04fc0948a09118a061451090a1125a401444a8215026200fa0c2c73f047e54541c68c4903ca19ec1614183842a032a053c07b0007477c1fb85db0006061436b87410a5e060c05b8a150d82181403e80a709d6131c7d389390441029e302821510921f9c00187410d824fac0538a0c830b50bc0014183ad96000e0018173b042005a001ca1f0006491410a8cd3016e1b040b98a210e765b7c5048a1d0d923f9444a87df21324fac5064173943e491410a8a1302e6281c504872d2a5628320b9d53f143d000e0c18173001a103c001845682e7287c669867f02e5060e733854c82e71b7450796df143a1b247f2889f101e04020b7c591142d00861b084d124ee06042c989272d3d0016010800482cf193c67a416583862bea0b0d0c508c9056e02283d882ab17943b6414d83665f2a09ec0350305049e4e180b6824b02748a741178d6e456a085c5db222503be67689a881b31b0c8b040cb86ce4162046c1d32c91014607f8116802f28440468aef00a203bc00b89dd161e0db4b698adc802f023457780cb00a20da407786d70d7e241458381d910f22c3c1b68add06c2232416f8b0506a6005cb1e853f099e13ec09c91592666412200bcb0715662c0c00b8b8a8197032c564805101de1afc06c8aef14d60dac39c93eb15b90366077874506ca049c80480b681972b240658aef0216036454d410b81962bbc564805101de1d1407786bf18364fac587837915b90366508836501b219443278b01161219fc1c340d995660b5407789131fce5a3409896cd1605032e0a680519422049c58380ef0dae2acc35f890500a2032c581853f099e13ec09c81370f8a04c457796b705a6232a065c0511566049c58380ef026615dc29980d9160a032c2cf857d161e0cac57781d926da4b2a06ccab301de5a4c424832b101e3fe457740cb81b22aca028cab3024e2c1c0778ac900a2032cad88b0f02162c0c099815b160a036692f925d01b22b72085c127160e2acc56482d501de1b5c29f84cf0a4e04f4bbd8fd324ba0492065c05101de1b5c0658b030a7e133c27d91730a4d032e5598ac905aa049c0858b0680a32acc56482d5024e2c1c02880cb1606005c09996b715de05542cf838912a105562be8ab3161e17c444440cb80a22acc56482d5024e2c1c07786d72c7a14fc26784fb02621f5cb5b83e52eca2bbc06586d480a32b2407780510a7e0554581415bac4a5a4a0aac127160e2acc16a810b82665adc577808da6f203ba028c12701de0554b5193c1011a0144280810b002e3c420aac15501de1afc6908161065a0f341e2870e82ab049c07786d71566145c28e87d709f62c0c00b8e3c824f51ac07741258b022c12077c0ef042a4914584908f024a2c0458680ef042a4914584864d10f22c3c0938aef0d6e05540908893113e225c7bb880f02b62b74a2590bb0ab215f415b84f11609056e58680ef042a21e4587812702aa048444f880f12f62bba0aacb0d01de08549228879161e1b1c0938aef14d621cc1a394d10726372a09ac36d0ba903be5598b0d024a2c04489813514b62c240aa81450ca22a6ca958add213224b43ee8b0f20fa03ba0aac125161a2c0409a8a5b161215e403d8b06826b2c340948ac92bb657143ee87df0fd220245868129024e2bbc09a814d90f229aa09acb0d15921b2c0938aef2d0e0ec40af8a10824f04945868ab306fe085409a8b09024e2b7484c87dd1eee41f40a6812915921b2c0778b0f06f20cfc1188716829b2acc84c87e7113e24b452186eb161e2b2436486731615051635b8566824f049c587873f026a2c2436093c8824f1c440938135961a0494559837f042a)) (q (ReplayFast.packedGroup 6 0x9f4094808b0d8e1bec3278a6f0f6902f60458147027e02f40678ae50af231e2067c069011604fc05e963314de086484c87dd0fce42e444f8a4b0ed22b4205ec08b028e193c067814f017a2ee20a7c64f0d6e1bec452808b0d8e01a4b1d90b906f22aec85e8be0819f1bec613963b1791022e0a3864f01165a9c0a786b70df6193c43e88b710125a9cbb0944b0b6202f455d408b80d2051c0b281290bd61b9c439853d251a051c0b28129027e05dc1b686c70262062c55d896b15a208640458a5f135e2f6c30a806b051e024c7fa855109560aec067418b8af258a45298a4e82ef2b942bc96291855059636386eb11263ddc32786fb0f6a591c0a38069157615e42b8815112b22f340258bd082a31d942d5944a828f01a443c8027099e051c01c85e721b603c4b15813f059a2acc37d80690c9e57e464396ec828f21e4013836100d2051c09c81371f8a04947d588c11cc6584c716414780d20446b13801682032a6401a8e6280430084950406980d204a405b88790c9e5f9455d88d50202303c29890a70dfa1bfc60b804517b101a60a381110dc2044443c81e9016e193c65f8913045a4e6c3f580692dc22cba034c6e700d22accb3e8c4c828f08ec088c879016e193c2f58111212a0bfc05b8b4507965a9a088c13f043202dc43c864f157604043198d0d1975040646a8d6e813b1b7c080409b891a125405a8150813323547e48c170dfa429c29791fe803f007c1b3809b034a02e407584cf158e13fcb3180990102051cbdc88731182044404e409b826e02642678367003e2b1c075808101363214226938b013a179c0d482592506249c1f6835722e6522a04dc36701d602640408c8510e5007e00f8137027203ac04083670d86113404d832d08be32148f4906104b221ca04dc01f03220d9c1448139026e026c085803b20121d040758c8514b1007e226801e828f5b34044c0eb06ce321200fd6cd0102133c27f90af01d603d40a3801f07ce0fac0d48872803f133c27f80eb084a022400f96210775051e85796cd25460d9c07a808101d602e40df8fdf10e504461f381a88217434c14440ebaa52104c1b3938b239a1b0c07882571fe6199c07191e923a62102071c0390bd2095c071409d80763f14bf14089917613fa040c05f0d62020404e814705c20b8c04f803b1d6a180c52c4081899e051c02f82e301020b8404e8eb5013e00ec1f694070a5e58f4bf380f108e2042c236875f0d6205dc1b386c308160224088864504a603ac1b39269066d03ae124813105be0b4c1b381650512065c05680ed073a054c1c590831956009458481b91b8e22042fa80eb036634ecb2a8c1082cb0d9c13b81a320d605943ec411186ce18fc8f48280813b017c35882e105c602040a382df0dca0d9c26786c30c86192404e8253007606ec27b83e508061c3c9d98529096e054c7de80ad0316032c35886430c923ef413981108317163480c4111896e1c8c89a818b278204420ddc05f0d620b8417181470c92027401d96a9002d06e66558b09037604a4ac081b90c9a2fa20ddcd39149a323c5f98cc101d61934158417782a2192404e803b080e55220a8c09f0e95051e09c808180be0b7c00f808081c7191472d8648803f007c1b380b301c6588c21c8c2f10810206951805f05c60b843588367099e1b0c04093630076527475a83e50c92094c21c895f021649a44c797292cbd042e17182df04ca5ca47bd4089a7b64534044408180be0b8c17086b101020d9c26784ff034a3ad413d86488103017c17082e3013600ecba5822680bf017c0dd853d02a202049e285e9099e13fc032810b099e13fc95183670172256c969814702ee1f64142849080bf06ec29f81511bae1b941b384cf0d864d8c02f80c9119507063d88e5480bf02049e284cf09fe0d9c9b1805f077630bc8e2864106ce10e44af80e2837702049464151a78a0b2c2ed85e906ce077431e93a081031b949e281370bb60d9c26786c301024d8c09c88ca8193054417180350dca032468241b98252560460890a6836f525cbbb402f924a1534447802e836704a42e890a7141214dc55d408d8dca1b0421e808d19121764b44800502aa002c7658303060e0c3406d93c30a56403484841ad870a0d520d3d09b270a2d62050c5bf223e075429781a70a02028424441ab82661a5208dd09915c902663a097e6806305f45cc93eb1182392c3928644805f3d9404d809d1dfe3d0408d8eeb061a0c2479c8f6b03f600bc1938ed2805f3d9408d8eeb060a02747a0830d06120a5c04d8cef01323a94017803105e606ac97e84cf278a13e4300922c83573ce478f910325cd046e04e8f4101363bfc7b282f321ba046c3c7879d03560c1c8eb8f6a8357026c77f90dd0f2a409404e8f41223a3ce20cfc07724fe1d241d0807883375504098806f042a28f20c9c691030b04a4375416f9fa217b4aed40a78d7a0ddc72c8707056e08543fc8f190501010e2b885812d2d0096012803f008628840b780a7142615e42a48a18814f010c510803f13ba010c510816f007e00944628a190ae2285c60d8732808700fcb6580a7007e009405b8743142a15ec50986bf0ae6285c7c78059140e282450d93eb141a0b5c38282eb0fc61f7443887cf1eee41f49bc84f5141e0fdc1b685d50bf900fe01f80430a7a005a021ca1f004a1c140538a1b0086) (q (ReplayFast.packedGroup 6 0x24c04a896901e61b042ed821f043a54ac8178957253e25d41a286df020d065602a818b191600920c8c9e7040e04520c5c7f30f96274c9228215031224fc4b195272a5626520c4c091012a20320b2c83102c2242a05ec003075609644d08207017903962ba855c8107000c0498097012a27f4b958999008a279c91c962b13a5000e4808003010601540f4891c8107015404181211202162449740038106015403d891500061da4045c879125d020e48088952ede020c3f9808b0d861134072945d022903963f987cb0122025407281479a2223ca045c7f30116051c0b2899502ef549c4b1416580aa07a43f9858902521d244188f8b0d4a1a8c0b081652a4e268c76a899082cb01544ba8ed512c1058604b80910c9a4a9a0a3c055147e07a2045c08b0229020e0418894825f156c57241179312576c4b44083909e020c9cb80fc822b25a4a93899881fb213c3f98093012e03cc08a952701f9045642787f3132a549c079408380aa020c3a48093012e279c91c90b113a5042649a884f0fbe1f2c04980970122025410a827105d61c14328869d13221574bae846b132d03f691c899681e7024c04b896324722592072c055010624d4a938930817b436488740af932254ac4e540559252015405e96d3120202bc049809511fa24bc94f836d0fe6202448a8ff9118502be759810901ca5eb4079872f015e3644b3887390d7e003c061808f012602542cf93f91de6482c322910f1dda17a438780b50836067477b812f1d5e12d42868ef8815f59c436986bf012602447c286410c7e3f840e890e51c02385c0578e6d1cee1454ac995351ce503ce07286d32f5a1afc079863f2bca3f841de90e481e7039407e87390e221afc06380c50122025407985650396158c0c4826525d656dc734811f0e1e18ec003818f1d1e39e489794b081e71b4c35f8091012a56c4af294d703920e7ca728e8706024f4a072c7392f5a1afc07280f302125eb40498097012a3bd41558663042104263698dc081fb1ce435f80f3832a1c3a072c6d30d7e025c04880951d1239d407295b11fc2158c31e82ac81cb024404b80951d1239d47e58035036d02f6bd680bd11e5033e7238952817b150c95f836101ca03cc09980cf126a01ec05e40f386c2024c04a80fd127e03cc4ca40fd8e86356cb6640f3aace086403d891c81cb024404a88c7119e549c3fb87cf1a2201ec47240bd8122025409987cd019e266202ac0551252150c7f14055a6f223b405e805526f227b4049809712de03944ec90b5140a156c42a87f92a4e0e944ce40e5826614cc93740cfa50e549a05ec05513ea27847f1852f0a7e2aec59088e1026649ba02ad37900aa022e0c08365011e024c04b8091012a1d24a2e95d70d4e37246e68d9b095e06b431f810927410156bb789f912de025c0488095133a549c3fb87cf106634444a58161089a273c4ec80b7254901460ec92ae809b005c43c8055017a022c028823b0099014632681e900d21adcae595c9212a225444f889707f208543f9880f00a22e7c63283672ba6329410385591aa5014631980f2809b022c05b80bd00aa193443c804d07f22c846b08c6106e21e4c605404d827e17ac02684ad1d55013649180b70c9a07a40268c6b022a2aec37d86b706ee1c1c45281170eba3ddc028404d95aa248cb39864d06e21e4c605864d0a6203949368f79112a224c43688430fd20af4275804d0d3a13342658fc305fa502c0fb8754811702f402a864d10f201a400f952917f6022cb1383f702624f2c5d98b6514620dbc5a940bd80aa19340f48069017a007ca948bfb07ee4f2c5c040bd80aa21e40f480bd19d6336c0698633047633c205ec1e9017a08ec66b863303d204fc57840bd816e015432681e907f24f2c661823b19cd015637381e910f204fc03485eb00aa333c6648b79187203ac662853124da224c7bb80a518f2437c6ff971f0afa331c2928ccb0c6643fa052c367040e331c2c0804f0d622ca202ac879027e01a40528055003e289c5c98b5f2c4e2d34098836e80ab029443c813f00d202dc11d8b1d03d204fc54e80551a5a314431995cb06e22254a3f87f30afa1604693820724ba3afc6494055827e07a4298926d112a224c44e884f1eee21a402a8c5712fa25fc31980bd18a6514c67d8c91255e3b2432b81b5119902f6936889f101e081c86f8c2b074622ccbb090bb0ca615f40ea82b71fe602f202ac5311ef2194c7f9926d11263ddca9b85850afa227443485bb06e25c7c44f880f027e558402a970703aa0adc14980bd138226fc80840bd86ce13c44e48242814b21e409f80691a862e3c0758b21047604fc62a8371138a271c69f86332b9651fc1d1889f0956195c40783af1cae03fc0d8903d16322aea04cc73b0cc63654477843b19ca443c4fb8374811704fc0348b8f175243d49e583f707f203f2034c08b027e04a443c97e5009601a43278abb059a308cb2083f7013215c40528c168117012c03488790c9e17ac35b808b017a033c5008d490af2051c44a8897188a32d41b083a5273615644898d73082a436c0c08125029f3f141ac4147951e3e4c29b8c710ddd033e1668068817b022c034804b10f20b346be408babf6012c034964107ee54a45b0404b80964e5c034404b80d2022c05e812904fa033c0a38abb12ba15c40258be0828f213405e40cf817a) (ReplayFast.packedGroup 6 0x14c01681b50cc62faa029c0a3012e024c427923909c201cc3ef80fd01e61ba4aed8984805b028c04a8073005a1b042ed821f043a0d9c49c82430e461c7c4d6927f09e609ec2b28123034900b602980a30b22001c3ef8055005a020e041818480a7028c2c8809500e61f7c04786e900a600b2051c07300060eac0518207012a02ac41887f3015e04540b08196815f025405584e100e6001c02a80030756023c024807b12461b247f28531122902ae039808f015606d468586c1250a0702051c0970126213c91c84e1000e1f7c02a80f313e2576c0908984812b025c049884f24721384039800700060eac02a92450146059404a80fd13e204844b640a3812e024c427923900e620c43f98003075606440b081ac812b491427080730162059407e40738f9601cc051809503120422051c0730146085492280970126213c91c80af00e620c43f980550d6e051c0b0857b128e04544f3865106c2060443e8d83296d02be10a80731062015435b80a3248a051c0b0857b128e27f432892aa8147085449f8963043249144e94095800e1f7c02a89312bb60bac0c989328123255caed897881071fcc3ef8093012a1a441a282eb12ad01ce36180070fe6015403980912e16020c08a40918d86001c3f98055012204544f98361296e27f43b488e481230154041d5cb059a248a039c0550dce023c07d80f4805b01540268116800f05dc0168007015e1b0cb85893100aa1b9c0478069010625a2016c00702b500763f9952711f9001e3f9952711fa02bc42787df0f96024c04b8091012a05dc003801d005a085417882eb02621a749508073031209c40ca89c081070d8456c40738126025c49d80e5128500b600e800702ee01540578897109e1f7c3e586b70122025492295a7005a041c688893b11be250a016c361011e4a840c090db027204dc7e2902d0075007600381770006015405786c3112e20c43e583ab0d6e023c04b8091012a0fdc00e924506c200b4688893b0c9a57242ac84871246250c2bc85e10302436ca8e894520523f1406c8e910b22359a016c831012e02444a389cb0ca2121cb85857913e500763ef87cb042a36f4aed962b12fe06244994007815e001c0bb80550dce023c1b08ad90445001e057955d011e1f7c05781430d86001c01c803709a601cc23485e7080e0fd428783da800f023c05780550fe6549c427886d0126025c04880830d361a7416a802d04be280c0519289003a06e41fb840d0252052c08f800705d217ec73f8e6b13ce18fc1a7855f1d06200c73e411f811e00b412f801d0126025c0db848b1d620ba477740a3811e028c016c2d50d36023c0d981bf0376364408f803b248a00b40dc41bf811e024c04b80951dea192408f88c08377023c2458609037200b453441b9837601520d9c2d50d3601540479289036606e4245801d005a06ee09f89888373025c04a8f1505d23b020d9c091012a39ec1748006805b0154094808f006a39bc2f4821307a608b449186530059020e02a80af11263ddc44d8877109e1fcc3ef808f05da04c494481b30d5e135450183d304be39bc329822d037204a410989230d9244244d280828373000c02a813f1312567c4d289fc836702bc3ef800300aa0bb40989289011e0eac37384ff0366097c01d81b909160cdc049809702fa3bea0dcc08f0fbe0154176813109f6050c3618093012e02440dc8e971ce218fc320834f1d421ad4749850b1d3a1c4cb15813f149227f20dcc08f04be00ec3ef800300aa0bb409881430d860eac37381b7159639d43208311066906de047825f19e506ce05787df00060bb409884ff011e050c36183ab012202540d98e871b220d840be80311f560c2c46541b3811e024c04b809509163bd4324818b82fa23020a1c6b305a60bb40988143061e3f120bbc01f015d041e0498097139603944f340af8fe6023c0838109015e26f40bb89950156062c62e89d2831701540578107137a04fc0948109113e203c4e88963109e1f7c02a8093012e062c10a82eb28661a740cac7050ab902be0838109113e203c42780550126025c0488095247202bc0ca81b3036a279c07e8259027e04a405c8e8c836b085404780ab02b6023c055846b0fe61f7c436805505d6045409f869b2a9204a41cc41b3812e024c42792390fe6000c1d581ac832b025c049884f24721fcc00183ab032a06b64e08207032f2644a938960832b025c049884f247205944f3818b80aa000c07e897b027d05963f98055011e025c048846b0156045409f80b902523a8a0adc7f30006024c04a8957253e391c1a1897512a60da41e140af82121fcc62e85eb12c2549c0574109828e491448580970126213c91c87f311e6241c4879527008a04220a3c90b02b61f2c0488095028e24ec49880970126213c91c89430fe6549c022893482b7213c3f980030126025c04a89d3139648e44f3815b008a27f494f8998820f227c40787cb00aa1adc048809502ca062c2bd8107032a49144a3865104de21f415b86fb1db627f20cac0970126213c91c87f30fbe1f2c00182150312250c49895db2a4e0bc449984531269041e04b8093109e062c91c87f303220854083419180060eac9228190820f11d43f987df020e0654aed9527131254ac4bc4195909e1fcc001808f012a25a44a980f31ede014c4ab4107832a213c3f98003011e)))) (q (q (ReplayFast.packedGroup 6 0x435187090d7e1b0c9d3862f0882144428e85cf005e28da011c05d0036012c00086a30d420ee40308d8d021a008c317406180960efc1dc805d0036000435186a100c2144431740619ba638340b4802480bb006c02c804b00021a84353832507725fba00dc059009601741e4830d003637646e280250e1a1c240ae81571b2647940a0401b80b20174186804b07921b0435f8129004a006c11196371ba236ec0ae81571b1647946d7405d80b23844094801b0d821afc111805c80b3253c000404b8096006c42f86bf065e1b041118ddf10ca018c43c970900c20dc4701404b90be1a8435386bf00960a9415196c08097006c62d8fd92efa4e0c36082230d7e0cdc6808da51ba62194025805880270e540348a2c80031a8cbfc8001021a0b2407480e700021c343618fbb226e004a011c0850a22369a000c0010d7e006c36082231b4a340419b805910ca008c0878dd3009705740b481d91b7e3834520850d2ad9008e351946d05a1000635182cf00025fe421b40018d7e1b0400d8223058e008c35086a7027600045a180252c6e362c6ed8ddf00ce4cb41dc8dd10652378c0b4829b1bda14342888def1bce028c3098e1a8003006c09d86c1044604a46f8801b02761b0436180610002243455b400182b204a417980230d421a9c0b1832100020efc0254163803604a417982c700464cb46fc804b80361b0402c85350d8e0eac0b1955f1a6215f40de829b29da55b43dc804b0ffe2a4c46d837c82c7194c6f5415980361b0402c86c3164614d436380230d421a9c0ac83b90652054c360801b18de247c55e8a372b464f7c596415982521b0435086a706420c940008e0d06d214441d18e070c2e2cf209dc6bf0d82088c36183331bbe58dc031805903d22c8c58c8abc8047006c0c4933705461b0436182450482008c01a813b02b2362c6c68059061a4cb46c388d91b11056600d81590252062a0acc01b0d821afcb1b80251b4a377c6d7816302b20f241868db883170a8c3608e111be20c349968d7100b10626a6780231f75052e62e8367271622d43a3928502961a8c00d87352b9e29c20c2c36d22b505de05c84670802124a0b2cbdb213e26ba03ac36d0b0201d402184590bed0586327874c82331aec2c08118812f21f438388b7012d056e9b580248233132452840958d721c1c3f3887d116e1fac36685d71f0e567c9c28371251e456c54881190cae19540ab8094815b02b4059897705be0afc941818b2015051e73081d5028d0556363800511263ddc44a87df02524264a258fdb0052000c10b8582803b096400e414f899216042ab94c282970b14478414786da24aa0a2c57d0485050e93d90bc8243484472a411f85ca40b208dc1291ebd03e63f2911510f9017e33180f91a8a017a02bc22300ad045e43385bc822b007c9b941079482033a07ec58b17f900ce3a0888500664de42ed810701fa1d04c0c86d91fae5df49638625022a03e4360923b06524bdc9f596ac822b1b0418687010bbe19b45e94109874201e4bae41078e821a2207ec5db2d96317430187411d7a01f480a86c1110a468c9cf832d218600cc182948a81f7194c70a40f395ae2b0457e8967168d03beae680ee819f046c55d40c7a15e03e2062c5db2db609648db8e4f256d025eacf953709560dc416a880f0fce1d741d783b12bb63f0c07f81b1012d02be09480ae817b0d840c08497105d020e1c087b70105001605e8005030a04a437790a1018e031406780e5a54627540cc88b4819f1b2463940c79a0e0012062c1850d9204a48508d22817b2634002c879030a1b2409486ef214200146be8537151d001609486ef0a5e21e400286e7011a0032002c0bd010204a4377852f030a1b2485080c5000a2ecc0348d80818b2c240348b88818735e40348bac800b133c3618373087a1df40aa800502a6030c06f936f0b4d030e267831718ee5b9205ec1290dde42840f7401980323292058ce25179d02be0a2868b0d2e41ea001c003052902ae00182288147000c56240978006503a04ac0032971024e00193e68123000c3c0408f800644b2045c0030ef1020e001909c80ef000c83f402baa1a00aa039cb7d14562e8202fc73b0cc601da02acb9500d2353a029c6e1283100f63679546805b595c1c3401d86c231749d790890036275a008c1310079003e1b0818121b6176c03e858b029d001e35d91be80070154003889500060484045400391f2001c45b889500aa000c1d586e70d961bac04583712b3e194c007860b0c2200744d68f6d066a0002007c007112a000c02a8f7510121fac008800f018e030c062865910fe4194845823305ee42140af83b0803b015400388952b96247200cc5350049001e039800700aa00b410a8095003a0064374812105be017c4ef4019805a0854039801d0776534404a800700aa000c1d58053040e02cc0478fe50a5e27dc00183ab040e038c15b835f04b202f432982a71c5a1ac40d48ee5130600644ef405380060eac058896c803b1fcc001809300a60074067895680a700b410a809500e6001c3f980550242014ca9389a3215e2652029c08112c500b6003805500a61f7c01680830122007c039409192c6576c4c1408f80e60154365801f1305020e03980070fbe01543748121030a582c4ba405381061fcc3ef800301260244723952712a500b603980950146) (q (ReplayFast.packedGroup 6 0xb6440488070fe63ddc04840e9972615ec5cf40e7978e000a071caf3025221e45a7893d173e055405840cb9b1e094c06540ad85be035c94180ad000605b47ef8fef1012201c4278f772b72221a06cc6bd1149035e0c08259040e5b1cb8d8a9f070901b603695c68023426484d8215002100c62c880028003000401840d38002232a066c001049502d600084d88157000436d40a780025362052c0011efd028e0009284812f00048f4408b80023e3a03fc0012e6d01f6000904e80f30004091407780020f1a036c00122b1019e0008fa680c30004387405d80025364026405398722f74aee8b78804715f4ab68aba8017000c011800b00a6135c03040538002002c36e85db00fa58fc01a9033025653e2005c0530bb6002c32180792c7e01748ef92450bb6002c32282031d961014155963f0bb601f4817870b23be1d2456f80ef030e3f14748891b2589002e033805d0e16176c03e91df248a135c00587490d561c948b38fbf01dd019e8ef805d080a014c2ed807d248a58fc03c91b7040619c202ec05300fe01740308033001901862ed807d00c24484475406180024914ac68fa70e3a26b202ed24524621cec2ed807d00a6477c7e0805d006a18b4000952b0bb6113403c86a91a2e0e8202ec037006a58fc33840538bb601f4922963f081211ac5f58149040640bc01d979f24f204f40c38fbd14aa432a011c0010bb601f4b1f800300c2019c80a902f00a610245f5814901ae368c02e802280a7019c2ed807d202a477c036801f1f81008e011805280db3ad4be940678bb601f4a338fdd256203644a740618016008c644405d800218fc903812b0add008e1cd80228007000c036404b84b2410c71690d90566443a001c003157100a637d86bd00c1000e025802500ce076402e80290df6058410c9429163e000c3a0812d15c5019e0258b2b0006019c2a5801680cf00a402e80030e86019c00b86f32e02261cacb84fd0d11019e03395dc80bb01745958aa1003e00040018741004a07640148b1f02663b1c9f58ae280e702b41dd405da8d6000a02ac36d014d012e00180331659000e001802990f22cca001c7110052000c13180851659000e0008029166201ac001805d29b20154039807719be27946338d65194e0dc402583471ada007c1178d4f0a6202ac459407780aa0174a958ae280e7015402e8029182654ac5e8405580ba01b402a8ab880db01ac57a405d80521c440428ba280ab000c567806b00522cb416b87112ed605bc12487f52e5500a60008b3100060134a6c8aa1157200040148003166204fc2f5806b009a536402e87470d8e0864afc81651a0e3382014c001166201ac001804d2e161d1c6168c7d17a257a4aee852f00cd000e5988005113e203c4498f77113621dc44a87f302520bcc363806b00ee000c02a8b7d12822dc473090bb0052512c0d8829301fe12ac036808b0ff61e7400a81ff02e22dea02acb31000a01dc0018711010a028c4498f77025201ac034827d17a22f8473090bf2895000e000800300ee2cc4388970b016e021402a807300d2304cb458a8280e71c440428ba300022cc4b858ba10a6204a40698b8d012e0da4039409780020b7c1b098171662001444a884306a627bc12e825f02fa026c1fb84eb098e1b941a888cb0c8202d42484073800201ac5be970b166204a436380728007000403b8b3102521b1c388806b01ea025c0018361302e4a140348b7d014a01741ae836900e701cc92940a580022cc41b0928500d201ac5be8ba1302e001444a81290df61adc0f8887d171a16b41b4835c8007025c03b806b1662000c5be827d17c1000e5988097059a01dc36380a512822dc45d2800316a102965988097059a001444f880f11263ddc44d8877112a1fcc09482f30d8e193c13e8bd1182a282473090bb0052512c32a909503ae45740d882b900d9025e38880f51662001404b80a3912a1f7c0358cdf194e304c84c82d700c5025e1b098172c5617a4078801680ef007c03b40958172063203bc001012a2cc4094800500d601dca6c8097134e337c63e8af319ba007406980a4812f000403b94d9012a0d9c04b80a32716007405b8b31000a225442187df10da04a436386fb17a22b9464e819b0e4214c408d869d0bdd028e4f4801d194d025e03b80951662001444a86fb012e028c5e88c95136e3272051c0e306ce2cc409486c704b2091c4bb409780020d9ca6c8b310252353c6b28ca701c614c412c897722ae077203bc0950146025a036c36d2e560d0c34d82dd05b605c43d1905310c201dc047865900da186a051c33906ce2cc400288950fe61f7c094806b0d6e426484d8215026201bc051814701f1028e0358b310146337c3268cc68147001444a87f30fbe04a40a34097812a2cc400288931eee22543f9886d025201ac6098be1180a0db43e485d506262fe204ac0010e220034b1f9245202a18d4066409380025c2a048c6cf06f237fc448871712420bea042c5db01f901ae000944080cf0dc43ee87df1eee20244d8953680c7227c40788950fe65d8485d84512e55018604a809680bb34d4219864f1719016607f8659100a2184048809300d60bda025c2d506e21b2c3e082f92cfa16c43ae9642805f457c20e8a812199008ebd597ea803721e451a8535173d000611e804b00b21a9c00d86a100460c841e4805d02a6) (ReplayFast.packedGroup 6 0x2cd400c8005112a1f7c92282152a56033a00dc007166a006455d8005112a1f7c3ac85db2bd62b9200cc019000e006cbb78b348037001c373801b2ede005c569854716462c6401f401b800e5dbc55e40198032006c03d8af68037006c00c85db00be01ec00b92452a5645ac59d8abb15a2085467e819e803700642ed86e700be005c8b5803c8033001c3738017157a2cd4569803f163203945914011a39a2c8a003c011003e001a008c00700ba001c0538010802b04cc0124011802202dc094801508c202dc509968b156900563738021066e0044002889502522c8470981f11621004600a8011027e04a40028895042a2a341fb944d000d004600880070bd6013405c85e300dd004600a813f000a2254003801105be0064098945b042a3cda00cc367239a02e4002889f101e225442792d3034a4a6c0b680030032011cb8c9238803305f405c836702162b6a008c007239a005409f8005112a1fcc3ef801106ce02e444f880f109e009400c801b28b604c409992d3034a05b4023810b15b65ccc6688459029604bc001404783aa0adc03b8046803704fc0028895000e473400a87f30fbe004400c86c7004a0d9c9b9821521122b84ad18003082205dc12b8cd10075006600a813f000a22543f987df000e004401291cd10f20d9c9b98843194a00640999473000610440bb846b003619c2023c3b315e5006e12b83d6802b001c0538007004204fc002889502522aec0238711002a0da44bb804d00a6006c090800280a72bcc3e48bce809b025400340479576001c09f8005112a1a64001801b008e025460740479302001a010cebd000d006e2b885310225005600288931eee04a431490072ae6194c073400780d6001a009c5690005001e0268047000e01a4043801316ee005457281f116d90056003806900262ddc0238015003600144498f77010e008403486b716ae346c55d815110f9013602380130199011e023800700d2013443c8b84809b006c0038047000a227c407809d00d22aaa023c0130bd6001c00d8087109e210c3ef804d239a041c009805300d2011c29880e2808f4dfc02380031cbe053c5794053a6fe01a45728b6f0a62053c0238002809b001c0348013152e2acc2f5801b000a021c3ef82d72132018c4324007800e005a010c7df0bd61adc16b909900c62ec402988ad059a2eca003c879000e150462f40079a0e006c002889f101e021c009800701060084026970480a72ec4074887c809b07540f381ed07660ec415b893706364142010c08700422de200dc0870fbe004c3738017009a341c3a3813f066a21e41d080072ce603940418b69034e04c40428893113e3ddc407801b1e9a0244ab681d50762008402940918afa14342e28fed1c4e28d200dc52f00364a2c2e540858e8e0214ae5852f11d232e2043c013112a22dc0028017009a341c3a388792ce60394042852f0b96572c2be8c73187e3fb2042c0051d59008643c802081071f7c2fc82192bba04a431990991865008687680130d6e005c5cd80031956451a00ac013009a01a45bf800516ee02a45bc400780421adc00382cd010a00545a58bdd01062f92042c6b718062d5c6118083ab96590444b8086802b004c00a80171b9e2754a9083f703aa15f4ae493ab17aa2f0c0948e60802b004c5e68bff06da18cc042400780422ad4048800715e60fe4ae48d0717c9001e37d80130d6e020c404880b101e21f444b8007000a2f3c00a8bbc8123303c1fc95c9184608ec5fa40838026020c37d8d0701222f3c5db8bd50af6578a048d0bb056e44f2041c013025223542bd80b106da0212010c64d0c9e2d343278013027e00144498f7702521d1c5a48b4b16ae39844c5944a8027024c026806900262a8c05b82df0ae2000c010813702721b94871401381221934049804d000a227c40781290bd601a4077800301062e3c5bf84ef0186004c1b483af2bde0e8a009c361302e001444a884305be27bc1a9835d02fa097c0098b212d3a026a041c09101de000c049804d06c2605c16f8005025201a42f58083145e13bc51a85812ae62ca41b4835d1451020e04880ef0006024c0268361302e001444f880f113a21a43cc8895109e210c09482f300d20ce429b808321da13bc5c292af0b0255cc0ea80e106d20d7457940838a6e499c9eb8d3303b201440818291022e05ac0de857f010503be049804d025217ac2c988c921ea43b44a48a2e8123024c0268005112a04a403486b711aa21f437e8003170e232451a8bad12922e12043c3f70ab2005ca8b8002810b395c85f947e80b3153c0058938807b4914b1f8109001f003c042401586e21b2c16c808701221fb4bc682fb20da005401e88910fe20a743fc87f3117a202480390bb0956016200ac6cb01221fb4bc6889705b249b404396290d6e00541b887ed05f61c0c2a88553283e4eac44180ff02be07f433c903b301102461b887f5117202441a090070aa2000a043c371010e000c07787f511720d042a8900681df021c00182d90d961c0c35b88970fda1bacbc6860d0c22220c2a9803c810f0b641b886cb0a9e024444b87ed24da1bacbc682fb0c22585401e815f010d02461b887f511720d0419f9007179605b4124857d0ca6192a00ac2d906e25e3417d809121760ec407f828f02be19e43d587a921161e74119906f029a005453f88468123))) (q (ReplayFast.packedGroup 6 0x30c2c0804b068e240c4d08977021a116432980092b32156a00dd52b000a193400e81031d7a012c04186fb134225dc00d86530052211406c40838106048602c83610237012c12c83568107020ca95800506c21bf42b88259003a0214326804b248626841ab82d30cca199c0bc8183024103f603a807d11ed021e02c80fc8053020c0728029010d041e00f810a820715c42ba80c280631bec37e803100b903fe06280fc800715ac00140fd8ada000a06bc56f000503162358002816711bc00140af82f6000a056c471000502262c7800280fb167400140758b42000a032c58d000501660c08002809f1374001404389be000a01ec4d7000500de0198c84805b21e440e401b90f2001e01e8653000e012c4d040079d7a02f401b8c2100ba02e40538abb005a000c003857900b1001e02e803718423af405e80b9014e2aec0168003009e0db400286fb001a03a443e88a50e3222dc83e8007026a007c081801b222d00b61b686fb001a15c485e868f005900f601e80a7157500f601e80030ae23af405e80371842017437d800d008622941b4837106da21140588c43017100f60538abb007a016634c80cc807b15e40278ebd017a00dc610800500ba1bec00681f10079013e02e86cd021a08ec00b403d815a27aa01bd52b007a153c074836712723af464292451ca2176c00591df00ca00dc03e832e807b022462e80cd000615d405c805d0df60034aad80af09923af403d80bd15760db485e802d80ea1b34086400d805a21e402e800d000a193c326804f019a029c34c8abb000602cc5228850801b21e402e80bd01d2003401e807b103a2aec0668651009e5daca9580491ca2092405c810d06da0314001833700b1031676488b70fe60cfc48d80b0805b3af41b2804f0c9e1944002802d0199001e2be80068167007c05740ad916e0da41b6959f017225dc058409995762b945208e5880e7175c086404b803e3af400e809900960d7c9b180d704b2012c1af8281058a0a1c9b1801d1d7a046c03980b30cd638b4b848f972105012e00e8ebd009602661cb80988097007412c80a706d2012cb1f80c480973af407e9679021a0d7c002938b0bae03fc32680c70186021407186cd01ae000c08c858105a602b402540fd840e03f207fd679021a00142eb8215016e03fc083911681ff59e40868005042a03fc2eb80b70206445a07fd679021a175c10a80b71d7a036488b8f7701fe3b24103800282434e8c02e411b85ce237200ec35f2a564e2c00e411782fe000a002c005167d015e002805681e7001407940c1800a0302038c00500e1044e0028800821b00145a1410b800a58da084c00506b5041e00287d48207001467c40ff800a168a07ec0051ae903e60028cb681ef00145d740f5800a1ff2078c00513f503be00296d081d300144b840e7800a276a072c00519d1038e0028d2e81c3001462c40cf800a2e42066c0051801031e0028ccc818700146a040bd800a2f9a05cc00517ad02c60028bc4815f001460640a9800a2ce204ec005168d026e0028b9c812f00145d54095800a2e0a048c0051769023e002894c810f00146364085800a352a041c0051afd01de0028d6280df001464c4069800a2dd2031c0051945017e002899e80bb00146124053800a2baa028c0051635013e0028b54809b00145544047800a2b02022c00515f901060028b26807f563c001402f89a2000a010c0b901160d9cbc4809705e9006e10a836700c241c413580119936032a003c581003100160088007000a58fc00d86e7001d004602f8004800f006ca958005800e0084017801b06c200140038011162e15e4936889d10d200fc00181812d2a22cc2de804106d2075457c83570346433c1bf4041807e000c017926d11263ddc00d8007116654dc1b488c915a500fe017926d113a21a44498f77112a213c421801b000e004458b8919067200142c08c9128a64abc45984b9097606bc14f808f20a6379459183a515f2014450d402f800a001c29b8a1a8023001c008802190f22d02008c01124da004400d8005000e2254421884f008e2c8c022814f0005004600280070a62004400b401b800a16a4003802100362b9c01f8879016e2c8c5a085312a8604c40268041154a187c017404d8036001c01f8879168200845738005164614c4396821524da0b5c1bf806315f100fe010800700362b9c16b86ff000a00fc5a08047162e15e40268fe702620442026d0af1db1011e8e68016807f001c00d8ae7000a1b9c01f8a53005f01ac57c401b803600142d4817319a6491410a8173000a16a405b8021005e1bbc44a87df1086426457082eb0d3a4a74275402fa48a085443c8021025228ec0cf86612ce65112010c6e7004200bc47a803d818e03da017c007157900860038abd003621e456180050b5234f49368897156e2abc57680b70d6e1d4c55a924524da224c7bb80050ca22a4c035821d043e176c0278ab100060514a25401b90f21b9c40e40198f42000a002c019000e006c0108abd005e2be4003891f000a22543ef809315ce426416b80630b2a2d02017c0ab0035008603d801b8032001444a87df000e1b9c55d8b35122e006c57b8021007a00bc57280cf05ae21e40318b3a805f00bc007403d80422a8c0038b3500322aec00288950fbe491458a82150ca2033c17880af026202f45894021800e) (q (ReplayFast.packedGroup 6 0x3fa003c87900ba02e40188007001a0092002c879004d000603d80050e8e011400580150fc61f743ef88711eee202400c8001014e004c0344019814e00641b697612176075415b956d0e36414200cc07b000a1d1c43c80130121005600c80152135006603d800100a5004e68f81670219002e022800b0081004643c807706da000c15880a7016d002e0058046801b0db40c280290e320754011400b90f2003c001800b06ce029c05b8011001a0fdc1fc91df000900461fb944c801b03e4042805500dd002e00783f70006003400591df000a088c1fc8011004a0cdc0998eb90146067424a80508023000c05b8098801b21e400780f909da0092005c2150c12042a004c0a3016d000e001800b0ca2002443c80f7001a02442ed800f2ede162c3028069012a59e44d6821501f60432005c009000603dc2ed8879010a033c006800f2ede181408980c7042a00ba001c00900360064001800b00dd000e75e801900120044001800b018d00461b381148007006400880030115004600e836700320024008400b81163af43268005066e002a008c08b1d7a004432680050bb6318c0058e4f00fe0cba008c03d042a3af443c808501c21b94033800d1fd22f6c12482b72ed60772001c03d000601f403a80108007004c00180b3015e004200ec36b06ce002443c8019001a0074002938b0c9a0214045803d0eb615f40098003016605b4057889919360854065401d85e6002443c8ebd003649140cf82150ca603ca00ccebd0036014c00488790032021403b864d000a00348ef924506ce0fdc10a976b0fc2092413d81312b36559a00cc0190012006c07180e701de1934002800d00f601249228b21021a0854baf8ec88033002400c887900421934002807b0039008605380c28033003416b815a8013005c43c809d00660d9c051802110f23af400d83a101ea08ec0868009005600b400c807526fe00d403e8c9b0cce094c15a402d80a6043401682d7001900b601680050bae02a408c8040806b031400c8a5501f900ce01680050c9e0132010c06b0dca00b400282090c9e21e411d810d0bae0084007808f013601a404a807101221b3400682d714463d6c0198097023200f406280d7022e034a019c8790122003c0348541252203047174021805a00cc03f80212e66288ca268ff31d6900ce2f4973319ee1904844402f9fd209a45ed401fad9605cc019801f005e0aba00fc01f02e6088cb65802f066600d40b996cb1d7a015a01ac1732d96000401796cb066a05cc43c80f50742041c78d4033b0425b2c43c80eb0216088c9cb96cb005e0cbc00083a101ea3c6a017c02f006600bc01a841318c500d601a802f2a520d9401b4035806a04e401a802f083e527201ac02f18c6133c0178c070a7a02346cb84130192501a017c02f0a7e4002017c111026200140008137027200bc04090d71cc65a64492808f214603a2017c111027204dc040800101ee00d4a94840307ee00bc731403580d6000408886e50102133c0858223066e21e46f080350ebe14ec21f810900da14a418a8f1a806b0014023804d00a202fc054402f800a249402f80f10c5603a2014c1d90309009e02e857b001a009c049800713d6194c0068031014601ac05e8ca91f29001e003805d0d9a1b3c0868b970161009e01380ab0179009e1b6809301710076072864d0ca2001404b92452ed62eec55d400f803621e401f800f0003012c00d8361000a024c0008029004e21e400e86fd00b2042c0178c3d157500be32781390dfa30f435c86fd0ea621bca4f88ab10a6017406685812762028422c84772fa601cc88b4027804e000443c801d007e00bc01a86ad05be3f142f096792fa6198412e83ed2c2100d60008027003a21e401f802f0169009e0868093000200a4027804b000a193c35c836110f2009c00e86fd1156214c017803b0082132404e86cd273a00d467d82d3028500d604980050096010c55d402f806a00e42f4802e8077024c0008029000a012c027801d0dfa009c1f985e700b600ec55d405b94065bb201dc093000200a4002804b009e007437e939b116e0174764962b007500060008059808200140258043008d0006027809310f200fc26795b500021cdc0804029816e006c08181270051013e01283a5003a010437e8093000a012c0548161008d00ee0588371017900be01d825f20c2192425887ee80530d8402c802f158e0d8402c8029023e29a4b42400186c2557439b83f3024a000408f404b80360132021c64f003a1bf42b98219002a336200ec059003900fe4f18026803b21e400e809f01a2036c06e80df004e021c05588f6803b0d840308879007e02ac00e811f0052012c359804306aa0d6401d82ab16c5012e1b0804b0052047c00d800301ae170c2e380c50346068402d92c30176354401d970f023a029411a802480971abc35888ff01ad0076044801c807f0d840308879009600fc059808701ae12dc78b404b86c209741ac83570d62584a01fc02906c2047c02581a30342016c6a88fc500760d6401f8043023a18c40e880d7004a041432080790a1605d411a404b8096021c0e291348097012c1b0804f021e03541b080831ee24752041cf7106ad013e07682790386234c001404b83ca16da014c04f015a035a00dc879014e006a00ec03d0005006e0908361023605b4041801d0036) (ReplayFast.packedGroup 2 0xb96a5003e01ac0238001000e001405b80031cb20854922810a800f000405b800b0006003c0038062800b000c0058001016e0014003c1ab0049001600d80450022018a000c041008a556c0018001001e001406680070ae60024032956d031e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37630 : (runProg 6 (evenMask 217) (s37630,get4 s37630 0) p37630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [12] [57, 60] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  intro h20 h28 h30 h36 h64 h76 h78 h84 h90 h104 h107 h110 h116 h117 h118 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u43 := (R u107 Z2189 107)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s37630 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3611,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),Z4708,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1739,(R Z5371 u90 90),Z1739,Z1739⟩,⟨Z2596,Z6518,Z2596,Z2596⟩⟩,⟨⟨(R (R Z166 u20 20) u36 36),Z3822,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z1124 u118 118),(R Z4867 u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1937,Z5516,Z1937,Z1937⟩,⟨(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),Z6955,(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2925 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4139 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1368,(R (R (R Z5127 u20 20) u36 36) u84 84),Z1368,Z1368⟩,⟨(R Z2188 u110 110),(R Z5662 u36 36),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u62 Z3181 62),(R Z7413 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u78 Z635 78),Z4330,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1579,Z5242,Z1579,Z1579⟩,⟨Z2404,Z5856,Z2404,Z2404⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4767 u20 20) u76 76) u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1759,(R Z5406 u90 90),Z1759,Z1759⟩,⟨Z2655,(R Z6738 u28 28),Z2655,Z2655⟩⟩,⟨⟨Z247,Z3866,Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R Z5065 u20 20) u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),Z5545,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2949 121),(R Z7000 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4170 u20 20) u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R Z5150 u20 20) u84 84),Z1389,Z1389⟩,⟨(R u107 Z2235 107),(R Z5697 u36 36),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z3244,(R Z7568 u28 28),Z3244,Z3244⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4418,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1601,Z5285,Z1601,Z1601⟩,⟨(R u107 Z2440 107),(R Z6062 u28 28),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3446⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z966 u84 84),(R (R Z4793 u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u107 Z1808 107),Z5441,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u117 Z2764 117),(R Z6844 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5086 u20 20) u84 84) u90 90),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R Z2054 u56 56),(R Z5596 u36 36),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7112,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z499,Z4221,Z499,Z499⟩,⟨(R Z1470 u30 30),(R (R Z5182 u20 20) u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u107 Z2273 107),Z5736,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7683 u116 116),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u71 Z736 71),Z4523,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1642,(R Z5320 u90 90),Z1642,Z1642⟩,⟨(R Z2480 u64 64),Z6202,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1070,(R (R Z4826 u36 36) u76 76),Z1070,Z1070⟩,⟨(R Z1897 u53 53),Z5468,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6897,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4023 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),(R (R Z5105 u20 20) u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2136,Z5627,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7249 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z555,(R Z4271 u90 90),Z555,Z555⟩,⟨(R u126 (R u78 Z1536 78) 126),Z5212,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨Z2332,Z5782,Z2332,Z2332⟩,⟨Z3351,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R Z782 u14 14),Z4623,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u1 Z1666 1),(R Z5344 u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6363 u28 28),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3615,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z849 65),(R (R (R (R Z4752 u20 20) u76 76) u84 84) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1744,(R Z5376 u90 90),Z1744,Z1744⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6546 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨(R Z190 u84 84),Z3830,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1128 u118 118),(R Z4887 u76 76),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1950,(R Z5525 u36 36),Z1950,Z1950⟩,⟨(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),Z6976,(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2930 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4150 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1373,(R (R (R Z5132 u20 20) u36 36) u84 84),Z1373,Z1373⟩,⟨(R u107 Z2220 107),(R Z5667 u36 36),(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨(R u126 Z3200 126),(R Z7446 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z651,Z4347,Z651,Z651⟩,⟨Z1583,(R Z5257 u36 36),Z1583,Z1583⟩,⟨(R Z2426 u43 43),Z5970,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3661,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z915 u90 90),(R Z4774 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1763,(R Z5419 u36 36),Z1763,Z1763⟩,⟨Z2659,Z6755,Z2659,Z2659⟩⟩,⟨⟨(R Z271 u14 14),Z3875,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨(R u71 Z1167 71),(R (R Z5071 u20 20) u84 84),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),Z5564,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2955 121),Z7044,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4183 u20 20) u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5156 u20 20) u84 84),Z1393,Z1393⟩,⟨(R u107 Z2239 107),Z5710,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3254,(R Z7590 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z705,Z4450,Z705,Z705⟩,⟨Z1605,Z5293,Z1605,Z1605⟩,⟨Z2454,Z6090,Z2454,Z2454⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z4799 u76 76),Z1023,Z1023⟩,⟨Z1853,(R Z5448 u36 36),Z1853,Z1853⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6885,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3986 u76 76) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1222,(R (R (R Z5090 u20 20) u36 36) u84 84),Z1222,Z1222⟩,⟨(R u57 Z2089 57),Z5601,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3020 57),(R Z7134 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4246,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1479,(R Z5194 u90 90),Z1479,Z1479⟩,⟨Z2280,Z5746,Z2280,Z2280⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z7734 u28 28),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u71 Z745 71),Z4528,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z5327 u90 90),Z1649,Z1649⟩,⟨Z2499,Z6246,Z2499,Z2499⟩,Z3525⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3762,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1080,(R (R Z4839 u36 36) u76 76),Z1080,Z1080⟩,⟨(R u117 Z1903 117),Z5488,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 Z2856 120),Z6905,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4032 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1296,(R (R Z5110 u20 20) u84 84),Z1296,Z1296⟩,⟨Z2151,Z5636,Z2151,Z2151⟩,⟨(R Z3092 u64 64),Z7261,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z564,(R Z4291 u90 90),Z564,Z564⟩,⟨Z1553,Z5222,Z1553,Z1553⟩,⟨(R (R Z2342 u110 110) u125 125),Z5821,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3357,(R (R Z7766 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨Z794,Z4628,Z794,Z794⟩,⟨(R u65 Z1694 65),(R (R Z5352 u36 36) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6378,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3620,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z856 65),(R (R (R (R Z4756 u20 20) u36 36) u76 76) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1751,(R Z5390 u90 90),Z1751,Z1751⟩,⟨Z2620,(R (R Z6562 u28 28) u116 116),Z2620,Z2620⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3854,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),(R Z4903 u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),(R Z5531 u36 36),(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2941 57),Z6988,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R Z4161 u20 20) u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1377,(R (R Z5138 u20 20) u84 84),Z1377,Z1377⟩,⟨(R u107 Z2224 107),(R Z5681 u36 36),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3211,Z7457,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z683 78),Z4379,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1589,Z5266,Z1589,Z1589⟩,⟨Z2430,Z6018,Z2430,Z2430⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z938 u20 20),(R Z4779 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1788 u36 36),Z5425,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2665,Z6784,Z2665,Z2665⟩⟩,⟨⟨Z289,Z3879,Z289,Z289⟩,⟨(R u71 Z1174 71),(R (R (R Z5075 u20 20) u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2019 71),Z5576,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2962 121),Z7062,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z440,(R Z4191 u90 90),Z440,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5170 u20 20) u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2254,Z5716,Z2254,Z2254⟩,⟨(R Z3258 u125 125),(R Z7594 u28 28),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4482 u36 36),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5302,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6130 u28 28),Z2461,Z2461⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1049 u53 53),(R Z4812 u76 76),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R (R Z1867 u104 104) u116 116),Z5454,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u62 Z2792 62),Z6889,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z318 71),(R Z3997 u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1229 u84 84),(R (R Z5095 u20 20) u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 Z2115 121),Z5609,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3033 57),(R Z7158 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4254 u90 90),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1490,(R Z5200 u90 90),Z1490,Z1490⟩,⟨Z2299,Z5766,Z2299,Z2299⟩,⟨Z3322,(R (R Z7739 u28 28) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z751 71),Z4559,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1653,(R Z5332 u90 90),Z1653,Z1653⟩,⟨(R (R Z2504 u104 104) u110 110),Z6294,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,Z3545⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3780,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1101 u30 30),(R (R Z4844 u36 36) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u117 Z1914 117),Z5498,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 Z2860 120),(R Z6922 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4126 u20 20) u84 84) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5116 u20 20) u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2161,Z5646,Z2161,Z2161⟩,⟨Z3116,(R Z7322 u28 28),Z3116,Z3116⟩⟩,⟨⟨(R Z621 u14 14),(R Z4308 u90 90),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1560,Z5227,Z1560,Z1560⟩,⟨(R u62 Z2351 62),Z5830,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3375⟩,⟨⟨Z804,Z4647,Z804,Z804⟩,⟨(R u65 Z1703 65),(R (R Z5357 u36 36) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,(R Z6394 u116 116),Z2573,Z2573⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3637,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z882,(R (R (R Z4761 u20 20) u76 76) u84 84),Z882,Z882⟩,⟨Z1755,(R Z5397 u90 90),Z1755,Z1755⟩,⟨Z2635,(R Z6610 u104 104),Z2635,Z2635⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3861,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R (R Z5060 u20 20) u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5540,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2945 57),(R (R Z6996 u28 28) u104 104),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4165 u20 20) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,(R (R Z5143 u20 20) u84 84),Z1384,Z1384⟩,⟨(R u107 Z2230 107),(R Z5688 u36 36),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3234 u64 64),Z7518,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z690 78),Z4399,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1594,Z5271,Z1594,Z1594⟩,⟨Z2435,Z6031,Z2435,Z2435⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z943,(R (R (R Z4787 u36 36) u76 76) u90 90),Z943,Z943⟩,⟨(R u107 Z1793 107),Z5432,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),(R Z6819 u28 28),(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩⟩,⟨⟨(R u78 Z293 78),Z3883,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1184,(R (R (R Z5080 u20 20) u84 84) u90 90),Z1184,Z1184⟩,⟨Z2032,(R Z5588 u36 36),Z2032,Z2032⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7085 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u78 Z484 78),Z4204,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1447,(R (R Z5176 u20 20) u84 84),Z1447,Z1447⟩,⟨(R (R Z2267 u36 36) u43 43),Z5730,(R (R Z2267 u36 36) u43 43),(R (R Z2267 u36 36) u43 43)⟩,⟨(R u126 Z3291 126),(R Z7628 u116 116),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4506 u36 36),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1637,(R Z5314 u90 90),Z1637,Z1637⟩,⟨Z2472,Z6174,Z2472,Z2472⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3752,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u117 Z1058 117),(R Z4819 u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,Z5462,Z1871,Z1871⟩,⟨(R (R Z2848 u53 53) u56 56),Z6893,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4006 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1248 57),(R (R Z5101 u20 20) u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5615,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 Z3048 121),Z7198,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z548,(R Z4260 u90 90),Z548,Z548⟩,⟨(R Z1498 u125 125),Z5208,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2318,Z5772,Z2318,Z2318⟩,⟨Z3333,(R Z7753 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z777,Z4583,Z777,Z777⟩,⟨Z1657,(R Z5339 u90 90),Z1657,Z1657⟩,⟨(R u121 Z2535 121),(R Z6342 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3550⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1107,(R Z4854 u76 76),Z1107,Z1107⟩,⟨Z1928,Z5510,Z1928,Z1928⟩,⟨(R u117 Z2865 117),Z6934,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4131 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1363 u28 28),(R (R Z5121 u20 20) u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2183 u110 110),(R Z5656 u36 36),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3121 u116 116),Z7339,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u78 Z628 78),Z4315,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1566,Z5236,Z1566,Z1566⟩,⟨(R u62 Z2362 62),Z5842,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3384⟩,⟨⟨(R u1 Z817 1),Z4687,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5365 u90 90),Z1729,Z1729⟩,⟨Z2582,(R Z6442 u116 116),Z2582,Z2582⟩,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3612,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z843 65),Z4730,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1740,(R Z5372 u90 90),Z1740,Z1740⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6534 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z180,Z3823,Z180,Z180⟩,⟨(R Z1125 u118 118),(R Z4877 u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1939,Z5519,Z1939,Z1939⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6958,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z4142 u20 20) u36 36) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1369,(R (R (R Z5128 u20 20) u36 36) u84 84),Z1369,Z1369⟩,⟨(R u107 Z2216 107),(R Z5664 u36 36),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3182 62),(R Z7418 u104 104),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z638,Z4331,Z638,Z638⟩,⟨Z1580,Z5245,Z1580,Z1580⟩,⟨Z2409,Z5891,Z2409,Z2409⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4768 u76 76) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1760,(R Z5411 u90 90),Z1760,Z1760⟩,⟨Z2656,Z6744,Z2656,Z2656⟩⟩,⟨⟨(R Z268 u14 14),Z3868,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1161 71),(R (R Z5066 u20 20) u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z5549,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2951 121),(R Z7025 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4171 u20 20) u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R (R Z5151 u20 20) u84 84),Z1390,Z1390⟩,⟨(R u107 Z2236 107),(R Z5701 u36 36),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3245,(R Z7578 u28 28),Z3245,Z3245⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4419,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1602,Z5286,Z1602,Z1602⟩,⟨(R u107 Z2444 107),Z6070,(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z967 u84 84),(R (R Z4794 u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1814,(R Z5444 u36 36),Z1814,Z1814⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6846 u28 28) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z308 7),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1210,(R (R (R Z5087 u20 20) u84 84) u90 90),Z1210,Z1210⟩,⟨(R (R Z2055 u36 36) u56 56),(R Z5597 u36 36),(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7128 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z514,Z4223,Z514,Z514⟩,⟨(R Z1471 u30 30),(R (R Z5185 u20 20) u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u107 Z2274 107),Z5737,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u126 Z3302 126),(R Z7688 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z739 71),Z4524,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R Z5322 u90 90),Z1643,Z1643⟩,⟨Z2486,Z6218,Z2486,Z2486⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R Z4832 u76 76),Z1076,Z1076⟩,⟨Z1899,Z5471,Z1899,Z1899⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6898,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4026 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R (R Z5107 u20 20) u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2140,Z5630,Z2140,Z2140⟩,⟨(R u121 Z3059 121),(R Z7250 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z557,(R Z4275 u90 90),Z557,Z557⟩,⟨(R u126 Z1541 126),Z5215,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2334,Z5788,Z2334,Z2334⟩,⟨Z3352,(R Z7763 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z783,Z4624,Z783,Z783⟩,⟨(R u1 Z1672 1),(R Z5345 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3616,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1746,(R Z5377 u90 90),Z1746,Z1746⟩,⟨Z2613,(R (R Z6550 u28 28) u104 104),Z2613,Z2613⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3833,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1129,(R Z4888 u76 76),Z1129,Z1129⟩,⟨Z1957,(R Z5526 u36 36),Z1957,Z1957⟩,⟨(R u57 Z2938 57),Z6978,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4151 u20 20) u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1374,(R (R (R Z5133 u20 20) u36 36) u84 84),Z1374,Z1374⟩,⟨(R u107 Z2221 107),(R Z5670 u36 36),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3203 126),(R Z7449 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u78 Z679 78),Z4362,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1585,Z5258,Z1585,Z1585⟩,⟨(R Z2427 u43 43),Z5974,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3663,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4776 u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1764,Z5420,Z1764,Z1764⟩,⟨(R Z2660 u116 116),Z6760,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z286,Z3876,Z286,Z286⟩,⟨(R u71 Z1169 71),(R (R Z5072 u20 20) u84 84),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),Z5565,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2956 121),Z7049,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4184 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,(R (R Z5165 u20 20) u84 84),Z1427,Z1427⟩,⟨(R u107 Z2240 107),Z5711,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3255,(R Z7591 u28 28),Z3255,Z3255⟩⟩,⟨⟨(R u7 Z707 7),Z4462,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1606,Z5296,Z1606,Z1606⟩,⟨Z2455,Z6102,Z2455,Z2455⟩,Z3471⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3732,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1044,(R Z4800 u76 76),Z1044,Z1044⟩,⟨Z1859,(R Z5449 u36 36),Z1859,Z1859⟩,⟨(R (R u117 Z2771 117) u125 125),Z6886,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u7 Z315 7),(R Z3990 u76 76),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u120 Z1223 120),(R (R Z5091 u20 20) u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2091 57),Z5603,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z3022 57),Z7138,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z519 u43 43),Z4247,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1484,(R Z5195 u90 90),Z1484,Z1484⟩,⟨Z2285,Z5752,Z2285,Z2285⟩,⟨(R u126 Z3306 126),(R (R Z7736 u28 28) u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z746 71),Z4531,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1650,(R (R Z5328 u36 36) u90 90),Z1650,Z1650⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6254 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z3528⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3763,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1082,(R (R Z4841 u36 36) u76 76),Z1082,Z1082⟩,⟨(R u117 Z1905 117),Z5489,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u120 Z2857 120),Z6918,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4042 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5113 u20 20) u84 84),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2157,Z5637,Z2157,Z2157⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7288 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4294 u90 90),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1554,(R Z5223 u36 36),Z1554,Z1554⟩,⟨(R (R Z2344 u110 110) u125 125),Z5822,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3359,(R Z7792 u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z798 78),Z4642,(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R u65 Z1695 65),(R (R Z5353 u36 36) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2560,(R Z6382 u104 104),Z2560,Z2560⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z859,(R (R (R Z4757 u20 20) u76 76) u84 84),Z859,Z859⟩,⟨Z1752,(R Z5391 u90 90),Z1752,Z1752⟩,⟨Z2623,(R (R Z6563 u28 28) u116 116),Z2623,Z2623⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3858,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5057 u20 20) u84 84) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1975 u110 110) u118 118),Z5532,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨(R u57 Z2942 57),(R Z6992 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z387,(R (R Z4162 u20 20) u84 84),Z387,Z387⟩,⟨Z1378,(R (R Z5140 u20 20) u84 84),Z1378,Z1378⟩,⟨(R u107 Z2225 107),(R Z5682 u36 36),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3231,(R Z7491 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z684 78),Z4380,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1590,Z5267,Z1590,Z1590⟩,⟨Z2431,(R Z6022 u116 116),Z2431,Z2431⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z940 u20 20),(R Z4782 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1789 u36 36) u43 43),Z5426,(R (R Z1789 u36 36) u43 43),(R (R Z1789 u36 36) u43 43)⟩,⟨Z2668,Z6789,Z2668,Z2668⟩⟩,⟨⟨(R u78 Z290 78),Z3880,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5076 u20 20) u36 36) u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2021 71),Z5579,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),(R Z7072 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z456,Z4195,Z456,Z456⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5171 u20 20) u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2255,Z5725,Z2255,Z2255⟩,⟨(R Z3259 u125 125),(R (R Z7595 u28 28) u116 116),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4485 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5306,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z6150 u104 104),Z2463,Z2463⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u117 Z1053 117),(R Z4813 u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1868 u116 116),Z5456,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2825,Z6890,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R Z3998 u76 76),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1235,(R (R Z5096 u20 20) u84 84),Z1235,Z1235⟩,⟨(R u121 Z2117 121),Z5610,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3045 121),(R Z7168 u116 116),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4255 u90 90),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R Z1495 u125 125),(R Z5203 u90 90),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2302,Z5767,Z2302,Z2302⟩,⟨Z3323,(R Z7744 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z754,Z4567,Z754,Z754⟩,⟨Z1654,(R Z5333 u90 90),Z1654,Z1654⟩,⟨(R (R Z2506 u104 104) u110 110),(R Z6310 u28 28),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,Z3546⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3782,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1103,(R (R Z4847 u36 36) u76 76),Z1103,Z1103⟩,⟨Z1919,Z5502,Z1919,Z1919⟩,⟨(R u117 Z2862 117),Z6925,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4127 u20 20) u84 84) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1341,(R (R Z5117 u20 20) u84 84),Z1341,Z1341⟩,⟨Z2162,Z5652,Z2162,Z2162⟩,⟨(R Z3118 u116 116),Z7335,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z624 u14 14),(R Z4310 u90 90),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨Z1562,Z5228,Z1562,Z1562⟩,⟨(R u62 Z2354 62),Z5831,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3376⟩,⟨⟨(R Z809 u76 76),Z4651,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1704 65),(R (R Z5361 u36 36) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,(R Z6409 u28 28),Z2576,Z2576⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R (R Z4762 u20 20) u76 76) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,(R Z5398 u90 90),Z1756,Z1756⟩,⟨Z2637,(R (R Z6682 u104 104) u116 116),Z2637,Z2637⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3862,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5061 u20 20) u36 36) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),Z5541,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2946 57),(R Z6997 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4166 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1385,(R (R Z5146 u20 20) u84 84),Z1385,Z1385⟩,⟨(R u107 Z2232 107),(R Z5691 u36 36),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3235 u64 64),(R Z7522 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z692 78),Z4414,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1595,Z5272,Z1595,Z1595⟩,⟨Z2437,Z6038,Z2437,Z2437⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3692,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z958,(R (R Z4789 u76 76) u90 90),Z958,Z958⟩,⟨Z1797,Z5433,Z1797,Z1797⟩,⟨(R u117 Z2757 117),(R Z6839 u28 28),(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z296,Z3885,Z296,Z296⟩,⟨Z1196,(R (R (R Z5081 u20 20) u84 84) u90 90),Z1196,Z1196⟩,⟨Z2045,(R Z5590 u36 36),Z2045,Z2045⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4211,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1459,(R (R Z5177 u20 20) u84 84),Z1459,Z1459⟩,⟨(R u107 Z2269 107),Z5731,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7639,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4510 u36 36),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1638,(R (R Z5315 u36 36) u90 90),Z1638,Z1638⟩,⟨(R Z2475 u64 64),Z6178,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3753,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1062 117),(R Z4820 u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1893,Z5465,Z1893,Z1893⟩,⟨(R (R Z2849 u53 53) u56 56),Z6894,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4010 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1253 57),(R (R Z5102 u20 20) u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z5616,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3055 121),(R Z7200 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z550,(R Z4262 u90 90),Z550,Z550⟩,⟨(R Z1499 u125 125),Z5209,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2319,Z5773,Z2319,Z2319⟩,⟨Z3337,(R Z7755 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z778,Z4584,Z778,Z778⟩,⟨Z1658,(R (R Z5340 u36 36) u90 90),Z1658,Z1658⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6350,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3551⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3800,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1108,(R Z4857 u76 76),Z1108,Z1108⟩,⟨Z1931,Z5511,Z1931,Z1931⟩,⟨(R u117 Z2866 117),Z6947,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4134 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1364 u28 28),(R (R Z5122 u20 20) u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2185 u110 110),(R Z5657 u36 36),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7356 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u78 Z629 78),(R Z4322 u36 36),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1571,Z5237,Z1571,Z1571⟩,⟨(R u62 Z2365 62),Z5845,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3385⟩,⟨⟨(R u1 Z823 1),Z4688,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R Z5366 u90 90),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2584,(R Z6454 u28 28),Z2584,Z2584⟩,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),Z4731,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1741,(R Z5374 u90 90),Z1741,Z1741⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6538 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3824,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1126 u118 118),(R Z4883 u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1940,(R Z5521 u36 36),Z1940,Z1940⟩,⟨(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R Z6961 u28 28),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120),(R u120 (R (R (R Z2927 u104 104) u116 116) u118 118) 120)⟩⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4144 u20 20) u36 36) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1370,(R (R (R Z5130 u20 20) u36 36) u84 84),Z1370,Z1370⟩,⟨(R u107 Z2217 107),(R Z5665 u36 36),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨(R u62 Z3191 62),(R Z7444 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z641,Z4339,Z641,Z641⟩,⟨Z1581,Z5246,Z1581,Z1581⟩,⟨Z2411,Z5958,Z2411,Z2411⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3649,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z913 u84 84),(R (R Z4772 u36 36) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1761,(R Z5417 u90 90),Z1761,Z1761⟩,⟨Z2657,(R Z6746 u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z269 u14 14),Z3873,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u71 Z1163 71),(R (R Z5067 u20 20) u84 84),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),Z5550,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2952 121),(R Z7032 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4172 u20 20) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R Z5152 u20 20) u84 84),Z1391,Z1391⟩,⟨(R u107 Z2237 107),(R Z5707 u36 36),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3246,(R Z7588 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4422 u36 36),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1603,Z5287,Z1603,Z1603⟩,⟨(R u107 Z2446 107),Z6078,(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z968 u84 84),(R (R Z4797 u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R Z5446 u36 36),Z1846,Z1846⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6852,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u120 Z1212 120),(R (R Z5088 u20 20) u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R Z2056 u36 36) u56 56),Z5598,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨Z3018,(R (R Z7132 u28 28) u104 104),Z3018,Z3018⟩⟩,⟨⟨(R Z515 u43 43),Z4227,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5186 u20 20) u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2276 107),Z5741,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u126 Z3303 126),(R Z7693 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z740 71),Z4525,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1644,(R Z5325 u90 90),Z1644,Z1644⟩,⟨Z2487,(R Z6226 u116 116),Z2487,Z2487⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R Z4837 u76 76),Z1077,Z1077⟩,⟨(R u117 Z1900 117),Z5472,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6899 u116 116),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4027 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R (R Z5108 u20 20) u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2145,Z5632,Z2145,Z2145⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7253 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z559,(R Z4283 u90 90),Z559,Z559⟩,⟨(R u126 (R u78 Z1542 78) 126),Z5217,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2336,Z5817,Z2336,Z2336⟩,⟨Z3353,(R (R Z7764 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z787 78),Z4625,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1689 65),(R Z5347 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2548 121),Z6370,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3618,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4754 u20 20) u76 76) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1749,(R Z5380 u90 90),Z1749,Z1749⟩,⟨Z2617,(R Z6554 u28 28),Z2617,Z2617⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3835,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z4893 u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),(R Z5527 u36 36),(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2939 57),(R Z6980 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4152 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1375,(R (R (R Z5136 u20 20) u36 36) u84 84),Z1375,Z1375⟩,⟨(R u107 Z2222 107),(R Z5671 u36 36),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3206 126),(R Z7450 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z680 78),Z4366,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1586,Z5260,Z1586,Z1586⟩,⟨(R u107 Z2428 107),(R Z5990 u28 28),(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3665,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z917,(R Z4777 u76 76),Z917,Z917⟩,⟨Z1765,Z5423,Z1765,Z1765⟩,⟨(R Z2661 u116 116),(R Z6762 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3877,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u71 Z1171 71),(R (R (R Z5073 u20 20) u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2016 71),Z5566,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2957 121),(R Z7051 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4186 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5166 u20 20) u84 84),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2241 107),Z5712,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3256,(R (R Z7592 u28 28) u104 104),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z710 7),Z4466,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1614,Z5297,Z1614,Z1614⟩,⟨Z2458,Z6110,Z2458,Z2458⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1046 u53 53),(R (R Z4801 u36 36) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5452 u36 36),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u62 Z2789 62),Z6887,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z316 7),(R Z3994 u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1224 120),(R (R Z5092 u20 20) u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2093 57),Z5606,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z3029 57),Z7141,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z531,Z4248,Z531,Z531⟩,⟨Z1485,(R Z5197 u90 90),Z1485,Z1485⟩,⟨(R Z2294 u76 76),Z5761,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3318,(R Z7737 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z748 71),Z4546,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1651,(R Z5329 u90 90),Z1651,Z1651⟩,⟨(R (R Z2502 u104 104) u110 110),Z6270,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,Z3530⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1088,(R (R Z4842 u36 36) u76 76),Z1088,Z1088⟩,⟨(R u117 Z1909 117),Z5492,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2858 120),Z6919,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4043 u76 76),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5114 u20 20) u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2159,Z5642,Z2159,Z2159⟩,⟨(R (R Z3094 u28 28) u64 64),Z7295,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z599,(R Z4306 u90 90),Z599,Z599⟩,⟨Z1557,Z5224,Z1557,Z1557⟩,⟨(R (R Z2345 u110 110) u125 125),Z5823,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3372⟩,⟨⟨(R u78 Z799 78),Z4643,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u65 Z1698 65),(R (R Z5355 u36 36) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2566,Z6386,Z2566,Z2566⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R (R Z4758 u20 20) u76 76) u84 84),Z864,Z864⟩,⟨Z1753,(R Z5392 u90 90),Z1753,Z1753⟩,⟨Z2629,(R Z6566 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3859,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R (R Z5058 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1976 u104 104) u110 110) u118 118),Z5534,(R (R (R Z1976 u104 104) u110 110) u118 118),(R (R (R Z1976 u104 104) u110 110) u118 118)⟩,⟨(R u57 Z2943 57),(R Z6994 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4163 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,(R (R Z5141 u20 20) u84 84),Z1379,Z1379⟩,⟨(R u107 Z2226 107),(R Z5686 u36 36),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),Z7506,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z686 78),Z4383,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1591,Z5269,Z1591,Z1591⟩,⟨(R u107 Z2433 107),Z6029,(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3428⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z941 u20 20),(R Z4783 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z1790 u36 36) u43 43),Z5429,(R (R Z1790 u36 36) u43 43),(R (R Z1790 u36 36) u43 43)⟩,⟨(R (R Z2687 u36 36) u56 56),(R Z6791 u116 116),(R (R Z2687 u36 36) u56 56),(R (R Z2687 u36 36) u56 56)⟩⟩,⟨⟨(R u78 Z291 78),Z3881,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1177,(R (R (R Z5077 u20 20) u84 84) u90 90),Z1177,Z1177⟩,⟨(R u71 Z2022 71),Z5580,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7078,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z462 u14 14),Z4199,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5172 u20 20) u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2258,Z5726,Z2258,Z2258⟩,⟨(R Z3260 u125 125),(R Z7596 u28 28),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4486 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1633,Z5312,Z1633,Z1633⟩,⟨Z2465,Z6158,Z2465,Z2465⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3741,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1054,(R (R Z4814 u36 36) u76 76),Z1054,Z1054⟩,⟨(R (R Z1869 u104 104) u116 116),Z5457,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨Z2842,(R Z6891 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4002 u36 36) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1239 57),(R (R Z5097 u20 20) u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2119 121),Z5611,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3046 121),(R Z7192 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4258 u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1496 u125 125),(R Z5206 u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2310,Z5768,Z2310,Z2310⟩,⟨Z3325,(R Z7750 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z758,Z4572,Z758,Z758⟩,⟨Z1655,(R Z5335 u90 90),Z1655,Z1655⟩,⟨Z2507,Z6318,Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3784,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1104,(R (R Z4848 u36 36) u76 76),Z1104,Z1104⟩,⟨Z1924,Z5508,Z1924,Z1924⟩,⟨(R u117 Z2863 117),Z6926,(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4128 u20 20) u84 84) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1358,(R (R Z5119 u20 20) u84 84),Z1358,Z1358⟩,⟨Z2164,(R Z5653 u36 36),Z2164,Z2164⟩,⟨(R Z3119 u116 116),Z7337,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z625,(R Z4311 u90 90),Z625,Z625⟩,⟨Z1563,Z5233,Z1563,Z1563⟩,⟨(R u62 Z2356 62),Z5837,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3380⟩,⟨⟨Z811,Z4667,Z811,Z811⟩,⟨Z1706,(R (R Z5362 u36 36) u90 90),Z1706,Z1706⟩,⟨Z2579,(R Z6410 u28 28),Z2579,Z2579⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z897,(R (R (R Z4763 u20 20) u76 76) u84 84),Z897,Z897⟩,⟨Z1757,(R Z5401 u90 90),Z1757,Z1757⟩,⟨Z2651,Z6713,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3863,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R Z5062 u20 20) u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),Z5543,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2947 57),(R Z6998 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4167 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,(R (R Z5147 u20 20) u84 84),Z1386,Z1386⟩,⟨(R u107 Z2233 107),(R Z5692 u36 36),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3242,(R (R Z7529 u28 28) u116 116),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z695 78),Z4415,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1598,Z5275,Z1598,Z1598⟩,⟨(R u107 Z2438 107),Z6042,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3443⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨Z961,(R (R Z4791 u76 76) u90 90),Z961,Z961⟩,⟨(R u107 Z1799 107),Z5437,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u117 Z2758 117),(R Z6840 u28 28),(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1203 u20 20),(R (R (R Z5082 u20 20) u84 84) u90 90),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2052 u36 36),(R Z5591 u36 36),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7098,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z493,Z4213,Z493,Z493⟩,⟨Z1461,(R (R Z5178 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u107 Z2270 107),Z5732,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u126 Z3293 126),(R Z7643 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z725 7),Z4515,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1639,(R Z5317 u90 90),Z1639,Z1639⟩,⟨(R Z2477 u64 64),Z6186,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u117 Z1064 117),(R Z4824 u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1894 u53 53),Z5466,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2850 u56 56),Z6895,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4018 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1254 57),(R (R (R Z5103 u20 20) u36 36) u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 Z2126 121),Z5625,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7217 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z551,(R Z4264 u90 90),Z551,Z551⟩,⟨(R u126 Z1530 126),(R Z5210 u36 36),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2320,Z5777,Z2320,Z2320⟩,⟨Z3339,(R (R Z7757 u28 28) u116 116),Z3339,Z3339⟩⟩,⟨⟨(R Z779 u14 14),Z4586,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1659,(R Z5341 u90 90),Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z6354,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3563⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3818,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1113,(R Z4862 u76 76),Z1113,Z1113⟩,⟨Z1935,Z5513,Z1935,Z1935⟩,⟨Z2868,Z6950,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4135 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1365 u28 28),(R (R Z5125 u20 20) u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2186,(R Z5658 u36 36),Z2186,Z2186⟩,⟨(R u62 (R u57 Z3130 57) 62),(R (R Z7360 u28 28) u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u78 Z631 78),Z4325,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1574,Z5239,Z1574,Z1574⟩,⟨Z2401,Z5846,Z2401,Z2401⟩,Z3386⟩,⟨⟨(R u1 Z827 1),Z4691,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1735 u36 36),(R Z5367 u90 90),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2585,(R Z6474 u104 104),Z2585,Z2585⟩,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1743,(R Z5375 u90 90),Z1743,Z1743⟩,⟨(R Z2611 u118 118),(R Z6542 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z189 u76 76),Z3825,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1127 u118 118),(R Z4884 u76 76),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1949,(R Z5522 u36 36),Z1949,Z1949⟩,⟨(R u120 (R (R Z2928 u104 104) u118 118) 120),(R Z6972 u28 28),(R u120 (R (R Z2928 u104 104) u118 118) 120),(R u120 (R (R Z2928 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4147 u20 20) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1372,(R (R (R Z5131 u20 20) u36 36) u84 84),Z1372,Z1372⟩,⟨(R u107 Z2219 107),(R Z5666 u36 36),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7445 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z644,Z4340,Z644,Z644⟩,⟨Z1582,(R Z5248 u36 36),Z1582,Z1582⟩,⟨(R Z2423 u43 43),Z5962,(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3651,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4773 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1762,Z5418,Z1762,Z1762⟩,⟨Z2658,(R Z6754 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z270,Z3874,Z270,Z270⟩,⟨(R u71 Z1165 71),(R (R Z5068 u20 20) u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5560,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2953 121),(R Z7043 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4182 u20 20) u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5155 u20 20) u84 84),Z1392,Z1392⟩,⟨(R u107 Z2238 107),Z5709,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3247,(R Z7589 u28 28),Z3247,Z3247⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4440,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1604,Z5291,Z1604,Z1604⟩,⟨Z2451,(R Z6082 u104 104),Z2451,Z2451⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z969,(R (R Z4798 u76 76) u90 90),Z969,Z969⟩,⟨Z1848,(R Z5447 u36 36),Z1848,Z1848⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6884,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u7 Z310 7),(R Z3983 u76 76),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u120 Z1217 120),(R (R Z5089 u20 20) u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2083,Z5600,Z2083,Z2083⟩,⟨(R u57 Z3019 57),(R Z7133 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4231,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1475,(R (R Z5192 u20 20) u84 84),Z1475,Z1475⟩,⟨Z2279,Z5742,Z2279,Z2279⟩,⟨(R u126 (R u120 Z3304 120) 126),(R Z7733 u28 28),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u71 Z742 71),Z4527,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1646,(R Z5326 u90 90),Z1646,Z1646⟩,⟨Z2490,Z6238,Z2490,Z2490⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3760,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,(R (R Z4838 u36 36) u76 76),Z1079,Z1079⟩,⟨Z1902,Z5482,Z1902,Z1902⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6900,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4030 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R (R Z5109 u20 20) u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2149,Z5633,Z2149,Z2149⟩,⟨Z3071,(R (R Z7255 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z561,(R Z4286 u90 90),Z561,Z561⟩,⟨(R u126 (R u78 Z1546 78) 126),Z5221,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2339,Z5818,Z2339,Z2339⟩,⟨Z3355,(R Z7765 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z788 78),Z4627,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1692 65),(R Z5350 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6374,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z854 65),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1750,(R Z5381 u90 90),Z1750,Z1750⟩,⟨Z2619,(R Z6558 u28 28),Z2619,Z2619⟩⟩,⟨⟨Z194,Z3837,Z194,Z194⟩,⟨(R u7 Z1135 7),(R Z4897 u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5530 u36 36),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z2940 57),Z6981,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4159 u20 20) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1376,(R (R (R Z5137 u20 20) u36 36) u84 84),Z1376,Z1376⟩,⟨(R u107 Z2223 107),(R Z5680 u36 36),(R u107 Z2223 107),(R u107 Z2223 107)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R (R Z7451 u28 28) u116 116),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4374 u36 36),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1588,Z5261,Z1588,Z1588⟩,⟨Z2429,(R Z6010 u104 104),Z2429,Z2429⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z935,(R Z4778 u76 76),Z935,Z935⟩,⟨(R (R Z1787 u36 36) u43 43),Z5424,(R (R Z1787 u36 36) u43 43),(R (R Z1787 u36 36) u43 43)⟩,⟨(R Z2663 u116 116),(R Z6783 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u78 Z288 78),Z3878,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u71 Z1172 71),(R (R (R Z5074 u20 20) u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2018 71),Z5570,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2961 121),Z7056,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z436,(R (R Z4187 u20 20) u84 84),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5167 u20 20) u84 84),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2242,Z5715,Z2242,Z2242⟩,⟨Z3257,(R Z7593 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z713 7),(R Z4474 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5301,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6114,Z2459,Z2459⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u53 53),(R Z4802 u76 76),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R Z1866 u104 104),(R Z5453 u36 36),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u62 Z2790 62),Z6888,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z317 7),(R Z3995 u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1228 120),(R (R Z5094 u20 20) u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5607,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3031 57),Z7155,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u107 Z532 107),Z4252,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1487,(R Z5198 u90 90),Z1487,Z1487⟩,⟨Z2295,Z5762,Z2295,Z2295⟩,⟨Z3319,(R Z7738 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z749 71),Z4547,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1652,(R Z5330 u90 90),Z1652,Z1652⟩,⟨(R Z2503 u110 110),Z6278,(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3778,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z4843 u36 36) u76 76),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u117 Z1911 117),Z5493,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 Z2859 120),Z6920,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z334,(R Z4046 u76 76),Z334,Z334⟩,⟨(R Z1312 u28 28),(R (R (R Z5115 u20 20) u36 36) u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2160,Z5645,Z2160,Z2160⟩,⟨(R (R Z3097 u28 28) u64 64),Z7314,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4307 u90 90),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1558,Z5225,Z1558,Z1558⟩,⟨(R (R Z2346 u110 110) u125 125),Z5827,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3373⟩,⟨⟨(R u78 Z800 78),Z4646,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u65 Z1701 65),(R (R Z5356 u36 36) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2572,Z6390,Z2572,Z2572⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3635,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z873,(R (R (R Z4760 u20 20) u76 76) u84 84),Z873,Z873⟩,⟨Z1754,(R Z5396 u90 90),Z1754,Z1754⟩,⟨Z2632,Z6586,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3860,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5059 u20 20) u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5535,Z1977,Z1977⟩,⟨(R u57 Z2944 57),(R Z6995 u28 28),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4164 u20 20) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1381,(R (R Z5142 u20 20) u84 84),Z1381,Z1381⟩,⟨(R u107 Z2228 107),(R Z5687 u36 36),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3233 u64 64),Z7508,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4391,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1592,Z5270,Z1592,Z1592⟩,⟨(R u107 Z2434 107),Z6030,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3430⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z942 u20 20),(R (R Z4785 u76 76) u90 90),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1791 u43 43),(R Z5431 u36 36),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),(R Z6808 u28 28),(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩⟩,⟨⟨Z292,Z3882,Z292,Z292⟩,⟨Z1182,(R (R (R Z5078 u20 20) u84 84) u90 90),Z1182,Z1182⟩,⟨(R u71 Z2023 71),Z5586,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7080 u116 116),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u78 Z473 78),Z4200,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5173 u20 20) u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2261,Z5727,Z2261,Z2261⟩,⟨(R Z3261 u125 125),Z7601,(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4494 u36 36),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1635,(R Z5313 u90 90),Z1635,Z1635⟩,⟨Z2467,(R Z6162 u116 116),Z2467,Z2467⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3750,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u117 Z1056 117),(R Z4816 u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z1870 u104 104) u116 116),Z5459,(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨Z2843,Z6892,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4004 u36 36) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u57 Z1242 57),(R (R Z5100 u20 20) u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5612,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7193,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z547,(R Z4259 u90 90),Z547,Z547⟩,⟨(R Z1497 u125 125),(R Z5207 u90 90),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2316,Z5769,Z2316,Z2316⟩,⟨Z3326,(R (R Z7752 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨Z775,Z4582,Z775,Z775⟩,⟨Z1656,(R Z5338 u90 90),Z1656,Z1656⟩,⟨(R u57 Z2509 57),(R Z6330 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3548⟩⟩,⟨⟨⟨Z141,Z3789,Z141,Z141⟩,⟨Z1105,(R Z4853 u76 76),Z1105,Z1105⟩,⟨Z1925,(R Z5509 u36 36),Z1925,Z1925⟩,⟨(R u117 Z2864 117),Z6931,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4130 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1362 u28 28),(R (R Z5120 u20 20) u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2177,(R Z5655 u36 36),Z2177,Z2177⟩,⟨Z3120,(R Z7338 u104 104),Z3120,Z3120⟩⟩,⟨⟨(R u78 Z626 78),Z4314,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1564,Z5234,Z1564,Z1564⟩,⟨(R u62 Z2360 62),Z5841,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3382⟩,⟨⟨(R u1 Z814 1),Z4686,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,(R Z5363 u90 90),Z1712,Z1712⟩,⟨Z2581,(R Z6430 u104 104),Z2581,Z2581⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z909,(R (R (R Z4766 u20 20) u76 76) u84 84),Z909,Z909⟩,⟨Z1758,(R Z5402 u90 90),Z1758,Z1758⟩,⟨Z2652,(R Z6721 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3864,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5063 u20 20) u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5544,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2948 57),(R (R Z6999 u28 28) u116 116),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4168 u20 20) u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R (R Z5149 u20 20) u84 84),Z1388,Z1388⟩,⟨(R u107 Z2234 107),(R Z5693 u36 36),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3243,(R Z7562 u116 116),Z3243,Z3243⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4416,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1600,Z5276,Z1600,Z1600⟩,⟨(R u107 Z2439 107),Z6046,(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3445⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z964 u84 84),(R (R Z4792 u76 76) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u107 Z1805 107),Z5438,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u117 Z2761 117),(R Z6841 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z3977 u20 20) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R (R Z5083 u20 20) u84 84) u90 90),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z5593 u36 36),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7104,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z496,Z4215,Z496,Z496⟩,⟨(R Z1469 u30 30),(R (R Z5181 u20 20) u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2271 107),Z5733,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u126 Z3294 126),(R (R Z7650 u28 28) u116 116),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u71 Z733 71),Z4521,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1640,(R Z5319 u90 90),Z1640,Z1640⟩,⟨(R Z2478 u64 64),(R Z6194 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u117 Z1067 117),(R Z4825 u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1895 u53 53),Z5467,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R Z2851 u53 53),(R Z6896 u104 104),(R Z2851 u53 53),(R Z2851 u53 53)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4022 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R (R Z5104 u20 20) u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2128 121),Z5626,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3057 121),(R Z7248 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z553,(R (R Z4266 u36 36) u90 90),Z553,Z553⟩,⟨(R u126 Z1535 126),Z5211,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2321,Z5778,Z2321,Z2321⟩,⟨Z3341,(R (R Z7759 u28 28) u104 104),Z3341,Z3341⟩⟩,⟨⟨(R Z780 u14 14),Z4587,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u1 Z1663 1),(R Z5342 u90 90),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),(R Z6362 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3564⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3821,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1114,(R Z4863 u76 76),Z1114,Z1114⟩,⟨Z1936,Z5515,Z1936,Z1936⟩,⟨(R u120 Z2913 120),Z6953,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4138 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),(R (R Z5126 u20 20) u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2187 u110 110),(R Z5661 u36 36),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7393 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u78 Z632 78),Z4327,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1578,Z5240,Z1578,Z1578⟩,⟨Z2403,Z5852,Z2403,Z2403⟩,Z3388⟩,⟨⟨(R u1 Z828 1),Z4702,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1738 u36 36),(R Z5368 u90 90),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2586,Z6478,Z2586,Z2586⟩,Z3610⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37630 ok37630)
