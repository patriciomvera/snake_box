import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s38197 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3244351) (lf 891820490707484740) (lf 90117)) (node (lf 6644097059) (lf 116554004594712) (lf 6644097059) (lf 6644097059)) (node (lf 58829979639883) (lf 1008906378532274230) (lf 58829979639883) (lf 58829979639883)) (node (lf 9076843046387410583718) (lf 8559964871516177481748) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1269899) (lf 3457387) (lf 1269899) (lf 1269899)) (node (lf 11745452195) (lf 94563771711528) (lf 11745452195) (lf 11745452195)) (node (lf 14698569875) (lf 1144039658134208584) (lf 14698569875) (lf 14698569875)) (node (lf 1941677) (lf 6272631657866327261206) (lf 1941677) (lf 1941677))) (node (node (lf 14161191059) (lf 327691) (lf 14161191059) (lf 14161191059)) (node (lf 132503030833297) (lf 11543429164) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558295504352788506) (lf 134702523645972) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 1859763) (lf 7305658338692754096160) (lf 1859763) (lf 1859763))) (node (node (lf 2214830101) (lf 123154362794070) (lf 2214830101) (lf 2214830101)) (node (lf 12953518256) (lf 15704342600) (lf 12953518256) (lf 12953518256)) (node (lf 123709958062240) (lf 1103509466953613406) (lf 123709958062240) (lf 123709958062240)) (node (lf 3211529) (lf 8781650068370359042084) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1138823) (lf 3293511) (lf 127555697705040) (lf 1138823)) (node (lf 55528357404677) (lf 1080987063388209176) (lf 55528357404677) (lf 55528357404677)) (node (lf 13624713357) (lf 954868679756546112) (lf 13624713357) (lf 13624713357)) (node (lf 62129454227497) (lf 738671708118220820) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 647185) (lf 3506547) (lf 647185) (lf 647185)) (node (lf 130304007577771) (lf 15704342568) (lf 130304007577771) (lf 130304007577771)) (node (lf 9003002018649834406084) (lf 8855446078252865290324) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192090799) (lf 792716003158392854) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 954848892909928580) (lf 94567060389932) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1499191) (lf 94563771940908) (lf 1499191) (lf 1499191)) (node (lf 15101305045) (lf 1103500666699710496) (lf 15101305045) (lf 15101305045)) (node (lf 7986667575) (lf 882793493264105504) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214846491) (lf 1080990363466727526) (lf 2214846491) (lf 2214846491)) (node (lf 8338874188302428700867) (lf 15435874390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15772442819) (lf 8191020978444014092300) (lf 15772442819) (lf 15772442819)) (node (lf 3326223) (lf 1071957877524906022) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1409392645) (lf 3359063) (lf 909834882237677636) (lf 1409392645)) (node (lf 10846928735012546469922) (lf 105563585773596) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 5302214727) (lf 1053947873035206720) (lf 5302214727) (lf 5302214727)) (node (lf 131957033582820) (lf 972878684514615316) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 1302663) (lf 3473791) (lf 1302663) (lf 1302663)) (node (lf 7449485359) (lf 125351037042728) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 1144039658134208598) (lf 66526426882133) (lf 66526426882133)) (node (lf 9372022478413690945710) (lf 8560181045397803286550) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 819742003734659206) (lf 15033491552) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1107986675685179542) (lf 8855491092258906521644) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 69825364451407) (lf 134701315129382) (lf 69825364451407) (lf 69825364451407)) (node (lf 1121531563521933528) (lf 7969741127546529169444) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 999887088878043286) (lf 131948911853592) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 47834058006599) (lf 136354475212896) (lf 47834058006599) (lf 47834058006599)) (node (lf 9003074085041039229092) (lf 7969714092754625363980) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3326235) (lf 828759099868315690) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2751668229) (lf 3473761) (lf 8560262136579375169606) (lf 2751668229)) (node (lf 57727649128487) (lf 8633941003393546321948) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396716465226540187664) (lf 1117009263874179144) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 131407411765419) (lf 1044916484390387732) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 5436088337) (lf 9060401176) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605737) (lf 1080987063388209192) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769369) (lf 9372063005305799114848) (lf 66526963769369) (lf 66526963769369)) (node (lf 132507124990128) (lf 972878684917268506) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10404368998033136959498) (lf 1008906381149601846) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 532509) (lf 116561118134336) (lf 532509) (lf 532509)) (node (lf 1144036915530023070) (lf 134705745166440) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 17114775774) (lf 90165322694692) (lf 17114775774) (lf 17114775774))) (node (node (lf 123708011454623) (lf 16107044888) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729259987013) (lf 139654620758136) (lf 57729259987013) (lf 57729259987013)) (node (lf 135805726957799) (lf 7969876222341210996748) (lf 135805726957799) (lf 135805726957799)) (node (lf 3195179) (lf 7969876242132420296752) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 999906881764573252) (lf 155659)) (node (lf 12013838499) (lf 1117009263874179096) (lf 12013838499) (lf 12013838499)) (node (lf 99740291233317385788735498) (lf 8412697182392592056374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129454243941) (lf 6125039689778361270292) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 80999653353768227677749252) (lf 3244399) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1417261) (lf 1080958476085461032) (lf 1417261) (lf 1417261)) (node (lf 1531272257522516036) (lf 1144040757645852744) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826572574823) (lf 738672807629848598) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 9060401192) (lf 12013756563) (lf 12013756563)) (node (lf 1080961229026328720) (lf 126455380754476) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 122610245066955) (lf 1103503964429336596) (lf 122610245066955) (lf 122610245066955)) (node (lf 2007269) (lf 8560036935707285307424) (lf 2007269) (lf 2007269))) (node (node (lf 88521223397517) (lf 131948912230411) (lf 88521223397517) (lf 88521223397517)) (node (lf 4765294659) (lf 14227783764) (lf 4765294659) (lf 4765294659)) (node (lf 6778806339) (lf 5903624713299868942348) (lf 6778806339) (lf 6778806339)) (node (lf 3326217) (lf 7305703377987562766374) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1204363) (lf 3244363) (lf 1044957171689521246) (lf 1204363)) (node (lf 125905692565667) (lf 1080990361923141656) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906414733) (lf 1053947873035092032) (lf 15906414733) (lf 15906414733)) (node (lf 66528037642313) (lf 828753600833699860) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 385055) (lf 3424633) (lf 385055) (lf 385055)) (node (lf 97318390243469) (lf 100060390408232) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 8634112170965712289876) (lf 52232775721031) (lf 52232775721031)) (node (lf 140203907735727) (lf 101165136740374) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 116558702747780) (lf 12214255627) (lf 116558702747780) (lf 116558702747780)) (node (lf 11437512784544503578646) (lf 1080958476085690412) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14832803997) (lf 134702523777060) (lf 14832803997) (lf 14832803997)) (node (lf 17114783975) (lf 7969885240535582031904) (lf 17114783975) (lf 17114783975))) (node (node (lf 2080595991) (lf 1144046255204073483) (lf 2080595991) (lf 2080595991)) (node (lf 55531042021381) (lf 17046683734) (lf 55531042021381) (lf 55531042021381)) (node (lf 1603338648727339044) (lf 6272568601973985820684) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3277077) (lf 7969876236634862157862) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4630814725) (lf 3277145) (lf 1044942872669454404) (lf 4630814725)) (node (lf 10847144912193109418018) (lf 119857237147676) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 7449731143) (lf 8634085138372831739968) (lf 7449731143) (lf 7449731143)) (node (lf 1925227) (lf 81369229672468) (lf 1925227) (lf 1925227))) (node (node (lf 1695903) (lf 100064618266635) (lf 1695903) (lf 1695903)) (node (lf 4228243495) (lf 139646433034280) (lf 4228243495) (lf 4228243495)) (node (lf 53332287348761) (lf 9150593986731289870426) (lf 53332287348761) (lf 53332287348761)) (node (lf 62129856716849) (lf 1044917583902015510) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 819742003734659206) (lf 15435874315) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136352328261814) (lf 12214403126) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025195727) (lf 134702523826218) (lf 123710025195727) (lf 123710025195727)) (node (lf 2007277) (lf 7305676355290286866468) (lf 2007277) (lf 2007277))) (node (node (lf 35736342732825) (lf 981879282806915096) (lf 35736342732825) (lf 35736342732825)) (node (lf 12027664488512367419458) (lf 131956697071716) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 61029942616135) (lf 828753600296828940) (lf 61029942616135) (lf 61029942616135)) (node (lf 3326241) (lf 972878685991010346) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4899282961) (lf 3391845) (lf 999917870841004112) (lf 4899282961)) (node (lf 7046766629) (lf 1116978477548503068) (lf 7046766629) (lf 7046766629)) (node (lf 5839167571) (lf 128649974693960) (lf 5839167571) (lf 5839167571)) (node (lf 1071986469458493610) (lf 8781623037976501747732) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 11879587985) (lf 126452897726488) (lf 11879587985) (lf 11879587985)) (node (lf 62125695672337) (lf 1117018059967332392) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354476007636) (lf 9150666049822886068324) (lf 136354476007636) (lf 136354476007636)) (node (lf 974931) (lf 8560172040397571784730) (lf 974931) (lf 974931))) (node (node (lf 14698127515) (lf 1080963973643681803) (lf 14698127515) (lf 14698127515)) (node (lf 11732417495893667069982) (lf 125357211287616) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 53332689952801) (lf 134703328395332) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195139) (lf 882795692287361060) (lf 3195139) (lf 3195139))) (node (node (lf 123708011454609) (lf 1053947873035026456) (lf 123708011454609) (lf 123708011454609)) (node (lf 5436416071) (lf 1008906378532159542) (lf 5436416071) (lf 5436416071)) (node (lf 135805324288167) (lf 972854491232206860) (lf 135805324288167) (lf 135805324288167)) (node (lf 3326251) (lf 8560181059691454447664) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548883) (lf 3178821) (lf 108863999836230) (lf 548883)) (node (lf 15235080355) (lf 128649974693912) (lf 15235080355) (lf 15235080355)) (node (lf 14698504387) (lf 8855446061760190873654) (lf 14698504387) (lf 14698504387)) (node (lf 66528037642343) (lf 7969714097152671875092) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10537279629) (lf 3375473) (lf 10537279629) (lf 10537279629)) (node (lf 3020251173) (lf 12885426216) (lf 3020251173) (lf 3020251173)) (node (lf 1531272257522401300) (lf 1144046255204073544) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 69826438324271) (lf 6494001593950499291158) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46731190509587) (lf 126453166161960) (lf 46731190509587) (lf 46731190509587)) (node (lf 1466419) (lf 139649520484396) (lf 1466419) (lf 1466419)) (node (lf 999920078253867162) (lf 1103489670912180246) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 8121147495) (lf 101165807681568) (lf 8121147495) (lf 8121147495))) (node (node (lf 121506840682645) (lf 1080983764853276683) (lf 121506840682645) (lf 121506840682645)) (node (lf 13624713411) (lf 126458065109076) (lf 13624713411) (lf 13624713411)) (node (lf 6913024035) (lf 6493920523659648335884) (lf 6913024035) (lf 6913024035)) (node (lf 3260685) (lf 101166210334758) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3244369) (lf 108857020432446) (lf 1597587)) (node (lf 1026915284114751620) (lf 85766739132444) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137682572) (lf 954868679890862144) (lf 129757137682572) (lf 129757137682572)) (node (lf 108807456308923179341512744) (lf 8781397857995132813332) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1187979) (lf 3539321) (lf 1187979) (lf 1187979)) (node (lf 1062946280693907620) (lf 981890277923356712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 52232641372183) (lf 9371999948313946046548) (lf 52232641372183) (lf 52232641372183)) (node (lf 140203773485231) (lf 891795194289569814) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 47830836387863) (lf 1105992) (lf 47830836387863) (lf 47830836387863)) (node (lf 101717107859607) (lf 8634031084182186917932) (lf 101717107859607) (lf 101717107859607)) (node (lf 53332690034767) (lf 1103500666968145956) (lf 53332690034767) (lf 53332690034767)) (node (lf 1693419988264484952) (lf 1044923081460154400) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 6375596055) (lf 1035913683047514136) (lf 6375596055) (lf 6375596055)) (node (lf 15369543875) (lf 128657491050586) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425541) (lf 5903651734897633214476) (lf 128108474425541) (lf 128108474425541)) (node (lf 3277079) (lf 8560181054193896308774) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074183301) (lf 3440987) (lf 8560289157077627813956) (lf 11074183301)) (node (lf 819750800901554310) (lf 128653330300956) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 16040714443) (lf 8855464081656258527296) (lf 16040714443) (lf 16040714443)) (node (lf 1630363545429098570) (lf 7453376399873705295892) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 139277) (lf 9060024344) (lf 139277) (lf 139277)) (node (lf 11879702695) (lf 1080980466318344232) (lf 11879702695) (lf 11879702695)) (node (lf 53332287332425) (lf 8634103170363527299168) (lf 53332287332425) (lf 53332287332425)) (node (lf 13577312605488242360368) (lf 828750302701420570) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 48930482233367) (lf 16107044875) (lf 48930482233367) (lf 48930482233367)) (node (lf 16644571321) (lf 123157516910646) (lf 16644571321) (lf 16644571321)) (node (lf 140202833862815) (lf 1103490772168654896) (lf 140202833862815) (lf 140202833862815)) (node (lf 2089087) (lf 7969786163542802956324) (lf 2089087) (lf 2089087))) (node (node (lf 53330676293657) (lf 589848) (lf 53330676293657) (lf 53330676293657)) (node (lf 127007486173379) (lf 131956831289446) (lf 127007486173379) (lf 127007486173379)) (node (lf 61029808136231) (lf 7305703363693911605260) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162407) (lf 909828291610361904) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1188989886728896516) (lf 3359079) (lf 1071984262045827152) (lf 1188989886728896516)) (node (lf 10994466657705893576714) (lf 981870486714236956) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5839151171) (lf 1008926169741606984) (lf 5839151171) (lf 5839151171)) (node (lf 15906726117) (lf 693636811356061718) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812111379) (lf 131950724382744) (lf 1812111379) (lf 1812111379)) (node (lf 91882494582086001678942224) (lf 1144040757645852712) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16644833497) (lf 1103463281961631756) (lf 16644833497) (lf 16644833497)) (node (lf 2023669) (lf 8781650062872800903194) (lf 2023669) (lf 2023669))) (node (node (lf 8043492070650799079562) (lf 9060401224) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719070564040734) (lf 136352327729216) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1585320401054597152) (lf 1103500669249847366) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3318163) (lf 8191246171619522560036) (lf 3318163) (lf 3318163))) (node (node (lf 8265006124671624773776) (lf 119852807815192) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 57729796874309) (lf 1080963973643829302) (lf 57729796874309) (lf 57729796874309)) (node (lf 127008828350631) (lf 8781650055176219508748) (lf 127008828350631) (lf 127008828350631)) (node (lf 3211569) (lf 8781623053369664536624) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 1071965575314260038) (lf 1138821)) (node (lf 1351717) (lf 1144034160575987736) (lf 1351717) (lf 1351717)) (node (lf 129207314768067) (lf 9371981917422762115126) (lf 129207314768067) (lf 129207314768067)) (node (lf 66527500754985) (lf 6272631656766815633428) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 11611119757) (lf 3482023) (lf 11611119757) (lf 11611119757)) (node (lf 3020201997) (lf 14630469672) (lf 3020201997) (lf 3020201997)) (node (lf 121510599237829) (lf 1053958868151484500) (lf 121510599237829) (lf 121510599237829)) (node (lf 110621361574202983892762670) (lf 7969741119849947774998) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10182981046450943836164) (lf 11543830572) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 8855256905078282829868) (lf 12282388643) (lf 12282388643)) (node (lf 15101305051) (lf 134702523695130) (lf 15101305051) (lf 15101305051)) (node (lf 8523800663) (lf 1071957877122252832) (lf 8523800663) (lf 8523800663))) (node (node (lf 990879889489084556) (lf 1144037459110920203) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14161600707) (lf 139652204838996) (lf 14161600707) (lf 14161600707)) (node (lf 15369789603) (lf 7305577262904345001996) (lf 15369789603) (lf 15369789603)) (node (lf 3211535) (lf 101166210482214) (lf 3211535) (lf 3211535)))) (node (node (node (lf 106501) (lf 3391829) (lf 891820483728162884) (lf 106501)) (node (lf 1368103) (lf 1080949679992406044) (lf 1368103) (lf 1368103)) (node (lf 5436465227) (lf 8855392024062220468288) (lf 5436465227) (lf 5436465227)) (node (lf 136905372803303) (lf 8560081965106489327636) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1695889) (lf 3359103) (lf 1695889) (lf 1695889)) (node (lf 1433647) (lf 1116998268757737512) (lf 1433647) (lf 1433647)) (node (lf 103367511405016791359471638) (lf 1117012562409111638) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 9372026984762366017710) (lf 7453376400973216923670) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 10256777031044749778962) (lf 14228217940) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 828762948696850582) (lf 1053936877918928940) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 69825498701911) (lf 1103475378334548006) (lf 69825498701911) (lf 69825498701911)) (node (lf 136905775456473) (lf 6494001601647080685604) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14966595743) (lf 105557411561496) (lf 14966595743) (lf 14966595743)) (node (lf 15369543813) (lf 125359358771296) (lf 15369543813) (lf 15369543813)) (node (lf 130307766132901) (lf 7969687071156861091852) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195163) (lf 8191327237512327004198) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1237127) (lf 3318163) (lf 999907975236288582) (lf 1237127)) (node (lf 8486322024707295297670) (lf 9150404801462079504412) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 9372062987713613070400) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 13355938164155175485482) (lf 8560181044298291658772) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 270353) (lf 100064618266648) (lf 270353) (lf 270353)) (node (lf 16040452263) (lf 1080983764853276712) (lf 16040452263) (lf 16040452263)) (node (lf 48933972287513) (lf 9150621011627589025888) (lf 48933972287513) (lf 48933972287513)) (node (lf 132507192074417) (lf 8781442897289941483546) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5972959257) (lf 17046683659) (lf 5972959257) (lf 5972959257)) (node (lf 1392794) (lf 131953610063926) (lf 1392794) (lf 1392794)) (node (lf 1008928926708908190) (lf 134703463465030) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 1720444884563509310) (lf 101166076264484) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 87046201075363972919787536) (lf 15033171992) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 126457663250566) (lf 136355146301546) (lf 126457663250566) (lf 126457663250566)) (node (lf 108203214755541699262988326) (lf 101164465651724) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3309863) (lf 891809487940730928) (lf 3309863) (lf 3309863)))) (node (node (node (lf 221195) (lf 3309929) (lf 221195) (lf 221195)) (node (lf 11745468587) (lf 8855446047466539712540) (lf 11745468587) (lf 11745468587)) (node (lf 14698586323) (lf 1117015860944044104) (lf 14698586323) (lf 14698586323)) (node (lf 1974509) (lf 720658409120333846) (lf 1974509) (lf 1974509))) (node (node (lf 5570224147) (lf 10469212171) (lf 5570224147) (lf 5570224147)) (node (lf 132503030849709) (lf 100067101294636) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909840411) (lf 1103509461450686476) (lf 52232909840411) (lf 52232909840411)) (node (lf 2023651) (lf 7969732118148251156512) (lf 2023651) (lf 2023651))) (node (node (lf 2214830107) (lf 128652189450312) (lf 2214830107) (lf 2214830107)) (node (lf 35738356162593) (lf 14630469704) (lf 35738356162593) (lf 35738356162593)) (node (lf 123709890961569) (lf 134705744511056) (lf 123709890961569) (lf 123709890961569)) (node (lf 3514795) (lf 1044925280483409956) (lf 3514795) (lf 3514795))) (node (node (lf 2617548835) (lf 128649974579224) (lf 2617548835) (lf 2617548835)) (node (lf 5973352521) (lf 8634031089679745056822) (lf 5973352521) (lf 5973352521)) (node (lf 135805189808295) (lf 828744804740546580) (lf 135805189808295) (lf 135805189808295)) (node (lf 3408183) (lf 118759604551742) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 155653) (lf 3277119) (lf 909834889216999492) (lf 155653)) (node (lf 3422904355) (lf 1008922871206674456) (lf 3422904355) (lf 3422904355)) (node (lf 12175256455500754599946) (lf 1026920777310191670) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 9076870068535266164902) (lf 828747003763834900) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1400971) (lf 3506539) (lf 1400971) (lf 1400971)) (node (lf 15772016811) (lf 1008900880973791272) (lf 15772016811) (lf 15772016811)) (node (lf 981901281160872082) (lf 1053968763756265544) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1957999) (lf 6493992586751244533782) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 100064618266664) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 119858310889516) (lf 132504104607889) (lf 132504104607889)) (node (lf 12765570287405265141786) (lf 134700107022356) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 1728691) (lf 747685504442744864) (lf 1728691) (lf 1728691))) (node (node (lf 2214830093) (lf 123151745466379) (lf 2214830093) (lf 2214830093)) (node (lf 12953518240) (lf 16107044936) (lf 12953518240) (lf 12953518240)) (node (lf 123709823844512) (lf 1103512766159634536) (lf 123709823844512) (lf 123709823844512)) (node (lf 3227913) (lf 8781695104366632828964) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1204359) (lf 3342663) (lf 999917876880851032) (lf 1204359)) (node (lf 10773096719422698307588) (lf 1144037459110920216) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14832722061) (lf 105558888218688) (lf 14832722061) (lf 14832722061)) (node (lf 66527500738633) (lf 7969732111551181389844) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 253963) (lf 3252619) (lf 253963) (lf 253963)) (node (lf 95119232770189) (lf 16107044904) (lf 95119232770189) (lf 95119232770189)) (node (lf 9003002018649834406036) (lf 9150593983432754987092) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140203907735783) (lf 8191147084731138834454) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 116558702747794) (lf 94563771711499) (lf 116558702747794) (lf 116558702747794)) (node (lf 34638307581975) (lf 981879282807144492) (lf 34638307581975) (lf 34638307581975)) (node (lf 1843421) (lf 1103509462792863776) (lf 1843421) (lf 1843421)) (node (lf 17114800375) (lf 7969876233336327274528) (lf 17114800375) (lf 17114800375))) (node (node (lf 2214846487) (lf 1080992562489983082) (lf 2214846487) (lf 2214846487)) (node (lf 1613893) (lf 15704342614) (lf 1613893) (lf 1613893)) (node (lf 15772442787) (lf 8559955859918876213260) (lf 15772442787) (lf 15772442787)) (node (lf 3178773) (lf 891803990382592038) (lf 3178773) (lf 3178773)))) (node (node (node (lf 2483134469) (lf 3408215) (lf 8560199085085080240196) (lf 2483134469)) (node (lf 10847144907794660253730) (lf 10469572636) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 6375989323) (lf 1116998268757917760) (lf 6375989323) (lf 6375989323)) (node (lf 136355080093924) (lf 1044936278552674324) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1433735) (lf 3506559) (lf 1433735) (lf 1433735)) (node (lf 3154468903) (lf 126450682888232) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 1117019159478976598) (lf 48934106603545) (lf 48934106603545)) (node (lf 1974385) (lf 909809593470238742) (lf 1974385) (lf 1974385))) (node (node (lf 86871553228934) (lf 15033171979) (lf 86871553228934) (lf 86871553228934)) (node (lf 1107986125593821334) (lf 9371999926323713490988) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825364451359) (lf 1103503965637296166) (lf 69825364451359) (lf 69825364451359)) (node (lf 1121531563521933496) (lf 8191102056431446442020) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1318945) (lf 11543085080) (lf 1318945) (lf 1318945)) (node (lf 56630151028807) (lf 139653010145376) (lf 56630151028807) (lf 56630151028807)) (node (lf 9003074083391570215076) (lf 7305649320498383061004) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178785) (lf 7305703380186586021930) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4899151877) (lf 3490145) (lf 8781623065464292442182) (lf 4899151877)) (node (lf 7046766631) (lf 8855301932278463594524) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078771728) (lf 119852807929928) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 129207851638955) (lf 1071938082557263892) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 5436219409) (lf 123154362794008) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 1117015860944044072) (lf 26941055115281) (lf 26941055115281)) (node (lf 66526426767385) (lf 8855473108646722584676) (lf 66526426767385) (lf 66526426767385)) (node (lf 132507124957360) (lf 1071957876719599642) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 10671595675) (lf 1008906378532012043) (lf 10671595675) (lf 10671595675)) (node (lf 368669) (lf 12885606464) (lf 368669) (lf 368669)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297)) (node (lf 17114710238) (lf 972867685371592740) (lf 17114710238) (lf 17114710238))) (node (node (lf 106113677893777) (lf 16643981336) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899528773) (lf 864791188845625398) (lf 4899528773) (lf 4899528773)) (node (lf 131407277777095) (lf 891789697402585100) (lf 131407277777095) (lf 131407277777095)) (node (lf 3244331) (lf 891809488611885104) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 286731) (lf 3408193) (lf 1044942878038360132) (lf 286731)) (node (lf 15235063971) (lf 119852807929880) (lf 15235063971) (lf 15235063971)) (node (lf 13893198019) (lf 8634058111277509328950) (lf 13893198019) (lf 13893198019)) (node (lf 66527500755045) (lf 828750302298767380) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887580933094851559428) (lf 3285391) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 26941055131685) (lf 1116987273641295912) (lf 26941055131685) (lf 26941055131685)) (node (lf 1531272257522515988) (lf 1080992560946430024) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 62129856897071) (lf 7969732112650693017622) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 123154362794024) (lf 14161240211) (lf 14161240211)) (node (lf 8855301943827497320592) (lf 128654404042796) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 122610245066907) (lf 1103509461987557396) (lf 122610245066907) (lf 122610245066907)) (node (lf 2007253) (lf 7305676353091263610912) (lf 2007253) (lf 2007253))) (node (node (lf 121506840682651) (lf 1008926169741606923) (lf 121506840682651) (lf 121506840682651)) (node (lf 5033730115) (lf 119860995244116) (lf 5033730115) (lf 5033730115)) (node (lf 6778806307) (lf 6051198665889813790732) (lf 6778806307) (lf 6778806307)) (node (lf 3178765) (lf 792724799251415078) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1335435) (lf 3342667) (lf 1071984267011932264) (lf 1335435)) (node (lf 125905692565637) (lf 1117021358502264856) (lf 125905692565637) (lf 125905692565637)) (node (lf 129757137682628) (lf 1080969471201968192) (lf 129757137682628) (lf 129757137682628)) (node (lf 66528037642281) (lf 7305658332095684329492) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 647199) (lf 3449251) (lf 647199) (lf 647199)) (node (lf 130304007577765) (lf 1008906378532012072) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232775720983) (lf 8855473099850629562452) (lf 52232775720983) (lf 52232775720983)) (node (lf 140203773485287) (lf 972878684648833046) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1237015) (lf 12886007872) (lf 1237015) (lf 1237015)) (node (lf 11437512784544503480342) (lf 1144008871808401452) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810589) (lf 134701180764196) (lf 1810589) (lf 1810589)) (node (lf 17114783927) (lf 8191246169420499304480) (lf 17114783927) (lf 17114783927))) (node (node (lf 4228112411) (lf 85764591550488) (lf 4228112411) (lf 4228112411)) (node (lf 11953868501719538221060) (lf 123159932829786) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 13134550210374361710628) (lf 6493929530858903093260) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3162391) (lf 7453376409769309945894) (lf 3162391) (lf 3162391)))) (node (node (node (lf 10000375941) (lf 3342681) (lf 1071964470836330564) (lf 10000375941)) (node (lf 100617059360931) (lf 123155772080156) (lf 100617059360931) (lf 100617059360931)) (node (lf 7449862223) (lf 8855446067257749012544) (lf 7449862223) (lf 7449862223)) (node (lf 61030076801099) (lf 7305793440084505690132) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695919) (lf 9060401163) (lf 1695919) (lf 1695919)) (node (lf 7449468967) (lf 116554004594728) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 9371972930014716657754) (lf 66526426882121) (lf 66526426882121)) (node (lf 62129454063665) (lf 8191327228716233981974) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 18143619768341) (lf 15704580202) (lf 18143619768341) (lf 18143619768341)) (node (lf 136352328261814) (lf 116560447045686) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862875) (lf 1103490771766001706) (lf 140202833862875) (lf 140202833862875)) (node (lf 2007261) (lf 7969759141945038684196) (lf 2007261) (lf 2007261))) (node (node (lf 53328528777241) (lf 1144008871808172056) (lf 53328528777241) (lf 53328528777241)) (node (lf 12027736546106405347394) (lf 136354743648356) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 61029942616103) (lf 7305658327697637818380) (lf 61029942616103) (lf 61029942616103)) (node (lf 3195173) (lf 7305793452179133595690) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4899282969) (lf 3424613) (lf 1044953867785797712) (lf 4899282969)) (node (lf 7046832169) (lf 954848888681562140) (lf 7046832169) (lf 7046832169)) (node (lf 6107603027) (lf 131948912230472) (lf 6107603027) (lf 6107603027)) (node (lf 1062978719843958954) (lf 8781650059574266019860) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 96767761850508) (lf 128651921014808) (lf 96767761850508) (lf 96767761850508)) (node (lf 62126769446953) (lf 1144039658134208552) (lf 62126769446953) (lf 62126769446953)) (node (lf 15034163412) (lf 9150666050922397696102) (lf 15034163412) (lf 15034163412)) (node (lf 974899) (lf 1044919782925271066) (lf 974899) (lf 974899))) (node (node (lf 10671579283) (lf 1144014369366392843) (lf 10671579283) (lf 10671579283)) (node (lf 11732696719620923899950) (lf 126456722931776) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 53332287299617) (lf 1103500669115629636) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227907) (lf 8560172045895129923620) (lf 3227907) (lf 3227907))) (node (node (lf 864779649745649808) (lf 1080969471201902616) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 5973286983) (lf 1026920777310076982) (lf 5973286983) (lf 5973286983)) (node (lf 128108608413863) (lf 1071933684510752780) (lf 128108608413863) (lf 128108608413863)) (node (lf 3391789) (lf 972874282441506864) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 548899) (lf 3195205) (lf 972886383511928902) (lf 548899)) (node (lf 12013887651) (lf 136347495612440) (lf 12013887651) (lf 12013887651)) (node (lf 15772246211) (lf 9150593966940080570422) (lf 15772246211) (lf 15772246211)) (node (lf 62129454243913) (lf 8191075026037589147668) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 11611021453) (lf 3408241) (lf 11611021453) (lf 11611021453)) (node (lf 24741897609229) (lf 589864) (lf 24741897609229) (lf 24741897609229)) (node (lf 119311307530437) (lf 1144050653250650184) (lf 119311307530437) (lf 119311307530437)) (node (lf 110620845065368920025317422) (lf 828753600967917590) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 46731190542357) (lf 128652189450280) (lf 46731190542357) (lf 46731190542357)) (node (lf 3691405347) (lf 819749695013699628) (lf 3691405347) (lf 3691405347)) (node (lf 999920078253801626) (lf 1103490770423824406) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 8121147479) (lf 891813892027105312) (lf 8121147479) (lf 8121147479))) (node (node (lf 121506840682637) (lf 1035951068658057312) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 128657088397396) (lf 14161584323) (lf 14161584323)) (node (lf 15504023779) (lf 828743704692031500) (lf 15504023779) (lf 15504023779)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597603) (lf 3293521) (lf 972886377069330494) (lf 1597603)) (node (lf 125355399856260) (lf 954848888546983964) (lf 125355399856260) (lf 125355399856260)) (node (lf 1062970471896088716) (lf 8043735284817523802176) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 108807751488355205487591464) (lf 6494019607249497178132) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1187975) (lf 3187075) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907596) (lf 1008911876090232872) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 65426780905495) (lf 9372026969911710318676) (lf 65426780905495) (lf 65426780905495)) (node (lf 140203773452495) (lf 7305793441184017317910) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 47832447000599) (lf 589835) (lf 47832447000599) (lf 47832447000599)) (node (lf 135802102669479) (lf 8855392013067104190508) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701915) (lf 1103503965503078436) (lf 69825498701915) (lf 69825498701915)) (node (lf 206716307161192) (lf 8191327234213792120864) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 6375858207) (lf 1053928081825431576) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 131956025983066) (lf 125908377182403) (lf 125908377182403)) (node (lf 128108474425509) (lf 828747003226963980) (lf 128108474425509) (lf 128108474425509)) (node (lf 3293463) (lf 972868784883367974) (lf 3293463) (lf 3293463)))) (node (node (node (lf 13221666949) (lf 3473755) (lf 8781650085962545086532) (lf 13221666949)) (node (lf 1035923583015338118) (lf 131951865233436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966972615) (lf 9150620994035402981440) (lf 14966972615) (lf 14966972615)) (node (lf 1630363545429098538) (lf 891794095449096212) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 2214731789) (lf 94567060045848) (lf 2214731789) (lf 2214731789)) (node (lf 16040468655) (lf 1117009263874179112) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769429) (lf 8855464099248444571744) (lf 66526963769429) (lf 66526963769429)) (node (lf 1657386792259289136) (lf 7305631313796454940698) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 5972893719) (lf 16644104312) (lf 5972893719) (lf 5972893719)) (node (lf 12013887643) (lf 125356540198966) (lf 12013887643) (lf 12013887643)) (node (lf 140202699612367) (lf 134701986218032) (lf 140202699612367) (lf 140202699612367)) (node (lf 69826438225983) (lf 8560081973902582349860) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 87045020344130017658339344) (lf 14227767320) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 113263053914246) (lf 136354877866086) (lf 113263053914246) (lf 113263053914246)) (node (lf 65427854647335) (lf 7969786150348663422988) (lf 65427854647335) (lf 65427854647335)) (node (lf 3211559) (lf 972878686393663536) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1188989886728962064) (lf 3408231) (lf 8560289168072744091736) (lf 1188989886728962064)) (node (lf 90068884478223274941366282) (lf 1116978477548617756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5839151123) (lf 1026940568519524424) (lf 5839151123) (lf 5839151123)) (node (lf 1941739) (lf 6051252714582900473878) (lf 1941739) (lf 1941739))) (node (node (lf 3422724115) (lf 136348502523928) (lf 3422724115) (lf 3422724115)) (node (lf 91882494649641645491159056) (lf 1144042956669141032) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 136354476007636) (lf 134702523580428) (lf 136354476007636) (lf 136354476007636)) (node (lf 2007267) (lf 6125057710773940551712) (lf 2007267) (lf 2007267))) (node (node (lf 1286173) (lf 123154362794056) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 139650862661696) (lf 1581121) (lf 1581121)) (node (lf 123710025212121) (lf 1103509465343000646) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326211) (lf 8560181053094384680996) (lf 3326211) (lf 3326211))) (node (node (lf 1008911880453079184) (lf 123151745351704) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5436416069) (lf 1116992771199664182) (lf 5436416069) (lf 5436416069)) (node (lf 135805726941383) (lf 5903633724897170210836) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244337) (lf 8781650074967428808752) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 111063023091786) (lf 1204357)) (node (lf 55528088969251) (lf 1026943867054456856) (lf 55528088969251) (lf 55528088969251)) (node (lf 8634058124478159274122) (lf 9150639002936354357302) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 57731273269289) (lf 6493992585651732906004) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 6346382602072256233604) (lf 3359091) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11068262641749675245580) (lf 15033172008) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 121510599237781) (lf 1080980466318360660) (lf 121510599237781) (lf 121510599237781)) (node (lf 132507192090855) (lf 8191102048734865047574) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 117108525670547) (lf 11543085067) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 864785691287486508) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 1103490770692259866) (lf 14832853205) (lf 14832853205)) (node (lf 8523800631) (lf 891800691847708704) (lf 8523800631) (lf 8523800631))) (node (node (lf 990878240020267148) (lf 1053967664244621323) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15235342531) (lf 14630469718) (lf 15235342531) (lf 15235342531)) (node (lf 15772475619) (lf 7453151215494289850380) (lf 15772475619) (lf 15772475619)) (node (lf 3244303) (lf 972878685722574886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 172037) (lf 3424597) (lf 7969885260326791331908) (lf 172037)) (node (lf 56627600613411) (lf 1116978477548240924) (lf 56627600613411) (lf 56627600613411)) (node (lf 5436465223) (lf 9150539929242110165056) (lf 5436465223) (lf 5436465223)) (node (lf 136905372803301) (lf 8781442893991406600212) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302667) (lf 3383707) (lf 1302667) (lf 1302667)) (node (lf 3288719403) (lf 116553870278696) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 1026943867054456918) (lf 1777753) (lf 1777753)) (node (lf 8855513644349823500462) (lf 891795194960723990) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10256777044239291973655) (lf 1106006) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 1107986675685277862) (lf 1080958476085805100) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690001951) (lf 1103478676869480486) (lf 53332690001951) (lf 53332690001951)) (node (lf 136905775456441) (lf 828753601907441700) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 10671579287) (lf 4832165912) (lf 10671579287) (lf 10671579287)) (node (lf 125908377182341) (lf 126458870415456) (lf 125908377182341) (lf 125908377182341)) (node (lf 128108474179749) (lf 8191048000041778364428) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244315) (lf 8560262118987189125158) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1368199) (lf 3375457) (lf 1044943972181082182) (lf 1368199)) (node (lf 26940786663461) (lf 864776895194464284) (lf 26940786663461) (lf 26940786663461)) (node (lf 62128917192777) (lf 116554004594760) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407546245291) (lf 909808493958610964) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 401425) (lf 105562176487448) (lf 401425) (lf 401425)) (node (lf 1450033) (lf 1117012562409111592) (lf 1450033) (lf 1450033)) (node (lf 66526426865689) (lf 9371981940512506298464) (lf 66526426865689) (lf 66526426865689)) (node (lf 132507057856689) (lf 882806692369694746) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269787) (lf 100064618414134) (lf 1269787) (lf 1269787)) (node (lf 11946770586) (lf 136351656640566) (lf 11946770586) (lf 11946770586)) (node (lf 1144037465621479582) (lf 16443179088) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 140204310388959) (lf 972878685588357156) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 87046201075363972785569808) (lf 15301640216) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 1035941177349128326) (lf 139653681234026) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407277777123) (lf 972878683977744396) (lf 131407277777123) (lf 131407277777123)) (node (lf 3326247) (lf 972874282441359408) (lf 3326247) (lf 3326247)))) (node (node (node (lf 352267) (lf 3359083) (lf 352267) (lf 352267)) (node (lf 11611234467) (lf 8855473069064303984668) (lf 11611234467) (lf 11611234467)) (node (lf 14295916739) (lf 1144037459110920264) (lf 14295916739) (lf 14295916739)) (node (lf 16175177901) (lf 7969714098252183502870) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 10470121500) (lf 10134659219) (lf 10134659219)) (node (lf 132504104607919) (lf 105564659515436) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224275530) (lf 1103472078591655956) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2023635) (lf 8560027928508030550048) (lf 2023635) (lf 2023635))) (node (node (lf 15944730714125) (lf 139646433034251) (lf 15944730714125) (lf 15944730714125)) (node (lf 1441187619047604256) (lf 15033172040) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709958095064) (lf 134706147213392) (lf 123709958095064) (lf 123709958095064)) (node (lf 3547567) (lf 8191327236412815376420) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 131948912115736) (lf 2885984291) (lf 2885984291)) (node (lf 7047094345) (lf 8855392018564662329398) (lf 7047094345) (lf 7047094345)) (node (lf 9076870068535266394310) (lf 7305586274501646270484) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 122058139484222) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 286725) (lf 3309887) (lf 107764488208452) (lf 286725)) (node (lf 11208532131) (lf 1053958868151468056) (lf 11208532131) (lf 11208532131)) (node (lf 12175328513094792527882) (lf 1035927976699150390) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 9076870067985174806694) (lf 7969687075554907602964) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1663115) (lf 3539307) (lf 1663115) (lf 1663115)) (node (lf 15771984035) (lf 1026915279751708712) (lf 15771984035) (lf 15771984035)) (node (lf 1744981) (lf 1080990361923141704) (lf 1744981) (lf 1744981)) (node (lf 62129856929895) (lf 738672806421889046) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 12013723795) (lf 100059182333963) (lf 12013723795) (lf 12013723795)) (node (lf 864788446912544912) (lf 123156845821996) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610379350171) (lf 1103490770289606676) (lf 122610379350171) (lf 122610379350171)) (node (lf 1108019663920054450) (lf 7969741125347505913888) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1946329101) (lf 125351037157387) (lf 1946329101) (lf 1946329101)) (node (lf 12953452704) (lf 16643981384) (lf 12953452704) (lf 12953452704)) (node (lf 6913040483) (lf 5534689831825006821388) (lf 6913040483) (lf 6913040483)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1335431) (lf 3162443) (lf 1044953873154637912) (lf 1335431)) (node (lf 88255274378863047984037892) (lf 1035953265466703896) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906463885) (lf 1008911876090298432) (lf 15906463885) (lf 15906463885)) (node (lf 66527500738601) (lf 8560027921910960783380) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 385035) (lf 3375481) (lf 385035) (lf 385035)) (node (lf 130303739125925) (lf 16643981352) (lf 130303739125925) (lf 130303739125925)) (node (lf 9003002017000365523092) (lf 8634103163766457532500) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 132507192058031) (lf 882806692101259286) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 116558232961156) (lf 1026915279751708683) (lf 116558232961156) (lf 116558232961156)) (node (lf 11437260579116744491030) (lf 1026915279751938092) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 15101304989) (lf 1103473179177041956) (lf 15101304989) (lf 15101304989)) (node (lf 16712130791) (lf 8191237162221244547104) (lf 16712130791) (lf 16712130791))) (node (node (lf 4228128799) (lf 1080992560946429963) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 16107044950) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 8781316788803793485836) (lf 1876069) (lf 1876069)) (node (lf 3195157) (lf 7305793449980110340134) (lf 3195157) (lf 3195157)))) (node (node (node (lf 4630618117) (lf 3424599) (lf 972885277557784644) (lf 4630618117)) (node (lf 10847144912192706764834) (lf 116558702215196) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 7449731147) (lf 8855419045659984740416) (lf 7449731147) (lf 7449731147)) (node (lf 136355549880550) (lf 1071957876316946452) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 1695879) (lf 9059893259) (lf 1695879) (lf 1695879)) (node (lf 4228243499) (lf 131948912115752) (lf 4228243499) (lf 4228243499)) (node (lf 53332287348809) (lf 1144050653250650198) (lf 53332287348809) (lf 53332287348809)) (node (lf 62129856913489) (lf 972859988790345750) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100065692762246) (lf 15301927012) (lf 100065692762246) (lf 100065692762246)) (node (lf 136902151184567) (lf 9372026947921477763116) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825364418639) (lf 1103509463195516966) (lf 69825364418639) (lf 69825364418639)) (node (lf 1121531563521802424) (lf 8560036937906308562980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 35736342749213) (lf 94562832187416) (lf 35736342749213) (lf 35736342749213)) (node (lf 56630687899719) (lf 126459138850916) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041038983332) (lf 7969732107153134878732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244321) (lf 7969786166841337839658) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2751668241) (lf 3514795) (lf 8781650087062056714310) (lf 2751668241)) (node (lf 3288670245) (lf 1008892084880998428) (lf 3288670245) (lf 3288670245)) (node (lf 101553901350691461298454544) (lf 123151745466440) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1071986469458690250) (lf 8191327227616722354196) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 10805715085) (lf 123151744958475) (lf 10805715085) (lf 10805715085)) (node (lf 62125695672361) (lf 1035953265466703912) (lf 62125695672361) (lf 62125695672361)) (node (lf 103971162662587912732344344) (lf 9150621013826612281444) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 132506990739632) (lf 7305793443383040573466) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 10537361555) (lf 1026920777309929483) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956087) (lf 119859653066816) (lf 69823350956087) (lf 69823350956087)) (node (lf 53332690018385) (lf 134705744511038) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162371) (lf 999889283538468900) (lf 3162371) (lf 3162371))) (node (node (lf 123705863938193) (lf 17046683672) (lf 123705863938193) (lf 123705863938193)) (node (lf 48933703852103) (lf 9150449851752004452406) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407277777063) (lf 7969885229540465754124) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260715) (lf 7969885249331675054128) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 548875) (lf 3522881) (lf 1071964475802632260) (lf 548875)) (node (lf 11476983971) (lf 123151745466392) (lf 11476983971) (lf 11476983971)) (node (lf 14698537163) (lf 9150566945342316298294) (lf 14698537163) (lf 14698537163)) (node (lf 57731273498697) (lf 7305631310497920057364) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 9887652990688889487364) (lf 3309935) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3288703019) (lf 1144008871808172072) (lf 3288703019) (lf 3288703019)) (node (lf 12544182333624451366932) (lf 1117021358502264904) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 69826438324327) (lf 8191093041535610290198) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 7748434236364146507923) (lf 123151745089547) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1080969475564880016) (lf 131952938975276) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610245001371) (lf 1103512760522489876) (lf 122610245001371) (lf 122610245001371)) (node (lf 2023543) (lf 7305703374689027883040) (lf 2023543) (lf 2023543))) (node (node (lf 86322065875085) (lf 1026940568519524363) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 123159530176596) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 6124985642184786214924) (lf 7181492323) (lf 7181492323)) (node (lf 3195149) (lf 7969786164642314584102) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1597579) (lf 3178833) (lf 891820483057057854) (lf 1597579)) (node (lf 94569074278532) (lf 10469310492) (lf 94569074278532) (lf 94569074278532)) (node (lf 120959836651660) (lf 1116998268757803072) (lf 120959836651660) (lf 120959836651660)) (node (lf 62129453998121) (lf 747678907372978196) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 647215) (lf 3473785) (lf 647215) (lf 647215)) (node (lf 130304007577741) (lf 1035927976698888232) (lf 130304007577741) (lf 130304007577741)) (node (lf 48934106488855) (lf 9371981933915436531796) (lf 48934106488855) (lf 48934106488855)) (node (lf 131407411994831) (lf 999900282413105174) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 30238247673875) (lf 12885426187) (lf 30238247673875) (lf 30238247673875)) (node (lf 101717107957927) (lf 954857684774584364) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 1103490771363348516) (lf 1826911) (lf 1826911)) (node (lf 16577781943) (lf 8560181050895361425440) (lf 16577781943) (lf 16577781943))) (node (node (lf 6375596059) (lf 10469212184) (lf 6375596059) (lf 6375596059)) (node (lf 11953940559313576148996) (lf 125358956118106) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1603336999258325028) (lf 7305586270103599759372) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211543) (lf 891803991053746214) (lf 3211543) (lf 3211543)))) (node (node (node (lf 11074117765) (lf 3359067) (lf 8191327254005001420868) (lf 11074117765)) (node (lf 127005875298467) (lf 125354795368476) (lf 127005875298467) (lf 127005875298467)) (node (lf 13893198023) (lf 9150593972437638709312) (lf 13893198023) (lf 13893198023)) (node (lf 61030076604459) (lf 882786896194338836) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7600842271574581133446) (lf 123154362793995) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449600047) (lf 1008922871206674472) (lf 7449600047) (lf 7449600047)) (node (lf 48934106505241) (lf 9150621008329054142554) (lf 48934106505241) (lf 48934106505241)) (node (lf 1657386792662138960) (lf 8781623039076013375510) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 1677910037) (lf 15704342539) (lf 1677910037) (lf 1677910037)) (node (lf 16644513974) (lf 12214517814) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195679) (lf 134701583564842) (lf 123710025195679) (lf 123710025195679)) (node (lf 1941725) (lf 828759099465662500) (lf 1941725) (lf 1941725))) (node (node (lf 53328528777233) (lf 12214255640) (lf 53328528777233) (lf 53328528777233)) (node (lf 12027736550504854519879) (lf 139653278580836) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 57731273252903) (lf 7305676342096147333132) (lf 57731273252903) (lf 57731273252903)) (node (lf 3227941) (lf 891806190077001770) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1188972293469110276) (lf 3457381) (lf 1044957166320730192) (lf 1188972293469110276)) (node (lf 10920940892388331929636) (lf 8043735265026314502172) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5704933395) (lf 136347495612488) (lf 5704933395) (lf 5704933395)) (node (lf 1071985919098699946) (lf 8781695095570539806740) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1204243) (lf 131950455947288) (lf 1204243) (lf 1204243)) (node (lf 62125695639569) (lf 1080990361923141672) (lf 62125695639569) (lf 62125695639569)) (node (lf 136354476007636) (lf 9372026982006338224234) (lf 136354476007636) (lf 136354476007636)) (node (lf 811091) (lf 8191327230915257237530) (lf 811091) (lf 811091))) (node (node (lf 14698143899) (lf 105562176553024) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719620923834398) (lf 128655746220096) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1585320401457315920) (lf 1103509465208782916) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3252619) (lf 891802891542118436) (lf 3252619) (lf 3252619))) (node (node (lf 1008894837821505680) (lf 116553870278680) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 7047028807) (lf 1035927976699035702) (lf 7047028807) (lf 7047028807)) (node (lf 131407143526599) (lf 8191327223218675843084) (lf 131407143526599) (lf 131407143526599)) (node (lf 3522861) (lf 1044931877553176624) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 9518817198302440800260) (lf 3227973) (lf 999907981276201030) (lf 9518817198302440800260)) (node (lf 15235113123) (lf 139646433148952) (lf 15235113123) (lf 15235113123)) (node (lf 15772377291) (lf 9371972910223507357750) (lf 15772377291) (lf 15772377291)) (node (lf 62129454243881) (lf 8560009907512451268628) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10537246853) (lf 3441009) (lf 10537246853) (lf 10537246853)) (node (lf 3288703013) (lf 14227767336) (lf 3288703013) (lf 3288703013)) (node (lf 119311307530389) (lf 981901273039814740) (lf 119311307530389) (lf 119311307530389)) (node (lf 110621361578709332567638062) (lf 7305658333195195957270) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10182728842672787832836) (lf 136348502523944) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691405331) (lf 8043600165833586163756) (lf 3691405331) (lf 3691405331)) (node (lf 990912328639266970) (lf 1103503964563554326) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 8121147447) (lf 972878685319921696) (lf 8121147447) (lf 8121147447))) (node (node (lf 720662262378037388) (lf 1117015861950873696) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15235326147) (lf 131955623329876) (lf 15235326147) (lf 15235326147)) (node (lf 15772459235) (lf 666609714825691148) (lf 15772459235) (lf 15772459235)) (node (lf 3326221) (lf 891813892429758502) (lf 3326221) (lf 3326221)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 1044943972181000254) (lf 7158066364012550996100)) (node (lf 1026915284114751620) (lf 1008892084880736284) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 129757137633420) (lf 8265096213702441074752) (lf 129757137633420) (lf 129757137633420)) (node (lf 132506789404901) (lf 828759098391920660) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302673) (lf 3219847) (lf 1302673) (lf 1302673)) (node (lf 1062944631225090188) (lf 1026926274868150312) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 103367511432038939215151174) (lf 9372062998708729348180) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 140203773452463) (lf 882787995705966614) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 47832446984211) (lf 14228185172) (lf 47832446984211) (lf 47832446984211)) (node (lf 100617327796375) (lf 9371900847131911159852) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332690034719) (lf 1103509463061299236) (lf 53332690034719) (lf 53332690034719)) (node (lf 206716307161176) (lf 8560289137286418513952) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10805829787) (lf 1080949679992307736) (lf 10805829787) (lf 10805829787)) (node (lf 15369674949) (lf 136354072559706) (lf 15369674949) (lf 15369674949)) (node (lf 125909316706469) (lf 7305604284502109274124) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326231) (lf 1044926379995037734) (lf 3326231) (lf 3326231)))) (node (node (node (lf 13221798021) (lf 3490139) (lf 7969903275824812474438) (lf 13221798021)) (node (lf 1035927981061849222) (lf 136349911810076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16040714439) (lf 9371999937318829768768) (lf 16040714439) (lf 16040714439)) (node (lf 1630363545428901930) (lf 7969885233938512265236) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 3288473613) (lf 1105944) (lf 3288473613) (lf 3288473613)) (node (lf 11745452199) (lf 123151745466408) (lf 11745452199) (lf 11745452199)) (node (lf 53332287332377) (lf 9371972933313251541088) (lf 53332287332377) (lf 53332287332377)) (node (lf 132507192107241) (lf 7969714100451206758426) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214797333) (lf 16643981323) (lf 2214797333) (lf 2214797333)) (node (lf 1458346) (lf 126456051843126) (lf 1458346) (lf 1458346)) (node (lf 140202699612319) (lf 1103509463866605616) (lf 140202699612319) (lf 140202699612319)) (node (lf 1720444884563640414) (lf 101166076117028) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 87046200935750735069642768) (lf 704536) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 1035941177349128326) (lf 139653412798566) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 108203214782563847118798918) (lf 8781442889593360089100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227943) (lf 1044936280431722544) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138699) (lf 3424615) (lf 8781650096957661364312) (lf 1138699)) (node (lf 10994736874783114616842) (lf 8486511165991677591580) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 6107586627) (lf 1144034160575987784) (lf 6107586627) (lf 6107586627)) (node (lf 15906726061) (lf 828750302432985110) (lf 15906726061) (lf 15906726061))) (node (node (lf 1812127763) (lf 139647037456408) (lf 1812127763) (lf 1812127763)) (node (lf 91882494649641645356941328) (lf 1117024657037197352) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 1794139) (lf 1103490769752735756) (lf 1794139) (lf 1794139)) (node (lf 2007251) (lf 738678303980027936) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236565) (lf 126452897726536) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592305) (lf 14227767368) (lf 4362592305) (lf 4362592305)) (node (lf 123710025212065) (lf 1103512763877933126) (lf 123710025212065) (lf 123710025212065)) (node (lf 3350935) (lf 972867685371740196) (lf 3350935) (lf 3350935))) (node (node (lf 1008911880453062800) (lf 125351037042712) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5973286981) (lf 1144014369366540342) (lf 5973286981) (lf 5973286981)) (node (lf 135805726941351) (lf 6051207677487115059220) (lf 135805726941351) (lf 135805726941351)) (node (lf 3309873) (lf 108863999754302) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 118759604551760) (lf 1335429)) (node (lf 55528357404707) (lf 1035951066443415576) (lf 55528357404707) (lf 55528357404707)) (node (lf 14832722117) (lf 9371999931821271629878) (lf 14832722117) (lf 14832722117)) (node (lf 66528037642341) (lf 738671706910261268) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 139275) (lf 3391859) (lf 139275) (lf 139275)) (node (lf 97318390292645) (lf 15301640232) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 1117009263874195540) (lf 119311307415701) (lf 119311307415701)) (node (lf 140203907735787) (lf 6494019608349008805910) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 117108525670533) (lf 11543863340) (lf 117108525670533) (lf 117108525670533)) (node (lf 1466531) (lf 8043645201829859950636) (lf 1466531) (lf 1466531)) (node (lf 1810651) (lf 134702523744288) (lf 1810651) (lf 1810651)) (node (lf 7986798679) (lf 999887084515213344) (lf 7986798679) (lf 7986798679))) (node (node (lf 990879889489035404) (lf 1080989263955099748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 14161633475) (lf 15033172054) (lf 14161633475) (lf 14161633475)) (node (lf 15504007363) (lf 666609716033650700) (lf 15504007363) (lf 15504007363)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687)))) (node (node (node (lf 303109) (lf 3473749) (lf 8191246189211708604484) (lf 303109)) (node (lf 56628540153895) (lf 94568469331996) (lf 56628540153895) (lf 56628540153895)) (node (lf 6376005711) (lf 9371900858127027437632) (lf 6376005711) (lf 6376005711)) (node (lf 1117024664621465828) (lf 891813891221798932) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1433739) (lf 3408255) (lf 1433739) (lf 1433739)) (node (lf 3288719399) (lf 5771952168) (lf 3288719399) (lf 3288719399)) (node (lf 53332287348821) (lf 1080987063388209238) (lf 53332287348821) (lf 53332287348821)) (node (lf 9372026984762365821102) (lf 7969885235038023893014) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10256777044239291965458) (lf 704523) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 1107986675685277846) (lf 8412697176895033917484) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 69825498701855) (lf 134702523793446) (lf 69825498701855) (lf 69825498701855)) (node (lf 136905775325369) (lf 7305658340891777351716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14966579355) (lf 123151745089560) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 128657893703776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 130307497435301) (lf 828750301761896460) (lf 130307497435301) (lf 130307497435301)) (node (lf 3277083) (lf 8781623047872106397734) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1630343) (lf 3408225) (lf 1071965570347958342) (lf 1630343)) (node (lf 2751782949) (lf 8412580074508629049372) (lf 2751782949) (lf 2751782949)) (node (lf 62128917192721) (lf 1008922871206674504) (lf 62128917192721) (lf 62128917192721)) (node (lf 130307900137643) (lf 972858889278717972) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 663569) (lf 9060286488) (lf 663569) (lf 663569)) (node (lf 62125695688745) (lf 1144034160575987752) (lf 62125695688745) (lf 62125695688745)) (node (lf 66526963769417) (lf 8855491120846208843872) (lf 66526963769417) (lf 66526963769417)) (node (lf 132507124990184) (lf 891813891624452122) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10404098780955983101962) (lf 100064618528822) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 11946770586) (lf 139650191573046) (lf 11946770586) (lf 11946770586)) (node (lf 9371954918371161129118) (lf 134704671424600) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 140204243271902) (lf 1044936279626416164) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 106113677910173) (lf 15435874328) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453701) (lf 136355548954736) (lf 44535120453701) (lf 44535120453701)) (node (lf 128108608643271) (lf 891789696731430924) (lf 128108608643271) (lf 128108608643271)) (node (lf 3424553) (lf 7305793455477668479024) (lf 3424553) (lf 3424553)))) (node (node (node (lf 614411) (lf 3391851) (lf 614411) (lf 614411)) (node (lf 129204227498147) (lf 11543085096) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295916691) (lf 1035953265466703944) (lf 14295916691) (lf 14295916691)) (node (lf 1941733) (lf 8560009908611962896406) (lf 1941733) (lf 1941733))) (node (node (lf 10403094675) (lf 94560953106443) (lf 10403094675) (lf 10403094675)) (node (lf 106114751766673) (lf 11543314476) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275482) (lf 1103473178103300116) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 2023603) (lf 8781388857392947822624) (lf 2023603) (lf 2023603))) (node (node (lf 1946378261) (lf 116557292945492) (lf 1946378261) (lf 1946378261)) (node (lf 106115288670369) (lf 15301640264) (lf 106115288670369) (lf 106115288670369)) (node (lf 1013431976714764448) (lf 1103503968992739416) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3383707) (lf 8781623046772594769956) (lf 3383707) (lf 3383707))) (node (node (lf 2886000675) (lf 136347495497752) (lf 2886000675) (lf 2886000675)) (node (lf 7047159881) (lf 9150539923744552026166) (lf 7047159881) (lf 7047159881)) (node (lf 9076870068535266394278) (lf 675621313334919188) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3522871) (lf 127555697705022) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 548869) (lf 3326271) (lf 972885284000301124) (lf 548869)) (node (lf 11476967587) (lf 1080980466318344216) (lf 11476967587) (lf 11476967587)) (node (lf 12175328519692063694858) (lf 1116992771199778870) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 1908841) (lf 6051252713483388846100) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 8633859947400709554314) (lf 1035922479140667432) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933972254741) (lf 1117019159478976584) (lf 48933972254741) (lf 48933972254741)) (node (lf 69826572574827) (lf 7305649325995941199894) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 14161207443) (lf 9060286504) (lf 14161207443) (lf 14161207443)) (node (lf 1080969475564880044) (lf 125355869110316) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 121510733373595) (lf 134700107169812) (lf 121510733373595) (lf 121510733373595)) (node (lf 2040053) (lf 8191102054232423186464) (lf 2040053) (lf 2040053))) (node (node (lf 88521223397525) (lf 126452897726550) (lf 88521223397525) (lf 88521223397525)) (node (lf 1597507) (lf 17046683720) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 5682263784414951669772) (lf 7181475939) (lf 7181475939)) (node (lf 3293449) (lf 828759099599880230) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597575) (lf 3195211) (lf 1071975470918910040) (lf 1597575)) (node (lf 10773348921001831055364) (lf 1080989262411497496) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14832672909) (lf 1026926274868215872) (lf 14832672909) (lf 14832672909)) (node (lf 57731139051561) (lf 8781388850795878055956) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 647179) (lf 3408249) (lf 647179) (lf 647179)) (node (lf 130303739125901) (lf 17046683688) (lf 130303739125901) (lf 130303739125901)) (node (lf 9003002018649834291348) (lf 8855464092651374805076) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 140203907735759) (lf 891813891356016662) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 954848892909928580) (lf 1053936877918584843) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11437512784544503578662) (lf 1053936877918814252) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1810645) (lf 1103478676735262756) (lf 1810645) (lf 1810645)) (node (lf 16712130743) (lf 891800692518862880) (lf 16712130743) (lf 16712130743))) (node (node (lf 6375612447) (lf 1117024658043895920) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 16643981398) (lf 55531042054213) (lf 55531042054213)) (node (lf 1603338648727339076) (lf 6051207673089068548108) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3227925) (lf 882796791798988838) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630683653) (lf 3490135) (lf 999906875724660804) (lf 4630683653)) (node (lf 10847144912193109426215) (lf 10469687324) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 6375989319) (lf 8486511185782886891584) (lf 6375989319) (lf 6375989319)) (node (lf 136355549880548) (lf 891794094777942036) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 1433759) (lf 9060024331) (lf 1433759) (lf 1433759)) (node (lf 7449468971) (lf 136347495497768) (lf 7449468971) (lf 7449468971)) (node (lf 66526963769431) (lf 8412724223781565628506) (lf 66526963769431) (lf 66526963769431)) (node (lf 62129856913457) (lf 999881586957221910) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 100066162565254) (lf 15301640203) (lf 100066162565254) (lf 100066162565254)) (node (lf 12886417590) (lf 105565330604086) (lf 12886417590) (lf 12886417590)) (node (lf 105785658228184424664121374) (lf 1103478677137915946) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 1121530463204868280) (lf 8781397866791225835556) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 53328528793629) (lf 94563771711512) (lf 53328528793629) (lf 53328528793629)) (node (lf 56630687883331) (lf 128658162139236) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 8781388846397831544844) (lf 1892455) (lf 1892455)) (node (lf 3277089) (lf 101166478917674) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4899151889) (lf 3375461) (lf 1044946171204337738) (lf 4899151889)) (node (lf 57727649128485) (lf 1026906483658915868) (lf 57727649128485) (lf 57727649128485)) (node (lf 1728595) (lf 125351037157448) (lf 1728595) (lf 1728595)) (node (lf 1071986469458690218) (lf 8560262109091584475156) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 11879456909) (lf 125353386082328) (lf 11879456909) (lf 11879456909)) (node (lf 62126769446957) (lf 1080989262411497512) (lf 62126769446957) (lf 62126769446957)) (node (lf 136904298930389) (lf 9150639028225121796196) (lf 136904298930389) (lf 136904298930389)) (node (lf 974947) (lf 882790194729222170) (lf 974947) (lf 974947))) (node (node (lf 120407060603027) (lf 1080963975187660854) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 123158187999296) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690018337) (lf 1103490773510832196) (lf 53332690018337) (lf 53332690018337)) (node (lf 3187075) (lf 7305793448880598712356) (lf 3187075) (lf 3187075))) (node (node (lf 123708011454621) (lf 1035933474257109016) (lf 123708011454621) (lf 123708011454621)) (node (lf 57729796874311) (lf 954863182198407222) (lf 57729796874311) (lf 57729796874311)) (node (lf 135805324288199) (lf 8560181039900245147660) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309867) (lf 8191246178216592326704) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 286739) (lf 3547567) (lf 909835988728627270) (lf 286739)) (node (lf 12013854883) (lf 125351037157400) (lf 12013854883) (lf 12013854883)) (node (lf 15772278987) (lf 8486511180285328752694) (lf 15772278987) (lf 15772278987)) (node (lf 57731273498665) (lf 720657309608706068) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 95118293082253) (lf 3342703) (lf 95118293082253) (lf 95118293082253)) (node (lf 26941055131661) (lf 12214255656) (lf 26941055131661) (lf 26941055131661)) (node (lf 1531270608053633044) (lf 1144042956669141064) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 69826438324303) (lf 8781388851895389683734) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1220629) (lf 125351036780555) (lf 1220629) (lf 1220629)) (node (lf 1080969475564863632) (lf 136350985551916) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 999920078253867210) (lf 134702523662358) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 8523817079) (lf 7969786161343779700768) (lf 8523817079) (lf 8523817079))) (node (node (lf 88521223348365) (lf 1053962166686400523) (lf 88521223348365) (lf 88521223348365)) (node (lf 13356277955) (lf 125358553464916) (lf 13356277955) (lf 13356277955)) (node (lf 6913024067) (lf 6272559594774731063308) (lf 6913024067) (lf 6913024067)) (node (lf 3244301) (lf 8560081975002093977638) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1335443) (lf 3211601) (lf 972885277557686334) (lf 1335443)) (node (lf 125355869642914) (lf 864776894657396764) (lf 125355869642914) (lf 125355869642914)) (node (lf 129755929673868) (lf 1144019866924679232) (lf 129755929673868) (lf 129755929673868)) (node (lf 66527500509225) (lf 8560036929110215540756) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593105864873607178) (lf 3506553) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 130303739076749) (lf 105557948629032) (lf 130303739076749) (lf 130303739076749)) (node (lf 47834326425623) (lf 8855491114249139077204) (lf 47834326425623) (lf 47834326425623)) (node (lf 131407411994799) (lf 1044936278686892054) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 30238650343447) (lf 12886040640) (lf 30238650343447) (lf 30238650343447)) (node (lf 101717107957911) (lf 8043735273822407524396) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332690034775) (lf 134701180911652) (lf 53332690034775) (lf 53332690034775)) (node (lf 2039929) (lf 972865486348484640) (lf 2039929) (lf 2039929))) (node (node (lf 4228112407) (lf 85766739034136) (lf 4228112407) (lf 4228112407)) (node (lf 14295802051) (lf 126458467762266) (lf 14295802051) (lf 14295802051)) (node (lf 1603338648727093284) (lf 675616915288408076) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3227927) (lf 7969885243834116915238) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221601413) (lf 3391835) (lf 8560262135479863541828) (lf 13221601413)) (node (lf 127005875364007) (lf 126454307012636) (lf 127005875364007) (lf 127005875364007)) (node (lf 14966972619) (lf 8634103152771341254720) (lf 14966972619) (lf 14966972619)) (node (lf 58830516477995) (lf 8560172037099036901396) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187857) (lf 85770966892568) (lf 1187857) (lf 1187857)) (node (lf 11879702699) (lf 1026937269984591912) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 9372063002007264231514) (lf 66526426882073) (lf 66526426882073)) (node (lf 1657386792662138928) (lf 8560289131788860375062) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 2214797335) (lf 15704612970) (lf 2214797335) (lf 2214797335)) (node (lf 136352328261814) (lf 119858981978166) (lf 136352328261814) (lf 136352328261814)) (node (lf 140202833862863) (lf 1103509463463952426) (lf 140202833862863) (lf 140202833862863)) (node (lf 16376496348) (lf 7305703376888051138596) (lf 16376496348) (lf 16376496348))) (node (node (lf 53330676293661) (lf 12885426200) (lf 53330676293661) (lf 53330676293661)) (node (lf 12027736550504854511682) (lf 128658296356966) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 56631493189671) (lf 7969759128750899150860) (lf 56631493189671) (lf 56631493189671)) (node (lf 3309861) (lf 8560199070791429079082) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1188989885655154692) (lf 3506533) (lf 1071978764487606352) (lf 1188989885655154692)) (node (lf 1400875) (lf 8412670146501176623132) (lf 1400875) (lf 1400875)) (node (lf 6107619411) (lf 139646433149000) (lf 6107619411) (lf 6107619411)) (node (lf 16175177963) (lf 7305604289999667413014) (lf 16175177963) (lf 16175177963))) (node (node (lf 1543675923) (lf 131948911722507) (lf 1543675923) (lf 1543675923)) (node (lf 91880723694654925561987088) (lf 1117019159478976552) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 16644776148) (lf 9372063014101892137072) (lf 16644776148) (lf 16644776148)) (node (lf 1666396739890462770) (lf 8781623041275036631066) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698111123) (lf 105557948629003) (lf 14698111123) (lf 14698111123)) (node (lf 96114251527134608588390430) (lf 131954281152576) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1585320401457315872) (lf 134703462613062) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3260675) (lf 7969885242734605287460) (lf 3260675) (lf 3260675))) (node (node (lf 1008911880453079196) (lf 5771952152) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 48933703852101) (lf 1053942375476953142) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407143526567) (lf 8781623033578455236620) (lf 131407143526567) (lf 131407143526567)) (node (lf 3178801) (lf 8191327243009885143088) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 1044943977549987910) (lf 1106053)) (node (lf 8338730055520019054755) (lf 1008926169741606936) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314800843) (lf 9150620988537844842550) (lf 129207314800843) (lf 129207314800843)) (node (lf 66527500755017) (lf 8781370836397368541204) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11610988677) (lf 3457393) (lf 11610988677) (lf 11610988677)) (node (lf 26941055082509) (lf 704552) (lf 26941055082509) (lf 26941055082509)) (node (lf 121510330785989) (lf 1008922871206690900) (lf 121510330785989) (lf 121510330785989)) (node (lf 110621361578709332299202606) (lf 747680006884605974) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 83418980732527781374738436) (lf 139646432772107) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1499315) (lf 8633895976193365557292) (lf 1499315) (lf 1499315)) (node (lf 999919527894007962) (lf 1103509462121775126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8523800679) (lf 1044936279357980704) (lf 8523800679) (lf 8523800679))) (node (node (lf 990879889489084564) (lf 1117015860944044043) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13624729795) (lf 136353669906516) (lf 13624729795) (lf 13624729795)) (node (lf 15369789635) (lf 7231790286609372577804) (lf 15369789635) (lf 15369789635)) (node (lf 3162383) (lf 909828290939273254) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1089541) (lf 3375445) (lf 118753162035262) (lf 1089541)) (node (lf 125355869642884) (lf 1035913683047612444) (lf 125355869642884) (lf 125355869642884)) (node (lf 1695823) (lf 8634031095177303195712) (lf 1695823) (lf 1695823)) (node (lf 136904835916005) (lf 792714903646765076) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 1062946280693858444) (lf 1080969471201902632) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 103367511432038939215151126) (lf 1026940568519524438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9372026984762366017742) (lf 7969876227838769135638) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10256632915856673923090) (lf 14227767307) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 135801968320663) (lf 981879282807259180) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690001999) (lf 1103512761596231716) (lf 53332690001999) (lf 53332690001999)) (node (lf 206716307046488) (lf 8781650066171335786528) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 10805829783) (lf 327704) (lf 10805829783) (lf 10805829783)) (node (lf 14295801989) (lf 139652607492186) (lf 14295801989) (lf 14295801989)) (node (lf 130307766132933) (lf 693631313797922828) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162395) (lf 1071947978161913894) (lf 3162395) (lf 3162395)))) (node (node (node (lf 882795696851353733) (lf 3277151) (lf 972886377069412422) (lf 882795696851353733)) (node (lf 1035927981531652230) (lf 139648446742556) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040845519) (lf 9372026958916594040896) (lf 16040845519) (lf 16040845519)) (node (lf 1630361895557480490) (lf 8191246162823429537812) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 5435957261) (lf 1138712) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 136347495612456) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865737) (lf 8855473106447699329120) (lf 66526426865737) (lf 66526426865737)) (node (lf 132507192107185) (lf 828753601236353050) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 5972893717) (lf 17046757502) (lf 5972893717) (lf 5972893717)) (node (lf 1458330) (lf 128655075131446) (lf 1458330) (lf 1458330)) (node (lf 1144037465621479630) (lf 16443179070) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 1720444884563640382) (lf 891813892295540772) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 87046201075363972919820304) (lf 14630469656) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 126457193447558) (lf 131957099724906) (lf 126457193447558) (lf 126457193447558)) (node (lf 108203214782563847118798886) (lf 891813890684928012) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3260711) (lf 1071957878195994672) (lf 3260711) (lf 3260711)))) (node (node (node (lf 106507) (lf 3457383) (lf 8781695132953935151192) (lf 106507)) (node (lf 10994736874783047434250) (lf 8634085118581622439964) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6107586579) (lf 1026943867054456904) (lf 6107586579) (lf 6107586579)) (node (lf 16175177957) (lf 7305631311597431685142) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422740499) (lf 10470088732) (lf 3422740499) (lf 3422740499)) (node (lf 106114751783085) (lf 1144046255204073512) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905995) (lf 134699570298892) (lf 52232909905995) (lf 52232909905995)) (node (lf 2007219) (lf 7305649331493499338784) (lf 2007219) (lf 2007219))) (node (node (lf 18143888236557) (lf 128651921014856) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592289) (lf 704584) (lf 4362592289) (lf 4362592289)) (node (lf 123710025179297) (lf 134704670638160) (lf 123710025179297) (lf 123710025179297)) (node (lf 3482023) (lf 999889283538616356) (lf 3482023) (lf 3482023))) (node (node (lf 1335331) (lf 126450682888216) (lf 1335331) (lf 1335331)) (node (lf 7047028805) (lf 8265096208204882935862) (lf 7047028805) (lf 7047028805)) (node (lf 131407143297191) (lf 6124994653782087483412) (lf 131407143297191) (lf 131407143297191)) (node (lf 3326257) (lf 12348686398) (lf 3326257) (lf 3326257))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 122058139484240) (lf 1597573)) (node (lf 55528357437477) (lf 1053965465221333016) (lf 55528357437477) (lf 55528357437477)) (node (lf 15906463941) (lf 9372062982216054931510) (lf 15906463941) (lf 15906463941)) (node (lf 62129454227529) (lf 7305649324896429572116) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 253969) (lf 3424627) (lf 253969) (lf 253969)) (node (lf 97318390292621) (lf 15435874344) (lf 97318390292621) (lf 97318390292621)) (node (lf 121510330671253) (lf 9150566961834990714964) (lf 121510330671253) (lf 121510330671253)) (node (lf 132507192090831) (lf 7305703369191469744150) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 85771907383428) (lf 94562832187403) (lf 85771907383428) (lf 85771907383428)) (node (lf 1466515) (lf 8855301941074556616748) (lf 1466515) (lf 1466515)) (node (lf 14832853149) (lf 1103490771094913056) (lf 14832853149) (lf 14832853149)) (node (lf 7986798647) (lf 7305793446681575456800) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302559) (lf 1144039658134208523) (lf 1302559) (lf 1302559)) (node (lf 15235375299) (lf 15301640278) (lf 15235375299) (lf 15235375299)) (node (lf 15504007331) (lf 7969660049559096819724) (lf 15504007331) (lf 15504007331)) (node (lf 3293455) (lf 1044936279760633894) (lf 3293455) (lf 3293455)))) (node (node (node (lf 565253) (lf 3490133) (lf 8560181070686570725444) (lf 565253)) (node (lf 56628540137507) (lf 100066027552796) (lf 56628540137507) (lf 56628540137507)) (node (lf 7449747535) (lf 981890277923536960) (lf 7449747535) (lf 7449747535)) (node (lf 1117024664621465828) (lf 101165002522644) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695883) (lf 3441023) (lf 1695883) (lf 1695883)) (node (lf 4228259887) (lf 119852807815208) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 1117015860944044118) (lf 48934106603593) (lf 48934106603593)) (node (lf 9372026984762097385646) (lf 8191246163922941165590) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 100615985488019) (lf 14630469643) (lf 100615985488019) (lf 100615985488019)) (node (lf 9076626847213796245654) (lf 8855419034664868462636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825364451415) (lf 1103490771497566246) (lf 69825364451415) (lf 69825364451415)) (node (lf 136904835801273) (lf 747687703466000420) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14966579351) (lf 126450682626072) (lf 14966579351) (lf 14966579351)) (node (lf 1630279) (lf 131956428636256) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229124) (lf 7305631306099873546252) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293467) (lf 8781695105466144456742) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2751602693) (lf 3440993) (lf 8191327255104513048646) (lf 2751602693)) (node (lf 3288670247) (lf 8486367050803601473564) (lf 3288670247) (lf 3288670247)) (node (lf 12396644407632502259728) (lf 1026937269984591944) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 131407411962027) (lf 999880487445594132) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 3288604689) (lf 116557292929048) (lf 3288604689) (lf 3288604689)) (node (lf 62126769446959) (lf 1035951066443415592) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332287234073) (lf 9372026976508780085344) (lf 53332287234073) (lf 53332287234073)) (node (lf 1085498367919587504) (lf 101165405175834) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590831888008332066826) (lf 100061329932299) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532525) (lf 12885491776) (lf 532525) (lf 532525)) (node (lf 1144037465621381278) (lf 134705074077790) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 17114775790) (lf 891802890870964260) (lf 17114775790) (lf 17114775790))) (node (node (lf 123705863954589) (lf 15704342552) (lf 123705863954589) (lf 123705863954589)) (node (lf 48933166964805) (lf 139654083887216) (lf 48933166964805) (lf 48933166964805)) (node (lf 128108608643239) (lf 7305793435686459179020) (lf 128108608643239) (lf 128108608643239)) (node (lf 3162411) (lf 882802289357127728) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1155211) (lf 3441003) (lf 1155211) (lf 1155211)) (node (lf 15772000427) (lf 94562832187432) (lf 15772000427) (lf 15772000427)) (node (lf 14698569923) (lf 1117018059967332424) (lf 14698569923) (lf 14698569923)) (node (lf 15906676909) (lf 6125057705276382412822) (lf 15906676909) (lf 15906676909))) (node (node (lf 12013707411) (lf 1105960) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607917) (lf 116559775957036) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224209946) (lf 1103478675661520916) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 1859795) (lf 828753601639006240) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 1053958868151468043) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115221553312) (lf 15435874376) (lf 106115221553312) (lf 106115221553312)) (node (lf 123709958095008) (lf 1103509466550960216) (lf 123709958095008) (lf 123709958095008)) (node (lf 3178761) (lf 8560289139485441769508) (lf 3178761) (lf 3178761))) (node (node (lf 3422871587) (lf 139646433034264) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 981884780365398070) (lf 1663051) (lf 1663051)) (node (lf 8781695141208057757862) (lf 7969669061156398088212) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162431) (lf 130854232637502) (lf 3162431) (lf 3162431)))))))
set_option maxRecDepth 524288 in
private def p38197 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x481e18080cca40b03a40f6515f815e457c09c520380de480600383c88837021420d51ff80b60b4406651fd87e6117a8fcc1ab00f247e28fdc323228d47e607a8323230147de05c830ca3d747ac20d51f5807202328f9c7830fc547c621c838d23df0fa41e551e9a3d202ba8f6c82d08c147ae01380cca3d31e6c8f3c78300e11e863d080aea3cb1d4c1b851e3893a13aa8f0c49d09e5477e0a781388813193420451dd86420942851c5692145476e3c18830a343053c8d051d98f2e02ba8ebc635045d475611b8242a33b1cfc1a5489d916e227437747d9a33a1f628e9c25d007a01b28e8c7830fe5473e0a780d904be0af48a351cd807e0fdc03751cb86f20bca8e4c56908c9471e0cf80b5018e1d4c34b836f0d860dcc1865147a2ce21643ec8241001e00148a351678f0e1ecc8b3515da2ba091a401c88b1005452e057914b03b147168b087baa29b0054057914d0ed11f9e42c87e6a38701640df8142a37706ac03c91ba902b228c40a51c1840e0aca8dfc6d92149208e4048822a37b063c86451bb86d2057440288590f7d1f463e880aea373013415191b7840e08b23ccc799015d453e057914f02b9428e057846521461e5a8dac2d30db91e9601d80d902ea01bc3d28114a367039c18251b1a306074a8d7c72f069946b6068808900de46ae3c1878ea35303d409b51a788de14bc27e51a58a5e3352898c05b2261468e235848884e301ec13851a181b2068c0e9813722c21f128cfc83510121e528cec8590f2545de03f80e7055245da3b8c7711069466e4ef8b93022629428ccc2d104a1448623584db22411de63bc883ea2630b448985197a1a615ba8cac70f0e65464e45e884f916e213a8c8c56f21a61cd2454c8ab11511e7e3cf80aea31f211c43288c2907322dc41c518d83ce0e128c5c7190a721d628c4c60b212944ce0729132917322ec45c91188f4b1e9445a8780a30f02bc8a687e08fbf22cc3ef518583fa174412447d591461f528c1c7c50f07228c3c1517d84be45f28c0c0af22be04f28bfc7e10fe20bc28bec03b00d91e3645a878ca2f71fbc1785179a10a219a89fc6ef227e219a8bbc04d013545d603d81fd22d609cc3e99173916a1f828aed15d0fa91f463cb88b30f151dd64118771815e1dd43d047678fa21f643b387710efe20848b9481d8f3602ba3b6c0af0f2e1e6c3b3876d0efe20748b9d15900e145c6451881ca2df1f6442c8820a2db113c2b0516b83fa090a8b4c38d09620f3a8b3c06d000604da8b2c08905de1e343f8c8b50fe1458e8af80aea2b7456c057516191461eba8afc7af22bb228c3cd515b8f3a430409b47f58ee21fd28acc0070795455e3468b08a26701fc0c791328f5722cc3d55155807a03640a7913580da02bc89a877e8f7b222c3de5143a2861f428a9c1a9026d454645987d08f7322d43dc4819916620628a7c7b9229b22d43cc514ba26a1f0a8a4c0fb02811ec63d8888b0fad451e09b806d228b1eac8a1c8b30efd450645a87a4a27f22ec44d50b9810a42e289ec7710fb144ee45e887d916e21f211bc7d9015e1dc43cf422f845e007411b513983fa090289bc2ef0fdf02bc3f7913591661e5a899c04b013544c61028250a25f1274092489791821b3c3bbc777112d44b638787572257421c3985129803e00cc116512788a61582892c4e3139542263879088a1af1a8c3af47fd89ba116c31490d68ef71dec3fe5123841e08443825121891620fc39a87798ef222ba3bec77d1171447e0e5856ea23b024421a511b8e22185c39851198e1e1d623bec77d114a1cd288bc71d078a12d288ac7270e0e0d143a250f98e0e43e2889c70f0e6944461058034a21f15bc234885f221b20ec245510b8e361d62884c839116e2172883c46f09f94416235848aa20714743a75101898a0f14831489f913e1bba41dc8ab107543fe391875ea1fb20dc426c8bb109943ee42688bb114943e631c8740a1ef079c2c150f58dde2144455889ea1e712d4878c837108322ec42050ef86ae0d6418e8286a1db0e14875c30305f60332874c6d50e9d439e10a82d7050d439639084c9026612da871c6f3212d438616a8286a1bf149c33e83b50855437623584770756005440888b30ec9436e339851d082a10aa86cc7550d9a22e445d8890a1af1cc486ac56d21a722a4455885e864f1c6c1b28326a1a312fc867c4690911433607f811ea197021422683970835432607d811ea18f06fc2ac47ff91661ffa862c0b9019207b21e9c05d07a5430e40f90c191161ec285fc5dd0bce1c1285ec0bf018a00d2105c20904161c1285dc05d089a0f4a85cc44f083542de39f84f2a16b1b7437282d308ae0332859c101090542c62918430a15f06e42ac41f58a4610d20f7c1f5016a07ba856c6810e9d1d1e3838746a1571c1c3918744a1530c34853c0c703e14296074837d0619428e459882ca1430b4c35f509f837207b42ba874e8ab701741c783d48aaf156c0648556a13b1c542708734a1371a0484cc6f5212f14ac3a750958e6616a4849c8a710d322dc43450918dea423e340908d8a461d3a845c5f720f942263998757210f2294842c8bb1171420e38984cf0e6932f608581709943420c65084c11979420e26384d31935420631784dd0e6d30e638a8734966730e41af8b32a0ff11ec23e8034a0fb083416a8258a0f714bc83cc46f09f5) (ReplayFast.packedGroup 6 0x1952903c2f9240d4bce378874ea5e31aa435381df0afd4bbe35480cc83bf07940ef80cca5db19c43a752eb85fe0e12974c27f0ccd4b9e13f8354a5cb0bfc37052e3840e0a1a970c07d00f64b5a96fc7610ebe0d5416b84570d754b76454887ea5b7469c96cc85111521cd296bc5870cad4b562358500a5a720740058242a5a301fc07280cca59f006c11652cd8a3a1452965c38f07a5483690685d6a593106c1c881f4a58f014411952c58f1a206a961c38d07da483e1e5920f00e122ce25888b3218604f2450c8a10f561e2a960c2bf06f20da295fc70904654af601f80db04d60fdc03852bb8b36199295cc2bf06f21e7c95bc80506d14ad6292819ca56700fc1f183cb2563483c0374fe19fc23f941fa8fdc9fc30f8c1f58fe0a55f02042a7854b019a008c0b852ad8d0210ca955c50b19794aa60d78323026d4a9e1c7925aa4c7035c022808ca2ff19c49314227851607ec8bf41198f4e1f343b58227023146b616181fd064646b291cc03d00e1168e2d19238a54b00c407f810107b617b62f685f30e094a8e3a88560a543149c94fc70b0e9d4a7603f819aa53714a43a7439b87360e64382514f80f60b148a7518780f60b148c352998a4610aa8a1d143048546a619191a90f6209028d6d1ad04ed4a5e353875ca52b07e48e99293a2860902948c45307b54a3e21e8864a51b00e41f9928b80de46ac04552898f1220d423252878ce619aa942c5950b7d4a0e33786698d3a19a2940c2d30db20c2290bc059242d49fe155874ea4fb19e43a7527b8356057293cc31706b549de33d82b4a4eb19e484b52738d7e1af4938c59b0cd549be1c483c8a4db1a7c066526b8cea0ad2934c14324cf00c41e9526588a60f62931c5950cd5089e1d28226a4c3166c300525f8cde19aa92ed18303a9496e22983d2a4b31b0c32052578a4e128a92ac3bd0cfa42c2929c3210691480643287a10efe208c9008070a4a310a43a7524f8e0e1d3a926c4b1027947b643291eca497216434a52498f521dba923c025045949162e383da855f0abc3a752438a4e1d3a920c20b046948fe22a855aa397036c1fc91caa35b46b43f1521987120f2a90ac455019945fe15d917f04e547f6416845ea3f319cc3a751f58b760ef28f7c38f0779477e0c9874e872b148c0f84393872a0e4c38251d9835a21928e7c06d228a454a8e5c6c9087e11828e4c2bd04b643728e3c1250a52066286ec0d500860a5c86e51ad8faa44e28bac14f22a50d0639f864486730ce437e8340a2df45bc1e547e58fca200c1b4479b80b61e6a8b2c44b238d437603b91648f5f01dc3d7447588ea43728b4c0e324291dd62208774a2ab068c8aa50a981ba47f245dc43d239122de15f91ca881301f420448b5859247e2459c44322d11e9607887a4915701dc8d648a381d242a2450c1a32431227e0d191de9137068c8e74899887647ba447c07723e92236161917491170144116415d80f20572046c077011909ce03d827282bf01e40af416180f20582044c0770111101603e8404880701f4201440780fa101a045c077011509de03d827684eb01ec13a48879156227a43ac8ab10e9211645588448ff722ac3fd47dd91561f72435c8ab10d51fae45b87ea8ed7228c3b547cd91461f323d3c8a30f4d219645991d88ecb22cc3b248259166221a407c8b310492036407880c8fdb203c3f6486390ca218a42ac86510a9211e4328846907f219441f48819132220243bc89910ed21b644c886c8ee722ec3b9487b917621ea438c8bb10e12026404888e909720244254835901220d240bc809102d216642c888c90f3216443c47cf90b21f3a42bc88b10ad212644588488f8f222c3e34769916a1da2409c8b510251f2e45a87ca8ddf2284377477391361bba00ac77300291dbe3b780148ed71dac00a47698ed200523b2c765002946c606c91b0a47b06ac1628368a2a703d48a9523b834248ea8ccc05b2331439e04190e6a1c3020c87050cd80a243322e0c7090b81422e02d908a84a3016c128425980b6096212ac05b04a9094e02d825284af016c12b428781060a1a3a0c7070e81128e38584a2828f01640a3414980b2052204dc07f0135051602c8144828701640a145bf8e1216fa2e2c7090b89170e38485c2894f1c2c25344a18e161282252c70b09491d0e38387428e8b1c1c3a24cbd810232f20b8c08102e10f5e02e83d687b301741ec50f98e4a43e285dc397217541f602d907ca36346c4036514980b2452291dc07901e205d40ae52398b4200d28bec0db22f948de33786e4a46b19f43a7414180b206dc0a047f1857e037c1bc82ee8fc31fc43f052338d0210aa8d4c1ab064646a21eac02300620f52918c04b023d48be0dc857703d948b62bb81ee87b701741ed522b83721582914c49b0251489e33a82b2a44b1a743b15223a2ce201642c8804a44306bc8a3521f8a722cda415c809105548763c587b791661eda90dc07701aa0a5c0218088a43303bc0a58136a42f06dc0665187a30e09da8eec2d70d811e7630990d8815f1e7405747af8fa202323d4c88b0f511e6e057879b11461ebc8ee8136a42b0fa4909c6c908c148463428af6a41f20643bf477580fa1dd48f8520d913a21ca204c38d081145768ae80aea2730b0c89c4827916a209a905c083059e0332904c06b14311e5e057879711661dfc038800523a9)) (q (ReplayFast.packedGroup 6 0x16c02c806b12b625d411e8fb51d2e09ac0a78f8b06fa51aa7f6c72300b6005c01288dd11b23cfc119947728be3ed4474c23d11d123fe38388ff28ea51cca3888e3039e233c46e80c30166016c79f94771f6a097c7f683050556425aa3bc05d00b60fb41318faca8e30744a385475818202cc0f9946aa8e725b403588daa8e301ac4b94f0780b63c1c1318f34a8df0a74182546d8a3e1d3aa35c05b1e06098c7984f3f80b651ac13482631e7d51ae02d8fb504ba3de2789c05d00b23a9c0a78f12a8d323a446e83c511c1519e46889090266240a7fbc05b00b20ce47fb5465829e23527a6c25f04ba3d32a31c95b047a25d27fbc05b00b23aa47cc8ff706462364481806b12b5518612f88d0a8bf017402d945d8b261802a2dc05d04ba3d5aa2cc017004a08caa2bd40f26195156420885aa4071e1440f83e92405514e33086630bf54b060d292c0a8a30af48ea544f8ece090aa26c6ff0e06085aa25c31706ad51260dd8142a877035c0d6817b09f2022c90e943a87bf0e241ef83c8a88f0b2c12151e7a3ce20c2a22c8151051510e22a83daa88317ac9dd543f819202e40f9543d85aa083415090e10cde0c22a1dc0f102f6057aa1cc72b0ebd50de8918250a86b425c04d543389f205828f2c1b3059a4792a18c1b10f3d4f8e0728189013522361cf87048fd30b0c12442e9835e04f2171c07d0c9a07f417191d5048622343ed82e910121a4a171c2e304e61fa48b988090f320bb434942e385ca0b8c9f18692a85f07a42bf542da5a24b22a15c88110a550a696490b0a84f050c1a1542593b629340898b8ea847016c129802b0199508645388690b4d507e351941d8e521d72a0dc7110e6150661d394178b0e169aa0ac5250afd504e3958760a6d314cc9b486ed0dd2194489d8754a6d314cc9b49408a8231c3c398540f89a2187ca06c3a72655502e20a8432a6731a1c2c393390ca1502629984faa80f1a142c68650a80b1a0404c82b2a4e302140419270a8070b6c367500da01a0f8c80c54019f0a3e5c3268fa0a7ff21ac44a5255847a3e7a8a1d14300e10066042807f005a006492a842ca38f044c8e350d78e52435a9fec21f0b5d4fee087848aa41b08f490653f98e4a1d0a9f7c52327dd4fde29686830ec519a63378668a7eb20fc24453f380fe00a400c8081024a066a9f8c52b0861380e7058e0302ee364a9f7c67927c14fb6341875ea7d701fc00c8083005608cc15a53e98c4a42529f3c74d05654f6603f808127b14f9634b93e390b21e7a9f0c08500fe10c29efc21f27bb161c2d453db8c561cca9ecc52503ce06629ebc0850102146c9eb493991f6235c0898938a38f11a4261848aa1e31c8409984c3022612dc878848a832b01fc01480190102471c0ca53d788f214529eac74d03314b0e03f8019010600ac3a792bf05691dee22092c28cd30214041866886531c5419487350ef622c29e9c53309f94f4601c806f2356223a9e7c77909154f3634e86e09b8305ec6e053cb85aa083412953c9a39a4f1e8a28136a78b0b449dd53c38dce1bb425a53c18426085438253bfa0f6131c297884f10ba15ba9dec07b05761e7a9ddc20504a54ee62bb855ea76f07e43b253b581d20df418253b384d63e7a9d8c2c903662072111c25d03f2088a9d7d3af0aca15ac79253afa09a15a479153ad8e2e1d5a9d5c5232753107c3a753a781d24e960dc80cca747401c1f9901ca74311541ec539f859e0a1c184866f0cc922e645c88a4a73b11ac27e539ba1261cca2d6c5870b594e6696e8652a72f1b3c9cac77711594ac695883c8a727367c0a98d84a723464c27e538f905600529c6c3470e891bae22a875c865703946ce4325864a1bac19542278c9a089a9c5c03901153ade1fc83f31d6d4e2640487e8a38b05348e25387835203d40ae5385a3b611829c1d0cb270319cc333537f81de03d46c3537d8ed21e028e2c0ef02f606a40ae91c5027147ce8f98270a6f701549bcc5bb04654dde02a80348b3b16749bac72d0e091f8615d82ef0fc209c29b9c67d0b854dc636482f2a6df06ec0818148a67f113499f51638346458c09d536d8ca64dae1378354a6d32154461885311021a1c328830f8dce1d52183c30f016e0c1a9b3c38303221d3a9b2c31706a915062a0868f0ea94d8e295809903394d869b09363154a18845e553638c56187454e536197ba2a8c3128bc8a6bf1854367535da6ae14e441b935ba10a1d52887c4bd221d4d662c285a8a6af11a425e848aa6ab21c4433535390d216a29a8c86311854d3e3128730a69b1484250534b8e1e4482091c1290036048a9a4c6870ead4d1e37f85bea68b11e4250534389ce4cb29a0c66f0e9d4cfe1cb83daa67b19fc3a7533b8e0e42b299cc5a7266f21ac43f53358cee1b92999c6750e9d4cc6212874ea65f14cc2b7532d8a3611e4251532b907221a42d386ed09114ca629f8502a64f11e425253258e121d3a991c6830ea94c8626e8734a63f220432b531d876a170a98dc27f06b54c663438654a62f165433253158dee1d3a989c1e707054c4628e84150a1d4c3e41c8539261b21742b6530b8b3200d2984c53309fd443603c807d25aa11ac8868850a60f204c4175305914e1cd2981c51d26031c2491a52ff8a3e05a428852fd823a129297dc5990b2e00d297cc4d309120e8c21a52f788f2143a97ac07d00f6) (q (ReplayFast.packedGroup 6 0xfa4a3c8e4ca8fb238c035890aa8f351e47698e20a8f3016c716945184ba242a724c3eb07da0fa430180591cbe38fc72e873f0aee383c06c8ff700b638b471f80591bfa238446288f3078a12bc25983c10e6222940ff820105923922100c1a3015e1e7c3e3913d034609241908133069e0dcc0ec41ff840207fc3b9520f8e6247863b988a48c07158c301514d903e45c4860881d001204e22e9c5930b81173e07c874e825b191c32285930b8503e606180b30db6191c33f830881ef0af43cc879f28a21da489e85d30b9e03dc07c82410ee604b4452873111e5180e8a691e10c0e25c490783eb28f2180aa2cc2c923f5245602d8fb3057a097402c8ec5018202cc0a78f2f03da07cc0b9818f06e643746f44603a41e0fac1f191e10c0625c4097805b004a411448a92c78b764b1a48ac9151eea09747d9520f825e483c4b8805d20ad4786301897100ba5164a3e83fd07ee415c097805d23c240e2a3ec05d20b551664b883e307da41241f5812f0c0647841f6897120d5180e4b894590c0651ee1f68e608c0725c402e8e528bff180c37c85fea8b325c402e8e5312e20f8c1f58e4d28fa51eca2c8e20a8f7181c02d8e2d04ba04bca3d547f818202cc0f9547d80b638b4303812f0b76388412e947b922a51e686a8736a8eb40448fac3e32009417e013801723e93b4e2dd94589b6b36d4769817b1b7d36d60bf81751b6925c64b883f307f60fe41f4812f018a030402e805909e2417c75e8e550ab2053499688f311c2237c3bcc7370ef243424b8c3f307f60fe41f4845b025e0304059805d12e207b40c884f11ae226763a793011339518e3d5813692e30fe41f4812f018a030402e84f11ae2417ca31855912e2440a4d3c14f1e3d268e02e80591cee0534706499d8cf2268c4d3899d0b0e508439b54738e1e1d52a38c25d11a1516e20a8664a58b0c8c1649162a41f137426f88f2a29b04bc27850338d02026421a4fed8b8e19127c5c12f09e53cfe3948f8a9e270e3420149a18182008c84b817092db146c3a7495b8cf223a624c929e91bb22bc0e188d990c615ba097c0c1016623a446c812f11ba256c0f983e90e7e017402d8f951e262684468863b28b2516a4adc8d911ba1ce439f805b00b2256c18b833e92b7030409780b303e6236446e873f00b601644b6895b1dfe39d41918f1091bb23744984f358026001490748dd818204bc05988dd03e623a402e805907f60fa4760814f1e59268e33c86731345237646c88e911ba1c1c4b8924309d523563918742825f04bc46a4ead8cee16fa74cc03f00de0eb44098780932716142d3497587e63aca4b8c679134123fe02e83e907e6392a097c8d911fe1cfc474812f12620fa41f9805d00b23a9c800814d093a38f2097c4eb11b104b6097812d229925761f483f32001241e962808a92071c9c1a2874291ff23a449888ff07d2017402c83fb00d63fb476048ff91d21d0c4ae83e928e1236602c898711b2240c88a88ff0e8223744ad895d12e204cc76548ff920e240c88a88d9130e23a402d805911ba256c4ba88ff1e7e3a624bac9071206261c02d8017004a51cc119897513263d041be82651f1925d612e825f1d5a0df47a8490791b2241a481c903130e0d1c79a490391b2261c39389070e82237406080b303e6030c00b80251326097412f8ead046618ec4b6830d1e1d23664c388e920be25743a08975222a017402d805907d23af47d788d9206601ac191890292eb0304059805d00b6005c01281f307d2518c7d788d11342097431d8974a8cf017402d83e928c63ebc46cc9a121f2236282fc05d07d2417aa31c05d00b20fa475e814f1e512686471845b11d925d61198f6e92cf1b6c3a748ff8c6e18ec47f897508b6259c11e89a09cff12b473f52b387124aca763c05d00b6260679e82651f1125ce4b984bd09a225c24b9c973097e260247fc63728c523a646a80c111d202cc0f988ff130e3cbc02c814f1d893ab602c8e8b029e3be2705c25f02ae386a4c9c05b00b23a640a78f0491d323fc02d88e9130e3eca474c8e9130f261c4c9898109be25c24c9c4c9099a25ca4c3c8e311ba1314470497592c208f44c9495d818a03044ba48e992ba23a447f80591d8a0d1406280c1002e00942af94670e46097c12e87411fd63dd41be82331e5e18dc0a788d891d323fc8348059130e3b1a46cc8d111d223624c3c98702a6238c26288dc930f2384484806b12e1257647f8e0b00b2017402d9023202a3ab47ce84ad0e8a1c94393898712ba08f44844e0b818a03047055473818a030402c8f3502a6382c7564f35818a03048118e0b8e8a25d6391855e91ff23fc79a89749bf3382c0a781551bf1382e705814d1ce91ec612487b102794d6e011801702493cd606280c10abd3a6e0a68ea892eb235406080b300b2407c39f873d1d3607cc1a28ec712ea519a74dc8d5203e1cfc74d4f0789361d3a74dc05b00b23c1c9ad8e9a9e0f01740a78f071e6a3cac1f68906a6b7017402c8ecf1d7e0fb4131890690b74d6c42d547180ba4052a35c017004a19f43408234a8ab5154872496d92e623740e8896c9fef053c0aa8dfc9f17017402d86a30c0523fe7fb873f00ba016447f83451f16241ca338ebb07da3b22a2fd45f07793fb61a294669f173fdc39f88ff068a3fb403589309e7f04cc4b84975802e009479f823328be) (ReplayFast.packedGroup 6 0x38b605980170546026a715c07b03fa1da2710c0d30115387e29181ec9bfb011ca1d4ddf8a4649f24cec5bf132b1bfc252447189561314265812f13290f0e36d90a484034e5436641ff8a56129207bc20103fe0fcc1e180f708e2017472989211339226e191889a9acf053c92e806c933b008c00b8f070249080610081ff07e603dc4ce420183fe0fdc1f983c300ba416c1008470854b0a5c04641ff878603dc23881ff00ba01648008e4b1ace3acc0d8903901ba10f41fd903f0e7e37f470f8f1f0af21d3c152805d00b63e9407c8fdd04be0af46ef86791fda090a152c05d00b63e9401281fd03f23f2c7b382a51115377e02e805b1f4a0af43ea913d103a4ef403b8fcb1bbe0a9c8994e1f80ba400481f873f1c9614b40e184ef093615fa6fec05d20720fec81f873f09e137ee2c985be921322b439b43c3878601ac1f483e303fe03dc02c8eb5096224224cec05d28e90f0e0ff80f707c60fa41e188ff896223821e1c0591d6903de2388023002e44bc4ce8dfb28f611c447f873f03fe26746fd8e1f1bfa12c40d88523088e1b5425d805b0b9e0f0c6ce84211c5a38dc72d807d071a03da1e1c6d5088e148c6fe81b10e7e173c1e18e369bfb01646fe4e1f9bf607fc4ce844711fe1b54238805907da39846fe81b11c3e367411fc42724a103de15e825f01b60fb4a44881d00c645c407b83cf001e08fc8c04e1f8daa1cfc1e18e3701f21d3c24c90b68787034401c805b1c5a005c012825f057a0f0c3d78e21051216ec1184dfb87d226723b8c77108c5267647f86d5074611c425d81ff00ba395c72983fb1cb21cfc6fd856308b642dc24c899c9bf701741fd8e591e521cfc02c8dfb036210f406e805b1c56394440e87a10faa20d470f84630d86191a70fc5bb1c3e09740fc82410646391a962c1f904813ca602d805d1c560b247234e5180ba01dc03e8d990842394272bd47d08e125f634485d492e71a241b293ac91ff11c402e88ff093a245671e83e91c7d23fea3c847100ba126447f935b1c7923fe00b8471093214ac01183e9024e38fa466c3eb07ea4002465c7130e6911c623881ff00ba009496288cb119a23fc72485ab122a415c79483f30ad2395c81d491580ba01644b983f507f240e475d849f095625f247fc3eb08e6016c02c802507c60fa48228fb31d8a4b1c2588f7504ba2422466c0c1016606440f648cb8046005c2928521024111c60ff8471258a017402c88cb1c9223341fc8ebb1fc612aca4048cd80ba16ac724852d00b2009482b8fe51d7a0fcc21e825f057a40ec96388ff0af651447948569119a4552465c52d00b60164012847307c60fac1f490451f663b147f592c711963dd42bd89149197111c0d884b11196522606d825f057a21948af877f000601b2a40c25f1211519e36a874e88e311c4962c05d258a39541fc8e52a58b0fac1f48e5c88e311c482ac05d206f40dc1f583e9203940de80983f9202111c623881fe8c07180c81d83fd207d180e1fa83f720c111c630184709e5f0f8c1f683eb209d24866b783f31acd11c6296874f08e215f449089878cf21b42239c3eb08e52486490844700b601641f483eb1e5e3ecc762903701b2053c25888cb2589248602e85ab01f244544c3946720ad11ce1f483ed20d511c606080b306fa15ec0f9430b8d020c2a0ffc0c308e607fc82a83e907c60faca38852308e240742c1927d214911c682a847103fe2482a38c6d51ad524861f583ed07c60fa402d8059004a41ac7d98d77208a3b147f5874f258e036c12f8f75007a1a042148de9052e24841e1505588e211cc0ff805d00b200942d58e4920aa0fd41fc90391d764b1c0a994711ed94156724805d0b56030c02c802520263af482b8d7107e6037481d8523258e160c7b7803d0e9e19e48528fe527561a0421482bd20aa379421c9480a2d70b0c8b5529584ba4a5279ed48701b6017402d8f3d1b9600f414b888f235601b2a43c2db04be3b1aa42c1af23f5520614b87af1243234c0988920a8cb22e48ca53c38cf61d3a1e1c2bd03f20a5c3d7808d07861e3c3ea8242a0971c8c3a049a78d561d7a36ac027002e1c2c38483bc8da3030c059830c8c07008c00b870b0249080639f867d040112be0b4944a840319e432341ff88e6017402c81ff07e60f8c82c8ebb0aee519479341ff88e201740ff947d12ba40120ffc47108e6180ca408577290a15cc4d384bb26b61c2c273849d11c21d3c4798713118a036402e805b00b24f0c81c8eb51f4e0fb41e283c1095e412439888ad114a1ddc0ff820105960af482586d10daa23b29e1c71307d20fec39888a7114a21a442093c30b4e19f4473548580ba51f4a41cf1f07d23c82a40d48107d251f4823548180ba40f4a3ec49d26b551e6013801726020ef24d3c023002e44bc02e805928f20fa481e8eb30aee269aa3cd0471d6a15dc0a78f20a8a30304059805d03da07cc0b9818f06e647246f2537d864640c272bd2c728a223fa724c05d00b63ebc706c3f91f5923fe7b783f91ed916ae2d583f907f641822d5d05707fa416a238c47108e7180ca3e44719c92017472983fb07f20fcc06e88ff00ba01646fd8e571caa15dc706814f1cb238f439f805b1c5623cc27788c5076a238447387130e62229c452886910824f0c25a85ab08e211cc01e81f926fa474a724c3e907da39843018e4907c6)))) (q (q (ReplayFast.packedGroup 6 0xf0c25884b320d21cc42ac88af265a218c82f8f7504ba15b448543c381ee0534470422387861d3a08bc0f7022e071402c83e91d35045e08b806911a1045e0e283ed07d2017402d811728ea3e6481091d31da63d6208bc1c507da0fa48108223022e1b5420f841d0e9d045e07b81c507d2016475480ef00b63e6482a878122821dfc01d901b00fa0e349db8e2b1eb23f1c82f84850932045c0b98e2d28d610c229bc1b1096204e2111c1c507d247d20edc95d202107160ed80f700b20174753814d01de0714111901101ba14dc2bb87a28a6f076c07b805900ba3a9c0a680ef2022037429b87a3a02a06c421e805900ba3a9c02d8f9506723fd416483231192456a29bc1db00ba0164753901100b63e5429689710a6e0c8c19c89608a6f01747fa422380ba40dc0edc1c500ba076c11185371fca0fe47f14537844614dc36a80f7047e01742d587a3029a036c01d805d1c9245f43bf87810f561e3476987cd1bc60fe46f247cd854a234a3d1c05d00b23af41fc8eba844714dc36a80f7038a076c02e80590f461cfc7698e51118a05340338ebb1d3e3a1c75882231b5a238c46f818901e239ba111c05900ba016c0a68e95007602cc03b8297119e05cc91782231d7e1f3421e93b0919f07e415e90dd119e0dcc3c787d524a6090246fc05900ba016c74a82bd0daa3aec471818911be39bc3de8079035602bc21c84211d71238e06080b303da15e492848df80b201740b9818924f639ba467c2970111231607b81c503b6017429b87a31da6394401d8059119e0374036877f0f562314a308e9f01de4aa47ec48c580ba1e8c76981db0076016c7c4805900ba016c74a80dd118a3944036877f1f460afc0d7886508723cf42108faa91b70d7c17848d380ba01647438f5f01de4aa2467c1c500ba076c02d8fad28c23f8a3d1c1db0f4605343d1805d00b6233c7d8905b1fd240d415e80dd04be5212467c05d00b60feca3b8fad1fc640c415e80db29091e8e02e80591d760fec760453780ba11c402e83950e7e13c402e81c5072a24842bc874f00ba03dc0e283950af21cfc087853703ce13bc0608023094a1c0c23c879382e20d5a29bc1c500ba03dc1ca85790e7e14dc0a688f301de12ec303803b021e030405981eb02e6236c39b88a50f26210446f8117094a1e8c23388e10f561c4c25a81b1026e0c848ce47938e6e229c434879306be234a3c9c67f0cea239ca0c88ea8a6f017402c89751d75076e02e853703b61b54490453786fa261a238c47107e60fdc82d4471a0720fec81f430b8cf20c2a1cac39507f20fd481c4395a0760fcc82b41db86fa1d3c06080b30a560e520e2c0f700ba07142388f0d0a6e076c156805d1a3e1d3c213879283b7017468f80c30166005c04d852b03b63cb43e5c74f0db60c223c9cf1f07e63c9a29bc05d1b7e034402c8e7701de016c780810f1346030c0598f1b035e0b2419192a923f61ecc12e88051dee0da41b9830505120a74785805b00ba3c040fe82c301a209c43f38793111d11c607b805d00b2071473b80ef00b63c0408789a322fa1dfc3d592a91e35076e1fd8f26838b03dc01d805d00b6016406c8155038a233c23880a90156068c0d28ea71d2a3aec74f83f307f20fec68d917d04be3acc75e8ec10efe1e043c287890e7e45448a087cb0f8e20d40ed8537090a045c00780f304820ca4479453780b2017402d8e95004e005c82f83bd1d0e16940fc846305ce0892238c0f702aa036401d805d00b601644718fad1d763f8c077917d04be0af43bf8d670f56158c44f847120ae231c29b48e381ee055406c803b00ba016c02c83f307f6346c0ea87c50f061e9c0368e511a2645f474a8fa511c63ec2689c05d00b23f747f48e9f11c7417c0778485022d233e07b805d021e233c6da8d131ab2238c4ae852524a24ad268dc5631c6d344e07b81c51b6a0fcc1fd88cf1a7e0fe468980ef1b960dcc68d4d3f80ba016c7248d3f1bae3ec2689c05d00b2344c75e8ec11baf1cfc29585ce9b97055406c803b00ba068c8d081d323620c8c3e2825d205a40d43d38f5f022e121482f4db5919e071407b805d00b601647d68ebb01de346c1b9937d2341346e08780c301664d8c18248cf838a03dc0aa88ce8a6f068c077815501b200ec3bf87810f0a1eac43291410f8e227c08b81d5090a158c29b8f8a838b03dc0aa80d90166017402d8059002e05cc0bf81c51f5a3aec6f181a301360a2468d9177053e3db47e691d303f20b0c8f94d1b80b2017475d805b1f5a3f8c6da825f23f640c20e2c0f702fe05cc0aa80d900ba02cc02d8059002e0fcc1fc83fb1a36344c7538e951b5a3acc75e8ec10136109c39f84210512173c75c8e9f1b6a01f421c917d04be1dfc3c388650fea07141774d1b804605cc06080f707e6346c0b8817f00ba016c6eb8dcb1f4a10a402e805b0a3a34fc3a74dd7834603dc060817300460fcc1fd8d1b02e20fe40bf815501b2017472d8dd71bce33d46f2873f0a3a173c6e88db504be47ec6ee4ec78a3a10c272dce5b0166005c04d86810182008c0b8851d00ba1084490874e9cb702cc00b809b0d02030401181710a3a519c2154db580ba0af41648fd89a3705d402e8d1b1b6a08fc77248e381ee055402e90111c6e238a72bd1ab22f93946a43805d1d8e392e12e8f4e9c8f005c9234e378ad225c2710c17f1c41) (q (ReplayFast.packedGroup 6 0x4aba7c4c2c923513cbe22a92a49bbb10fc8b4477581ba1dd21f7c0e91bb90a9633a83ee8087010c15246039e5e180a7afc68726d1006629180189e7f06b4a194f3d8a3a502a794c0d701153c7e23490f09e3706e49dc4f0d88de4ca2785c0d725193c1e16282709177038445d48b781be22da204c44108113c0616391848f4b05543d248ab807222aa6f1c20f1bc525d602a897491eb10e447a4ef7837a2342111c0e7044538860208e209dcb14ac8194ed585a646fa769c1b702853b0e08194489d7f18249ac4ebb86ca442a447c0d1111d3ae6338931687bf177c1ef4eb3837a4aaa32fc65f21cd3ac62c686569d4317446b44e9b82d21444381835a9d2b115c16b80cc9d131bf41aa4e8785b60e1273bce77124a19c44934e778cfe19d44cd4e5b91521cca725c1e7282939261028250910b0c5c19d47ed8cf225443f6868112360b9448047ed80ee01ec72489510cf619bc33b891b129a251c97088850fda0a6c10f89009c933a2473b88850fda39dc43e88931cb625544808e9512921c9474389590d0e3924367891b0c0e392c3a14e959cee21f444989010d0a4d7a743ce870d02246a743ce5b12aa240403b807b1c960a6c46a821f0c6e251a73bce5b12aa01f403d940726324b844a48959128e18dc33f88d51c96246a72dc9010c56396c73b86831d2a24a438a93db114e1fac743894d0d0e1a144ac89491d2f1ca43af4e8780ee01ec7434e7780fa01dc03d8e490d9e195448d8893129a1fac3388e769d2b396c03e807b2872256498c8e898ce62532743c6750ce2246c73bc947043e0a6a72dc87f115218ac72d8e71a7b61c544944e6f86be246a725ce4b12022554315807d00f60d3472d86552632395a72dc87f10fa22a444991950d9e395e4ac8e518d0650e2725c90100ee01ec72588850fda0a6c10f867d128d392e03e807b0caa501c98c868312922564392875e9c9319fc33d8675128e25444a692e10c4221f444986ce9c6f183c10f93589c5b0b4412b4de7805e006c1194de3865a09526eec37d03e1375e10282549b974b7439a4dc18b2a19c42e04dbf8da64e5439b4db981b635a26dad14500dd36be1be86b88fe30a2c3f84dad88a20b5c33086ba9ad33cd4a2747e983fa1fa26b3c051024d34fe1b18b0e8f471e8c6e08ed49a3f148425149a38c3e268a68dc3e908e1344e6418c890d0a323a641c6890d0e320a688c72d0b2617ea2d5c5ab0c2218ac56145ab958e1854643447388e616aa4d1c62d0c522ba24d0d3ff0d9d261e1fc856b08c926060fc82c9048125d614e85bb12e3081c11849618a3211e4288492181ae10fc3d7490b8e0a0e4c2cf803491ff1c3c895875491eb0e2c20148f38bc6510a476c20d21c1234e4c0825f1c951f6633985a1082619923e6ca2d147a087c52646b981d207ac0f98305061a1ade29293c28b9f1adc06586b887df09fc15843df8df21bcc37f912307870b441294223853e0716027809a82330fbc02280d708760e2408c83df103645c440988310756135422f411987de011406b84c309920eac983845e808f011c08c412f898613242678ca2822f0e2421d804524c61ebc3c7813122e20f2207cc7110b0a508439940f78ba2511a00bc059038a005c07b83eb07d23b1207bc017022e071409780f707c60fa411183c301f1088e06080b300b214ac0f68e7881f30f8c11183ed07d2016406080b300b603e474b8e791d9236bc769947f03da1cfc2e78e8906e605cc8e48ea081ef016400b8117038a03dc02d803b07c60fa41f6815504461f343ec8e971d9236bc39f85cf1c42395c75047d984461d3428e89a10a4e016c02c80f91d2e3b246d78e71083a417c03b8e2101e23b0c4698e888f9b1f3421380f88f9b0f8c1e1c22324a203e21e0c52b0339088e02c86d51a2104be0e2801701f2148c02c811701ee043c01d83e907da3b2439f812f1cf23fdc00b81c507da01641f48ec901f21b5411185cf1d41088e00b8059038a0fa402d94611d2d04be39f805900b63a5c29186d51da63a2412e81f904463a8406d82bd0e9e19e42db863d0852171c6d782430fb20a9207cc05907c60fa475a4017838a01741e1801707c60fa409780f9290615dc476904681f304bc1e18117038a0f8c1f483ed002e412439f87cd00b63e9c07b814d078223b47ef904701f215cc3a7412f8786071407b814d025d23b607b814d11fe0712473c527094904be09784f091c719f4470c7092119005e1e18117002e1cfc27883c3022e005c47085230e7e1b541da927d0c8d23861e18117002e12ce39f84ee802f03dc0a683c3038a12cc00b84e7025d005e08b83c309661cf40e28027002e2382097c8ff025d2386a2f946889670f0c47984ef11c60f0c25d81c500ba016c47083b528d212c425988e70bfe188c3418731115a22943bb90850eaa23d479f86cd11d923ae3be875491c70fa40e248df8e7e191a469c78b071a4eda468c50d02e1233e38584e8919308b42e148c584e21f9c9de43c183460364077917d04be0af43bf87830f56454444f83c507824b4a3e6c6d51ad1088e061822287870f0c0e283e907d60f8c291847328e203dc08b80c30b061f341118fea8f9b016c7d9814d28c11e8e0bf81751b710f0e07b814d038a23fc1e180f7029a04bc47943c3838a0fa41f583e3208a016c7d9847307da03dc08780c50182) (ReplayFast.packedGroup 6 0x1c3c96e4f2b84de4a5ca0f86f90e564f2c2e1834926be41544a08f2b06c229245168a47149e28fc297823d1f393cae520817925a53c8e30380c9017207c422890cb04de0ffc31c863b26ba3c8a792c489096a0f742b64f23a0d24e5479290e724a62eb45e68a4d17722e7c5e28533039e0f147954de1a05e41347d48de11e4641140d982c901a615a43b8539596ca2db45b48b6716be2dcc5b58533074e1a34829535d8e464a5a952c4510816032495252538b0e494ca0c52a58dc24d74952537da10a462a9aec29f086a4c9400d83bca1fb43f424452a582e24a32896cfdd22fa44b45c28ba71cbe2f4a896c70f0e6244b4453868d109e2e8483d8baea2fb2edc52b8ba922fa2f82906c68d11fd3c965d88a51177a2f1c5ed8b810a66073c1d38f24a2d30e9c800d32b114d3f7e29994648653322c95580850836009c1cf839122d2400414f829d240e4b242e1920d083600c400f8127072209bc1ff835728960c4437e87610652070c7ef4329838204ac194520d88360e7c8188391053a170c86583ff20d2415413d827904de0d5ca2583110dfa094490686dd0c024772906c6070c724d7454e8bad179a2f145a9846b0b1a1c5c346920ca00345a4952900126e71d849b8c6fd06ad4a9613d8c8b0836007c11992a4a6bf25049af8b6516e24efc5b152a5a2d24a9415b5369890e11ac61c90fba1f6502278ecbb114a22db45de8b571e3a2f6a7efc94120d23f747ef935f86c2292452a93bf148d4c7e5d88bbd17b24efc5d14fe981c647b2194d0691fd20ca4243931786c2292a194d14f06c229541948a3e9fd32da45b384871fd10ca61b28328a2d3322c20d803107220e7c955826f02b60d4c0b881bb036a4c5c14f829d2592170c8b48031003e049c1c8839f073a0ffc21a874b0e0a1c349af92d306c229245228a4b14aa293498f8a2ca6bf2e4c5d88bbd15422f1c5ec931fa5aa121c87d934ea2d3106c018801f024e0e7c1ce826f07fe1c1c81887050e4a477436e86070e7641a48b4931f26bb161c32b90e710fe21aca0c531799164c5c2f05121890e34822f0d2c908360e441cf839d25560ffc2f04f1d8a66073c1b28f1c8bc30adc0188171036a06ec1a9801f024e09e421a874b0dc21b9438285e10e1a47749dd90310e560d24274933722422e2c9adca45171a2e5c5c4917d839e4efa890d17d224237e44d651219e0a2eac4ec8f0f82264482782c1cf090e37e47828f0f04be26da99bcdf9139d4ca600f8232a63f37e44ed52d3a5a62d8298bcc8b0836056c1c8839f25560ffc1519373258d4c1e96a92dda1f61cca963c26f20aa41a4969836114924b1c52652d396ca2da4963d2d5255f161c98f8852a5570bfc84d841b0062007c92e92a5056e0bfc13d83570dfa1d848008232a54b108c946c74f24fb1bdc1ab525d82e249560da8384a13711443704c8ba136322a869d0d30e6d494e99b8656a13714740b4909b0a2132b63428cac917322e439a52518b1a1a3432c52478d0e187447f5203840e170a8e4d4110e6246fe3898ba89b970e9c8684c8b9b9646c2641cc83191546c628e91a98a22468637a874ea33b1a1c896518794a60d845b751859bf227928becdf913c545a66fc89dea29f295c1b08b72a25f0ee472ec22b0b85372e49a86d49a1322a48ca4d039a12340c3a98d0c92af221c43f49538d124eb24a2c1b503d524ee0da80cc926b1474206841104de02141ff816f04f61d3c3788761126a397401a80930afe10d4074912e926b1c2438389451296254c49a89570b0e1c3c49d86570982372a8a0c2db056d44be02a82b69283292c1b08b66919f4bcc3b046d58a3a1d3c37887610e121c1c13d816f0daa233c28e840d082202141ff84350746250472e803500aa0adc1808bb9177a2f0c5df9361267144ae2e688fea203229ca084931802e24c2878d3370b51439e521836116bd1bb641c887d09121bb432b50e1a5ba4c6282bd05720aa161c86ecb6906c2293285bc233056d41a6522836116c1415e82a865710fe21f4435889320ae0d845268a4314a6417e30f9418a0af2d7c5b78b690c3e116c369505594a20d845b64f37972a2e645228b9316c22e243438539039e3cda81dc4d1097a2dda81cc1d113593f7e5af8b6916e2188c7ef503585ae1b7a6d6c7630ec21ca46d65033869a0e0a818c7230ec140b607e8126a0031b8437282d70c6a1b027fac1b503e13f6610382328dab233c28e840d082202140b7827b0e9e1b5472e80350e121c1c21a8055056e03a4180864726c2348c6c085691af11b5636a8434919f14742068411010a108404b8093119e250472ec27902da0332467c8cf1cb9397e34691009cbb02140b7827b126a00d2690ce111cba15a473248cf853e05bc093874f1a42233a709c2d70d7934867ec8384919f1c1c0b681f1119e121c6908d768acf294c98c8a56890f12ec2b385650ad64ebc2438e128acf397c82385671e413fb6387871516b935f6a088c3916b9348669085691af93fa65b88fdf0c4a2a427f1c3491ab93f7e5b88b6d16d22dcca08858725ba195a72fc4871cbe159c7074fdd89a613544f14fd9836a07b27e6c8f706c224aa7e5c1ab229d3f1e0d59186930f03744c340f98c1603e24bec71712f93ec606e92029f57186492a4fa781c64dc27d2c71926b922ce0d888b29f470b141b84f8b837a))) (q (ReplayFast.packedGroup 6 0x5c2806c36516ad3ffe5ed870f17622f5c5de85330ffa2e0279bc46b10fe220c41d88551e6d159e08c832919160ffc6d685669feb18743674f2b94aa0d845b8456784de397c291874f0dee159a78cc15b2895396e22886bc8acf3c642b38b99172a2e5c7958b8e8acf3fd47ff8a55149a295c72d85669fff3ffc806902f2632220c42a90539be24b52817cbcd0c3a385a806cbad1f7a13045cd4fff976a2f8423593191106215427d853f174d3fd65d98bdf179211ac2c386571106215427d853f17493c665ed8bd9178e2f5c5d88a5117261c3c30e846b1e323f6e39888a71072213c79b4f1989822e8a72dc70f0c3a396a72fce5f1e322e2c771cee317313c6678c8bb917862f045df8f2b8c3a4c643878e5b9cb621fa78ccf191e46134c7ed8fbd1e56295a7edcbad1ebe2f327dec5870c3a195c43f8883115220ec42a94110e622edc3748f37a5aa05f42454f23976a3d7c5f04f1997662f7c5e48f05a55e4b4a72fcbdb17b22f1c5eb8bb1177a2e4c38784d30c3a397a71dc4d3187137ee3a584349be3056c1ab448d8c6e164c6544119991640c4383832907fe1d3c2918119091937ae31b8dfa891b37ac82a41198e0e1d3c20e85230232114406480b9191640c4194827b04f2432c1ff8caf1be2123471d4ef1a8564b4a722c87d17a3224c366448d84de39145e88607091a3bc25e8c5c5053a07b41c2448d9fe22f445bd8bbb177e292c5d5858d24a211ac43f888310fa20ec43a8855112625f428086cd07ca05f41ee848c97a33fc45e893191ebe21f45bc88931d9b116c3664bd197663b345e84e4597be2edc52b8bc317322f54553846b0d0a501c30a887f110621f441d88551126140427d86cd02fa15942454e3b977a2f5c5ed8b9317622f3c29992d3232637ba6f8c6371be137be38b86890ea932be383874f0846148c818827b04f2432c13783ff195e39146f78df1920637c26f7cdef1fe2195444188551c763bc65c58ee3972a3d7c5c64e3b9c762dec5dd8bb90c1a494a71dce3b25a62eb45d78609176537be5ef8bcd17aa18246f74ecda5a650ac9284e458c0e385c7228b7b1772494c5c64e459d9a38ee71d8f5f175a494c5bc4e3b9706494c5e44e17979a2e649298b8684b73afc367825b0bad37be5ef8bcd17aa1a14a03887f10fa21ac4498ebf0d9e08648a04caf87fe432c13c827b20621c1c3a78523084637ba243c487195d37be5e38bbd17ae2f6c5c98bb108d614cca04885110a621544358777118637bc4818b570e361d543448bcf1be309442ff4def8c0e37bc16d82b7043216bc1d38b809bdf181c369845b170137ae4a0914f230e3cac7af8de186c22d9208ccc8b06521c1c3a78523084604626eac45b1cc132a639285fa823338ec20d801f07220e7c13d826f07fe04642df8233056e0b6c4a0905720d1046620d839f073a007c8188e1304f6432c08c86371de242da08cce3b083600c400f812707220e7c8188e1321960ffc32085c3053a046405a81711bc225046f58ff11dc637546548f5f05d62d92654cbb317062f445d28533078a419239dce450d9238fa243c6891951046679189410836007c0428279004e03349e58031024e0e441cf839d2062384c86583ff051237ac7f88f2b090e3fd40db944b023237bc39f900d1ffe2d7c1b28b48823340ec6f88118890f1c1c2438e170e760d4c0dd87050e723cdc78293369dc72a8c7af8a988e773c640ba8ee2890f1c1c39d873f0e0a0d4c79b84870f46448271dc41b0062007c0938391073e0e748188e1304f6432c13783ff1c760a742e18ef10c823ef2731c4eb0e8d385e7318e169cd71a1c3468c8488e30fb42384e639cd615a47314fbd9bc23ef45bd8bbb17722efc5c6861324a53ef66f584eb08e62de47af8b829e5729247af8a529de31c1c39286050e0a0c5c8cc4eef96a227645ce8a4b171a2eac5e1853f1e3d38ee20d8391073e007c13d82b71c7616fc1194e3b8836007c13d82331c763caa76cc6870d1a335a655c6870d1a32aa6f8c5330a72325208cce6b1de2414c832906f1be205ec1ee8119115538ee20d801f04f608cc31b803124ba40c413783ff1c762efc5c68bab17862eec98c846b0b1a1c5c43f888706220d5a71dc41b003e09ec11986370062497409390311c26432c1ff8deb1fe238ec766cb8b1ebe2e5271dc279003e09ec1198637277600c401380851f7a02d481d84eb028637be6f78e691d9a418c7779075096247126eacff31db2375471d853302f629227dec279019a067ca258381070a050439f903b1fb6418c83a84471f793fc6343868d17a13ef683a8fbd1cd23b340a6853929113f6e7f78ff10ea63f6a6f5cbdf14ae2f545c3868508b637ac0c28e629e5718dc791d0311c2637865eb8bdb179e2ec45de8b810d1214cc22d906e8653322c865826f07fe4aac19480b9019210dc22892a50a46108c20e86e10dba0a747918f2b1bc1397e398846b21f5378630381f10d8640bc82692dd0b8618d438086f907be13a46f08b99171a2e445ba8e5f171137866f08bab17862e745e08b7b177612fc29f920c9bc345f47ee912d06ca37841ab817102060d0c5a483e307294b768269069262e4b745d68bcd1f522f2a96ec5870cae453c1b0888314922154969c46b281141365b28b6116ce2dc47d48b72a05f2e4c5d88bbd17b22f6c7d4c46b2812) (q (ReplayFast.packedGroup 6 0x43aa983c51d1282415c28e840d010a0ffc47b8a4114961d3c26986f50a2205b48758e9b8b0e3a6c37286070f9a16a282bccb7149938ee816851d126a0ffc82b92dd1c7615ec25d8e9b254a4be61af8afc9c770d7c5888af91c762c141b288a526fa2c0296ec35f160d415e1af92dc9d37161c433886d10f622b496b865104de1a0c74d86dd20ae295a96ec317147a4b1e0b48356a05b24d48168fbc9b6336c45b6502da05a147482685870a3a10341ff836311921d3c37a851102da4b1c328887f10d64a9457e52c7810a24648759184a5572f843468bd29c772be471d8b04a54b188ca0c5157a2ae2c428d8c7230eb946a651e835f148136ee3888dbaa30b1a0c370512d8d0645f274dc51f1d3522361ce888ca20318ec36e50fb8c6a396c2ff86e31a2244c21cfc033003e0e7a78ec0cb01723c7287ac58d0d1a1942826d24f1a7d40b61b18b0691930d84464500d86c62bfa7dec36316153d7e1af8b0a9e3b0c1484d48c986c62bea1cfc39f07222322777c83f0921397e99591009cb7164c31a85c09bc3233c3b0850726e136ee30587329b6f0c5c2ce4db1a01a2f6a550cbc70c4a2a8265bc51f128305a48d449358a3a046474d848e8dab1144360448f8232123c36a8941196e148c211841d05660ad411590cb07fe0d541ac8caf0e020c5c18f930d205a16fc0b886070c6a18ec36c81bb069213a449a92f9209a4614777912d1bf20d944e64cb7a64a250608c848f1282108c15a835506b20c7496e8232995f3a243b049418232123c36a89410afe1d3c65786f706b6396c0f5494182321b544a09068995f06d41ac4c8b88d611a465b4941891e322c064841b0062007c0938119119e032420d8391249e1b541ff835506b20c4418b930d1e3a250465785871e5637848a7870f08d643d49694caf975a2f2c5e6936916a5322e08c8c8b262a0d6a645c119091e05c418f8354926b2e2c9ad8b608dab0bfc15882b308460fc4157448f8232123a2f0c0970565123e28e874f07e31bdc1aa41199916123c08c88e107e1046608c83f10a464a3208cc3f10bc204641ff86d51b5a148c927826f0af612ec4a68955126e23e44a88fbd128d1b561f885e121f6148c13c857f254a06d4a1645e1926a46c21f8c6d502320ffc1f885e09287108c3a743f192860fc408c8db11b6d250e1ff81190daa4aac2f043f18daa04641ff83f10bc336b449f894d128625447af895887e31b54657811904de0ffc95585e108a21d8c36e86350c76252449f92f9126e0fc44ac45e19b6e107421186d5195e106c1cf85c3053a17826dbccaf0daa4a9420d839f07224c5a6d8c07900ee108c6db8dbb03de36c42b48942995f1b54657811900f20ffc9634e5b816a4c1a657c6d507fe09bc9558dad1cbe09e472d8cae8dab1b548d8535d8e4a18129a7c62f0c2e2b9297cd2f916d94d2e30e862317054cde4f2909d16b9286e98f8c7709c6286a98fc4dd09c227d24d9c1cf13654c5e2e182a308694c360da81f1260f05c405c803108354bf629c8cb6a5f32ef452881cf263d4b7600d801f02e2032420d52af8a4e0edc97e525d90fe21aca0b525181fa047a4bbc45b0ae1005e00b8976825b04b42e2520d909e4c32890c4d3216e1cda08cc1191916123a87dc02721f53ffe23591209c2f15bc24581c3021e4d8a376c3511a51123e83a826f07fe1bb470b8fff24a24974957848f171e2e545cc920d172d4abe32b8587179a4c645e4525d975a2ed45d98bb7241b1874906525390f62242928c52b249d123e23580990a560ffc43f88831076215496a815b0336043c8e2848ea41b4ce48e2c3a31dc945f638d83650ead3ffe04c852b07fe2f1c5d88b9317ae2f6c9278bd90e1e18747ff815b260d3ffe0cd810f2696277a70bcdad0ddb14ac13783ff119e159c8be86ed171e161c32b887f10d63b9436e83a30c0e505a376c52b249e0ffc7ff8ee50dba15ec1d1860709761bb470b88a728222f2c9298b849fff14ac927809907fe47142358f051ffe41945dc85870cae220c42a92d502b6066c087934b13b13ffe2958bcd1786161c32b8fff10fd3c165e58be11e0a2f028e2c52b249e0ffc5d68bb517562edc2c384d30e1e195c43f919391524d3c54c517d88a2106c1c88ee4a28300c400f8124a2431cd44538839109e122c96a810f02b6066a87dc0c5083542de29588a710724be283ac52b26494196235852b25a621447ffc83b25f13b8e42a88c30ea9159e4ef8b8100d62a82194c523249d073641f886e838f1ca43024119991609bc1ff83290232159c3848dad038e42345c58ee31725071e0e681c69e471c3c26992d925a507363848f231ffe42340e64fdb949e0d845b54de19bc229220e6cfdb26321c3c43f88a9107641942c990751ebe11ac5bd84d7039941d65d58b7909a618a4a085065a63221fc45490651ebe0fc45dd506597562ebc26985409fb72edc52b8bc308d6134c79b86570dce2e1c3148fda9fff1c248468ffe9e472f64791908d1781071e3848bdd17ae294c84681c69a1318446f786919a1222fa2a0c61128350fc6235858d0e2e494443f8883110e21541889052839b1cc42448607074616fa0e3cbdf177e2ecc38784d30a664b4c235885110aa213c454883b11862174a08848928e615042b7856d07e21a440e381cd23d9418e45490578c0e5042817c1bb0206) (ReplayFast.packedGroup 6 0x13744fc54798cfa493a79bc6e90ca613f41378f36a8ef078c1c254758a7230faa38c677249d51ae37d84930e81509e18b9426a8d314fca395467a72e4652a30c6890c221b32a2fc6010bfa514622a83d2a89f14a4a24c6772649511e06390eea877082c116543582b61402a19c727062e50b61aa835711da058c0b29426a8571c2433e9096921700d418e890aa84314e488f541f90a22114872541b908a21426d6cdad195d3076387871518394fd633e92a0a7d30a1c9b253e38096026a9dfc6070b7d3ef633c924e94a33ef452852fd8a664bf29dcc2d10dbd4ebe87289e2a75b06341ac539ba75a2dc29cac72d261b167c38253098a7e14cc65f52e5a61a2c2293ecb1124070d8c52b51b591da0d528d4c527012a0edc21a4aaf8c462aba08cc119220319e49504cbb8a7e32ea832c70106a934fe69f8a54a01b087c5534fffa1261cc278ec6770b2618d42df4f05843e2a6a36ac51b08f2015402884a4891f21446f8930882331b5408c8b92873f19dc1cf41198cf2046438390970daa2914247900c91ef19dc88041198daa23dc1ff8fff02321c2433b874f0a463c747824f239e460a1a782cb8b17322e347828b9091070a1c1aa41198cf204647ff86d511ee0ffc5cb8b99171e41944418aff171a2dd426e86232771419633c9064a1f711bc59650f58cf64b9278ec6772196164c31a90fb0b7e11441d8841a9e0b14cc87a48cfa736505a08cc6d516c2046436a88cf2239046678286d502322e3c470c67711c1046636a8b9717321c3c47b8f050b0e19e4291857f1e3a046493e4f1d8cf21c3c06580b9213604641824f058daa2e5c47b8b8b07fe2e34782941f172246a478e8b8ea35336ec453884f20f62e22782c8f70daa2e2c5c690cb07fe2e6429991a90cee3c141cf841b08a243ec87a8b90a3531b545cc8b970e1e2d845c78587023244761af8afe82331b5433d848f0232026415a8a9504324fa287ad0f5227641d271dce3b1615418e33c83289fff23dc7ff504da09a505a829c3a7283241369fa886ea05b11a465c4f1d919e19dc78e48c9919246a236ac8f70daa3ffe4678763195e1144354906308353bc6295911c919f19e482688ce8dab19e436a4e1784a2181236ace171de21c1c36a909714a13bc636a8e171de23ffc5288b0b1c9638ea7ffc8f71c2e3bc45ed8bb117b20ffc3878523091e15ec25d80991ffd3bc670b88f71de13c8e2cc92029de30ffc5ed8bb117b23c8c5de4e179c2e1b5447b9053205a0ca4778502d873e106c22891009de31c1c84b83ff149a161c5258a5714923bc481650539c2e1c1c3a7904d8a56123a441ce4b1105385e70b88e1209a385c36a88f707fe148c2bf857b097649f406580b908a2426c8298a5503ce0c12829d1b520a64e5293ec41b2592007c072943527c649f2829c6dd0c0e5044453874f109e1bdc8295395960629240f3932386be2d928dacb1114ae079c8da4fa987223ea2826c119091e3b9404c8391056a3ea602a83bc9c2f1b5447b83ff1c2e1c24826839f083611443a786dd0a56181c52b8a4914aa3ea452552d3918641d2890d39516cd41d634687170ea9413670b8f05a0ea123a70bc8f71c2e4ebc1ff912117962ed45e08f050b0e11ac969826f10a24d945ad871b209a221a890c3ff264644849b58b05277e4ee4a05c4c117394efe3128a9aa6d711ac2c3870f25a62144429888711020c449b592d6a2432eac58184d322424ee62c39411114e21a443e85a905224b5a991c70f07fe2eb45dc92d30a663ea442a860711864c8c36e53b7843e42529d7cbcd17c22f0c9d7885110d64a945c353af976e0ffc83d8ba8a75b0d7c587539586be2c129becb6506be2c0a9b4cb11236b0d7c5b9506585fe123c08c9404a09b0c441aa4e17a09a23dc1ff848f20ca2ed45e0846b25a614cc428884f107621747ee8e16a0cb1c3c47b83ff091e046404c82b504324da48328bb9236a2a6a9b4cbad153246d62c393e8a243189454c504d8daa23dc52b8bcd176e2f845e1846b01322a9c31291208dab413436a8fbca0c700cc143504d82e6123a78ec39f1e3a106a79bc15b06b1220e042852311061d3c06580c90dee43bc1aa8171005e0a1a74dc0e50135397e08989e49107106c00f8523259250bc04d46d582e623dc1ff8e5f091e1b542c383631a7e2c4444190f50ca23a6c58446d59cbe05cc2478363209a34fc583841d0c7644046f591b50da9397e0b9848f20c60d8c5888afd074e188c26b8e5e91070d8c58188831e6e215425d936926e3148c2bd506382e623dc24783ff06c62c1c5888709073e1d3c20d852308a24da458286dd10a2134c831536996064b4c58248f78cf223da9b1caff06c629129afc26f26c93bbe777886ea6b70c5c9b28727068a23b419d53178a721d52986c363149d46261b18a4c92830f1430b84cb12821cd26f0c8711149250645688770ba923de6f088f6926b1614388918891ef24d447b851d12822912985c5c50b820ee49854935926a23dc80651b5a36a1b92792c863108e20fc38c84690a723c92983c4eb0e8123de28e932511ed415e0748305018e07aa816d0f50ca2293c74dc6830c721b7247bc8f7205a14744a0851d249e295247bd02d0a3a23dc4a08a509c770d7c5b648f7a05a147420689351c764c1c2bd857f097632dc82b808507fe23dc5208e9b03c2))))) (q (q (q (ReplayFast.packedGroup 6 0x336c66f4ff3a276556a79bc847224130ae2688c2a90bf087c8854855843e18849ee93ff0519211e42a954d2856217c5e6955725fa2eb49ad8b9f178e2d4c4ed846f21ca211c46194fb1b622f22767c703258d302e9b78145063e0d5a42fd557181655342ab88551e6e2f6c2958fbd26b63fcc2998ffb17ae2e8c5ab94c713be211c42284c90266230c42f8ecb0ada15bc3aa86c503863b3c878c73f07053cdeaab8c0b2a9a155c42a942b1e6e14ac7de935b1fe645e42958fbd21e145e68bc868723172c3410f8aa2a2f33fec2998755117a22fc43e88452ab60a445808af929aa270a878c53326b63fec1178e8d21e2442c5d28b5902662782885c6870c421d548bc93dca1e326dc5478133152d3cdeaab954d0aae2154a1594c326b63cdc7f9822f1d1a41be8068b109fe705140a3802f063e220e06388829e6f2ea45ae813313c9302eaa695571762302c6d88bb29dc738dc54c4bffa316442c5ff4db18a563ef2605cbb729821a1c60588c10eee36c45bc4c0ba9f6302a62bcbdf18ae2f6a4abc9572ab5315e5888bd50c121a1414692532ab50c3e18786528dd31ba427e4b45968a0d7c62b4ecd8a66161c3438f370ea92c5e1758b16851b161c367828d052a43c4aad4db18c3e3b3258bc6210d9d21566d8815b0a563ef4aab955d162e52e41af906f160621545804c0b981650cc5ff4c0b8e321d54343943318152c5e5b78ff316ca532c71d8719234e1a1c77148558e32469c42a88c31d761d543439433162d216e42d856ea0df14cc90f4ffb8e321c6c5a64a0b8a6614e45054ff38a6651d26d8d55d06ae529418b954d2aae155c2958fbd29863fec1ac90ef059e0b5c6d8906f06ca2be47f98b589ff75534aab8357062e3fea7f9c68705ce3fca837cb6f16be116c8374ffba986155c1a38ffaaabb55349b4555b8b0e194aaacc68517a9555e0b4954d2aab55443818356aaa71044a4b555182d24b3497f840d288e157aaa7c42503315536a4781692921515e10f89b6988b4abc1d794969857116ca2b4ab798a230ac6228ab7074e11ac313904caa97503c5e85549874e187c235904caa8f163438f86852a8b08f42eb5543a1fe115c8185541883610b2a0dd41b096d54fe2278558911b1144446841aa42b017490a553d8066120aa84d509273954ee97c8b5eaa734b745b4553789a2414a61bc72327192cc661b835f1661507e237852f283e469aa9ac39b07b507360e685aeaa67065c0cc953180960492a97c2d9286d54b62df8055045913162628c5b099227b2987d30f18ca130c4f9552b8172157aa94d0e51385549e87289ceaa4b1c4c96d552381960b5ca8d55218c560bac6df551f82c6547622b8558aa3715643b15519820e0512a2ad4550ad9545ea0d907a95630b9c1728ab0aa1b1b3ca868892aa2b0b9436755138d0e519aa88c3ff2a1f0e8c215550d90fa51f2a85c53f109a13f2987c4bf09b22832262c4c509be2802868c4d1261e4342a84c8511076468aa83c4eb20955416027819aaa0711bc29790e4aa030e8c8d154ff8d0e45f2969c85525a553f6438889099b71a1466d536d9126224443e90850eaa1b9c9b654fb8d0e1c6c3aa54f9915a21dc2eb54f786be2d1aa7ac6830eb949261899249022953ce16c8250a95f07ec3b587e304e1204610394928ecb1d9440883ac9cb719dc72d450189f652bc28054f198722d2aa77c15d0f7a1dba86ad0d50e6953b634386cca6eb1c242c99374a7a711ac9e954eb8762170aa05c4d328154e669cc8732a9d314ac33e8095077210d2a73c2e528cd539618e8354986b304c2688bf29843308461a402186ae0d64010831d1ff1538e57f94e186be2d82a5ecfdd09ba2dd2610c4dd18412fde5fb84d717d1511e05d9446a443113c2af402181020084a584ca380b623b463cd49706a9085e012821705020332097cc791fba52a4504812f193931e6651940b18f13fe6a5e94a29947325c65184cb18b924ae0408356923324641af892a997f3aac7cd8fd31c823fe41648323029a036c9104c7998f212fc65f4c198e1e1c543888c18a9bf050c19c54dd97b614cc5d854db976a131c5cd54918e461d8487f84570ab202eca4854d9889e11448d854d786be2be2a63cba313be2d5ca6394d588de4392a57c15b295d534ea5d8bc1174e13244f154d18b1a1a1432954cf8e2a1c4c5a654cd86be2d7aa65cb0129930d7c5b154c7976214bc5d154c5a98a27442648b76a98b137c26289d4a98753045db852f175141be343906f298314e42998b9aa97f2a441af8a7ca97b030c14354bba9525272a5ccb0d06be2dbaa5bc355070a52d616780e7061152cea5986290c562a4aa59caa30c5e2e0aa58c35706b2020ca4b54af8a5a4dcaa56c08101060d62a55c457215d52a627094a7898e13744f754a5816202ec0f98194a947525c01a94a182ca0d5aa4dd44b02ca526aa4ed49d293f133c2718c64a93b27cc2658a0ca937512ca4581630285526605c8558a92f0c7418f8034a53b020494e548f86b20d5c04186fd291d525606580b90611524e1678286a92306f4a23548fa1de0d64a46c2d70ebd300638987151801522e18b872b236a0d0aa44c55908ae1d7aa43c3550cbe1c12a42c4110069520e3439472a9031c2418e85990e0951fe3148736a41b14bc906907a84030804a08547d8b1a1a349b6547b89c2) (q (ReplayFast.packedGroup 6 0x88437e909302d2523a00ac2df026a00542698b92802b088418b813505be005460e8311285605cc4a68bdb17261dbc5d894dd08d62a846be88a7114a20e4427889d2656421424593d30b12162c1d4911901e206aca77476f84420b7c09a801517b61c0ca1581690a3e4bfc296831f2a66237423a46ef859a03c48dd42df84421c0c16f8ff30dfa424ca618317201a533c42394a91a290b7e3b7900d04420c5c16f8b031602131c5ff42df85be1dbc8068221062e4c8c6a18b3485bf00543b7900d0b0e088418b8311108e05cca5e94e326d20b7ca67932306be11ac5b186ef1e4a2d7a3b7c2210ede4f5c48c8ed8a13b187c5c2500d908e088418883170b0e1c0c7f9900ca127523c3b0951f0ebd40365ad8ba70e422ed4297846f113a210c9d74ff382d2523caa845ad8a521294210819a87c322f445f8869108a4f741f085ac9e0b1c3c78242218442211ca694f198e2a2032110c221177a3c641108b05173a1c4c7824f37875e129278cc22124913b368c784b6916318743489482844322c4a5482209be31a1ca78477d88d6100223acaa128211006453884f1be213f2110c8b10efa08845d187130e6a2e8c27a88a7114a213c42091a71e32531a110c2210efa22c458083678e2611d2110c3670efa22c4110870f0a66491c200910115453456771873484431df445882212896056ca4d8855175108863be88b1299e08845a684759d9a0d5a110c8b1299e0d9c3be8d1508ea440411044759752279499b846f21c90886458877d1a2a161c27a835702b6058c96d8355127a27545d29523213a18743fe8287114e242446781f71fe6088423a4d1589ea14b429794c313aa42743b18355114e1a0c429c26f10fa556a1b3c77d1162214c3878533080234541b38a8e9a2b512c68a8a948803087c98243678a66491c387880d152a24049b5840106ce1cd2406c58710190d9e45388a5115e21a4427908510c64a949e991190ade15b40d0836701c247b2771c8af10c615bc0e190329d9b056c96d4d43898e532a68ac15b25b122e638788b8992b2d844348c3da54a2d7a5ffcb0115f214bc2378c39114a2104a944b35a9ee1c2ca67835f16c614bc237927516de187439888a51082549a16fcafb05be0d9457c4909921216a23bec8b1108e1df496394db166a530c5db8bb117fe520c8808bb297ff2e6c3899193117d2cd65d88b0329360d545a7826f1872229c434887d2ab61a0c3af87291dc62eba3bec8b1002a214c9638557166a5284a618bb10efa4d94a2588ed02c6509c3968baf0d1a182c47f477d97622cd43878b4f06ae4dbc3be8bff29f62ecc1aa88ed24ea350c1918d14966b131c2698c948b3b16749ca94a2916322c442394a1166a526c9b2944b11da056c0b194270e5a2f842998bd9174e2f4c96991a6966b22c4423835702b62d6c5d3941f13c522c642384b5a58e2ed21f0c3e10969221e3958f3690ab131ca924853826a00544298bdb1622134c42a900d212521563128aa690a700545cc480d8c4a4eda3d4c3ff09f514c661e835f166904d629888471782529400a8135062e1bdc1888703108e2f844238bd916b6161c38d9551176a11ac443885110fe22fc766927517b904d6a528847002a4b1c5ec884717c252842c3813526ca23b4a25816302b64d941378bb527a6214c440865325561cb4a134135908e05cc1ab815b02691dbe00a87032aa11dae33c84348a6b1a1c42a4015a85600545dc8535002a50aca47815b02d21daca4d84d30ede3024a928c028edf1c545d692db173d1daea158015171d14d600a8531908e50ac5e54313a33e117a16fc4d316062c2c48d8afb15f211ac2c387151872229c45788b110d220e444e8863101a4a948d1848b06260c541d283a90ed61dbc41887a9022a07441bd856f0ae214d429880e308c20b7c40e54f18c3a0a32a6ac6a30db9522e426939c921321b448452d9a5b24e72a0dc28b2ab50a36146889310d221f49ee925d8522556a8bdd25d2ab5424e84987369fbb14b4a7a48c585762312600c0e30d920b048bd4015802a2e747ee949b002a49242608c01177a2c14782ca9b1e0a4c163129474a493211c5e04fdd971a0056a458fdd09a6526ca47816902b6533c00a8ba31736161c23593051fe7213c43e889d09fa0c4429683550ec603ce13786830ca5005626992db17622d3c2c3846909a624fc61c88a7107221f444e935709120c4418980f3074a0ea41aa801504de20ac3298657088a100a7eed48b2936523c0b4815b108e05cc09acba7176a25545ec8b5b1fba11a429791a70b0e1c84a0d95091fe621441d283a9026a20ec443924926ad522ea47816902b652945c58b8908de14bc38984c7234e3fcc428812b1152522ca7854a5908e2e5a8f0d1e1187152463538558a8eb1cc4849d09327b9439687288411149506e39081332835487e390921ea83714bc7f952538e4a18e43a1521f82663fca89dc6a921d63feea3b80cc9fe7506c27e4ed98a5205a423c83570a2a4abcaa94847a856211c5dc88471db22ef279bc317236a221276cced91e6e52449ad88470a563ef45e18bab160a2e745df8ffb0a7e1a1c1488ff322753fee5ce8bbf1ff614fc8858a9a8eb31c64237853f27221d6225cc3dd097147ae04a83c0a2f302148f5513b96a22f0ca7d8bbe9db305a4a47955499bf0d1c46a4cdb9db2) (ReplayFast.packedGroup 6 0x24c455fc525156f15ec2c1854f03bd0e861d0949695430e3c1eb4a07842e556c1ff826f275a10b2146d09d17b9085e2c38650826b1c0c94e81348187005401384e72735009e013872f01860a345038317042d0a36061828d140f009c06189198e5e214e2c48014851b0c5c1464217a94200549ec81e70a4a4d94a2588ed02c60e1417d8303050e08bc00e8025042a085c092819d1c96113c22b84530cf2214c215465f804a0a1a146d4a1002a079c9b28385059e0a1ca5b80c5803a049495a40c39c76031437b927529c6031418b8311004e0a34061858706be2c0c57c846b0e2a4782061c0c5004e1cbc06144b582663aaa146d4e3018a0c5c18880270e5e030c146447596de491c5b9428d96ca11ac2c38b6f168e187438a920e818b38ec14680c5004e538c23a8015258e2c0c29293690e1e1cd433c846b114e100441c852d23460464a87447586be009c14693690e1e1cd464a88a6851b03143b792c71256005448c92750cf21bc4327865e818b52e4146802708ea3d7c1af861d162246741ba80c488eb2db457d8df116e50a36a5c92c7051a447471d835f160611ac58a428d804e4b1c5b08b6d0c3a12d414686831d2e11d24fcc72d0bf925362358469187d031634393972821009e01386f724ea009c0628317062225324a7c1692a9e14524a6cb9717b22f745d38b5b0b0e11a4390877310ce417c5c240c3862e0c7c38180150a4a05cc0b492ff0a2a15340428411029243bc0619497069654cc01b80950aee376c80e8eab1dc23ca490e938690bf1bf43acc3470e85031600a8525062e0c7c3ac885f129e079c4a6816917262e8c5ed8b5713be03145d8494f8eb238ea42fc6f7002a49d418b831f063a1c0437e8e3b03ce0e0c1c2919915411d6637b801524ea149418b831f063a1c0437e831113f2079c4a6815b02d20e0c1c291991542217c55b894f08d61d645d28b59018a27824a7c46b129e281c5c3485f972a2e245a58b9915fe2e2c54a853f0e42217a550c52521fe550c16986bb0612024495a8583024a1cfc00f945e93f31bdc00a9275062e0c44a7189f9154211ac55f8b15961a253c57e4abf88d653344a794b89543161c9918b37162a2cfc5508b22956f161c5cd8bb3169e2de4550c4690e4244fc82f4a058a964bfa4fcc525249e0c5c37e870302d24bfc28a8425033215dc9c6453184de45ea25bc86917a112d658e8b1f2a922c6a062c53f096d009e013892b002a1494298939b03ce4b1c25a86790afe210c2b080c50196113c22b8453085610c4429c0150cf214940f3857f108649d437890e3012a024485a83bd0c8600cc9f48e169087058ca2344b597b2210c25a8ba70e32214c3438bdc92971c6476687549087331465a8cef08d2253c64944b788d21c84099921f096e056c421819710724fea41ec62715b10f8630f86870e3214fc237875526da22f41f086cf10fa506a29ac827105d14c600a85251f7a528429a853126b625340ad894b107a281423589f9074e122441b884d09fa14b472549f998d22fbc55b89f8940b32645fc8aa1140920f66588b4319da323c23583a70c3e122441e886d27fa2bca4a5c0150a6a14c42928fbd1295253600a81e70a4a54ca4a5c94d129611ac9ad835702b6281c55f83a7209a189c5514abf98d62fc44fd8ab78a7e487a503c46b129e1a1c46e8b7692974d6c1ab815b1296326c5fd8a07154314fc515c46f243d25365cc846b0eb2253c5c345318a6a14c4598846b06ae056c5158aa1164e253459c4aa188d62a841d3848906be20dca858c4095430d7c6144a2b98aa0d7c5a1494d8a7e0e9c87e84fc8eb332441d3904d0c4e2bda298c0150a4a3ef429a894d0a620d5c0ad8b4514562cec58f875906ca50cc58c4a2b89ea0d7c55b494d8a6211ac4a7835702b6253434388dd18460d7c590494d88d6253c595846b129a253e1d3861f209925361af8c2e8a6300542928fbd0a622cca429c53f11ba1d540ad88bd10a60d6a298c35702b614c44a5c68711ba2cb4146861f18b5237638c853f08de4e443aa4535802a14947de92c70a6a2ec2423c0b90ac114d65818bb3176e14d4343828d0c3e2afa41fd13f1d7d1dbe0b183568cbf162c2a780cd012250a2327c6a90ebd192e2a787628b5b20fc867458b8a4a4bc43ae458983ce40ca1b3c46b21f5009e9638015294224ac2c4802703ce523c3b0838502c60d543af854f11da0b3c32f82870066081c10b8483083602441b387492161162637887230e5249d45ec8b0f17a60b7c5ee4027a7364b1c00a94a112561c1c013447596da0b7c5b543a988d611bc64e402786ae009c1b3d4870ebd0b7e30486850519009e0b186fb0906009c1c9839d05be0c3ea46835485bf14942168189012250542a780cc84431c0c6224015802a0884a158bb8844350ac00a8bc728560b7c37e83110e06088400a8ff321264c7c5d68bcd173e1c3c97e873508de229c452884f10fa2274842907b0c9e192c18742dfa8564b1c1108015263e2eb41b38b9e844350ac00a8847179504d662284a4802b00545de813504420054a4e4135826a088400a8b051e0a2f0a110c8471782005642382df002a51ec51584df1919005616f8221062e211ca158bd9161604d45ed801529ba0d7c5b68ee308e9005611082df1296253c00a8529063e0c7438181690a2a16b408e9484826b))) (q (ReplayFast.packedGroup 6 0x3d8c5f48f7c983b166411485c096574c245958cc8981f2e348d18baa97ff19dc48c4bfd876611ec2524bfb8d36199a5e3c085178d2fe65fc8fc51ba60a4c7a84bf997f20a2c14b8dce97f337141478f4a97ef3dec6f682971fdd2fa63a98f7a95e342ec2ff48418c5e185c578416782ce21025edc0cb17b52f9e16782d30ccd2cd62ca85c1166a2f8602a85be97b702e41824bd7808a3ca25e8c701041254b25e7c02f259d2f1e1c8803497032e04708814f1bfd2ef634a8809100d2ec60048864974703bc09c4b9385fe0ada5c0c14d02aa39ea5b6c64d04e52d165fb84dd16890e86381870107412d8e7e9825f1f35211e05a884696af488428a4411882210aa1d4c3a9205a327a5a2cbe717d2134c5f94ad3958e2b4c2688ae296871cb418c8704967f322430c8ac8957f2afc7a68f3a9677041c3824b398a56512259ac5950cd646dc2e0431986322cd255fc265157d2cd618d803496671b043714b3185b2094a596cb2d13da138462e4b2d89b6134c4f942e385960b8a475c70f11d52cae29c8cb896533e6c12e8f5a96471c9c1a34b219faa097c7cf4b1f8c2e2a4a58ec52d0cbd2c6604c93f0962b30d45fe4b0b961630b461d84d118992c2e61084d709a6309250bc9d70a7e2752505ca0b142e14fc50644c5a076131250cca19142b14bc50a4abf9e9a3e1a509c05302492826292924e940f03fc0808704940b09ac1318f8693fb14ac9564327847a0c9a4efcc11181e185455549c7878a40524a7cae3047a336248cc70906e9210624085108d230b4c186465f8d2251ca205c70928d90dd6292874e8187005c25d80150a4a43dc06142e78d0e4362061c0170976005429280c3062e12bc17386790b06102c2bd42e79c76005c25d80c3095e197c1ba891910820b9c4a78b2885cf132c173494f96422c8c48ec53f116124664298ba509962e0a429cdf109450dd606194332735009e1ba90888043009c01084d9098631b232fc317125600549b2943905ae197a061c0170976005429280c30cf249d42c1857b0dee4b1c205c357031210c4964840b217121068928b2a89472e1c27189e48187030c10a801688eb138c5ba441f89ae138c50042e789c6271a10ac21516ee138c4ea42158996133c4e840c3a736005c25d8015042a0b9c29286fb0dfa128c061858285cf12ec9c64215842a005c1738afe842b11d400b88411c7612ec00a8525249e107c10a8703063a0c7c95784a1075e42f42bd88430ac1085625d80150a4a493c20f892b06ae058c58a82150ac2030c22b84531a3e129c37d86ff08f60e8c1db946b06aa328c303826f0c0a2c7c8bd441f802a149423c8b27083e1282420c01729c2533425f94c88b3b12fc26c89d488eb4e6c00b84bb186d0f860b1856085cf0b9c4e384bf13890b9e26c84c31641009e64e8a09099a3182010c9fd097e284a00bc0150a4a009c38580170e9e079c93a82e700424d94a25949b02c60e14167830901721584a174021802e246401042e788f2253a010c027002e1c2c00a92750442139c0108bd9161e2e9c5ee8b85062e526c9638be107c22ed2110c015026b149487b4021802a139c4294017802e0c7401380150a4a1c0c09a84a3023a08d4010872f062e0d2c2508f5b05ce24c411042e7810601fc48e8fc90526376a09ac0270e1649d42ce8027002e008400a934b062e35f44529085114e24c460583110a4a04d424e884105ce533c2c3889d08ea277c2378ba5175253fc5a649df97662edca7f8b4e90831c0c9578169163116760138017004200543818a05062e302c37e85251262533c9a581350e621d7c24e88a70d0621f450382e785ce2ec200bc0270e1649d400b8021004e210455f8e3b002a1494a5c861d2392229c4349417074616742504841802e0084397934b0696191c81244b98a7e520a00bc017004e008425c8e3b2696526c8e488a710d200542929417074612942cec6fb285911d65b2847516c614fc5b944b99c760084013801709720054292934b299e1cc44538869282e0e8c25292c70b3a2c741aa459d86ae058c23d86ff0df600549a594cf0e62229c43494170746161c43e92c7125614941aa8ca304de195caad83ff0d0610b40c49415224e14b4302847506be455a25cc027002e005429280212696533c39888a710d2505c1d184a50df621f41aa875f04de1a0caad40178042009c25c949b258e125408e870b2696472445290851082005c5eb8bb117462f6c2ce853f1bde2f3a420c021004e4d2c39784b92936125408e870b126216742e7863d06a240ac7f8955917bd12e65968e3a85cf1cbc1a58bd716ae2e8c5c089df16da2c2ca67873108de04cc17388a51d4a36fc42084b8965b0054013849d0042533c9a585870a4a1cc4453887d06ae06341aa842d163709bc58d4021804e1c2c93a8020964f05a428a402180424e6a10ac5250b05030e0c383568043030c01086fd062e4e32010c015004e1494061802106ae2c540b481630ac2032c22b84530b060d540c388ed050e347c253821528d64d743204b1f9fe2315a58ec525003a007c1db8095050e032caa04b1b87fe195a58cc70327ae554c28a459d92561672010c0c3002a14940138abf0e06128c25092af075e00840c38582957f0054292892b06aa197c14082d70ebe1bec25092af075e3fe232fc65f157d2c56292857a9623) (q (ReplayFast.packedGroup 6 0x493aa46c51d249d08d61de803304694fae33d93eaa4bf0214041925e886719f42194dbd88d6044c24547a38f4636f2219c527076a10ca93bc07f010649da726c3fb07ee3932a42c7250e81386e149828f1c3549c633a9270a8f709442fe546b8dfa1c042fd44718c0e11c205fc0bf01764f5c27385589e73098c13582691e71519e28c8514a88f020c93cc08124f151160bb81d4a87b12741de52d38e52166c969530b8cfa4c2aa19c67d0b7d265629383b5132a0352986c72926193b8673d8ee11ce93ffe7ff9416a48f188c923542f8d02425aa16c43508620e8c1ff9338a85350a413d8c78a85300d40b794b0a84f10342a4850ea83f020c042917e9cbb19fc1dd8e5ca80f166411480d4a7ff1c2499e53fd86a61c129cac70927294ede9db8d78a6db0fa41f9936ca7f7103c33253f18e121c1c32353d9974a116c5bb53cf8e0e1c2c277536da6da35ca9dbc3e91ae54ebe1f48d70a75b1434857539b81ba036c6a9424583f20974122539995362ee410f8b04a72b0aa41174a0182ae28029c8c70b17192806500870713c54e3687a8014984b274c26b89d094031c2c6128a009ff732247fd536d9ada015450c536b83f24d7615e8242a6b7024c15b535981ba323250cc7090e1647ba505ca0b1432288a3f7c0e30fdd4d163968342a66f19d42cd8666a647149c7f9531f8e3e551298ed00d1c5a1b7a7fecf9f1d5e0c8c7fe53098b1a1a143089398a60b06d490252f1837206d49b94c45aa8640c462290fea5df0d4c7599486988b31141c152e9811e0ada96dc2db1b9d4b66385929a873b0e74284841aa5a71aac2fd4f6d87d63db2967c6ab28714b3633f85c0a573149c1da84a0a56b1a8c31a86770db9310622b8c40a563115c22792ba9f1f06f41ab4f538a3a143a7a2cf4504be09747a94f459e8a09947c742f381b609ac36582f283af15a40eb52af81b60aec05752aba23a099489f529f8e1625b294ec53328e5498628c852502e149361c58405288a0eb2864c0532191492638788cea48f4a9426b8ffea1e7433c23490f2a43f1a1c32951c98e2a4f6a6d9c67504fe0d641aa870102123bdc3354bfb8b362fea674d1c919d236ca90ec67d0b89484e07e81010a21478634d92baa3a31d2c0cb51c982fe36ca750c4491d4146ee0688070a35b069407087a0909b173c35d84570ec11ba62999085109a1ba43aa4ed18a4e129a702c6bd24c21afa6decd9f1c0a05dc7084db39b7a05d46d94ce982f63b4257acce319d22ba457a860915dd33ae10f8bca99c7338c6758ae70c222b928cecb53043e2be2675c60b0c3a2bb2671c6190c4a18ac6714ce999d633a430a8ce499d7183c3108cea92f319344bc511d807a44728c9c26b00e5464601e806e9d170564745518f805e047a8c1c039011145ee07a8138a2df148494f51659cc20fa472c514b89ea05c289fd1d105dd44de3978646a25f0afc8a5512b8b76237a892d43d0e9d4476132806ca2330e3422083caa1fb00e403750fb837e051a87bc055006a0ecc11a47ef85821fbc66447e183f60a2c3f050ef9b2a36146c691ad1b1d300621f8297180129d603d82bb051644da179c2bb05e5205e40b879494bf19fc2df49b194ea26c40e88a5ea1cb27644ea853913c942762c986370b81424e10682d504a1254e3928257018e051a44bc68912a6185417588969e7b19c479e508988961a62826c60b0bb140ce33d82b0a05b1054966501d81f60512806c2d904ad3fe621c8460846b015411a4ff38ce6493a25bc687096e4f722d3c6cd27fe169a722cdbf28cd345684d869f0cc933b643b88c08fcb1a1c8ca90890cbe345445388ad036621f443b877719d9080e10187e504e1373e2c3886d1102373c2d446519c8a19427e4c055178d3f1602c94b1020600d27d8c5d10b96405a6dcc2bd1b713e9e141827900293e8e07192129efb17ac2ad4f639bc60f6ca9a8033066609527afc39721964e0c2cd83da9eb711041c683c89e9b040c77b4f4b83624932450c8a11c41384e3308e129e7b16543334f298d3a199a782c45b2a953a2e0a78e8a9dc7036c0384ee18e7e39f276cc59b19dd3b3637e92c69d4b409480985cd1f3538ee1ff866486db200c1b64dad8cf236b270bc5d12255074e06c81d3230601ba705c3e3209137c626991908efb14cc3be4deda79e1cc26edc31725cd374e434887d26b2373eaad821904de0ac26e2c67b05fe1b7a6dfc2db0701096e2c288bd117e230443488750eee096a6beccef1a8709fc8324ced8d121c44a03858d0ca65184a3384430bae07f46764d158c56539a677c67525d133b607188c499b317dc5984cc985823e9a65cc1ab1f452fee3378bfa93fb02644fe4b278a3e2c9a65ac681225d035633e931c808703540214ca38ce63cf20b3c51f02cd307633f8c1c993f146c9a24c9d81f63b4a64cc2cd22c932560d292b8885f0974705442d885e1d342164c938ba245bc07b4c8d87e600fc037489f829e3ec41f490c1113e004400192b099130bf417b80cc98db0e1417e948e98d713bc6ae4c698e521ad43af4c618aa215fa62bc75f05ae0c3c1ac810902e1315635392ee988b0e04620c2d3274d30fe3af82d3231930d60f48384886701fc0428432985f1bec37e810c9853165c1d985be984b136c26b89ee984717d43824c2183ce4ad25a2c72d0c012c565a28b1497d3) (ReplayFast.packedGroup 6 0x4f2ca728252aaab0fa406e843b27523b0c6c380792aa2171c2f283cb1b4a45c46ca82cd03562072aa9c251005e0512aa8c2d1278a095ca7b8d8aaa9f4ea41348d8b1b260cc4898554d80b60cd43828393020e41fc241554b88720e2c2025549801204daaa2c3f72a830f6c1c78d96aa67171c6ce82d51b1e01ec1688d9105b2369415c80cb018e038c21f86c90f421e6440487b90d261a5c32687510ea6366c6d0856109ea14346c3937f02c154c60d783230f6220748c087d5001e09223d8c00900161ec27f4c6c91fd10b8e22282e2aa5b1e7c4028321258154a62fb8d990bca368c067803d07da09a4038877f0f0e54a43fa8d9105760a2c17886cb1b3954a66ce9529087610fc6cc85f71b4954a60748d89019e01eca9482c51b292cee0828b3aaa532194a93c1a51b29547e6ce9525019e03a46c4951f1b1a02dca948d992a4e094aa94c0e91b12053c0d18d9d019e0fa48c8878329f63652a93c03301720f6aa92c4390876366c99f8d98aa3f053c0d1825d28b23652a87c14f298d542e25894c6a14710f48515509834a0afc43254fb80f60b1440e40a1814202ac21d8439087a10fc6cc8d9b1b423694042933f1882380c6c854f784ba364c1988d8ca6ef0e4c9bb54f580b633c488e806d1b1600dc102803f006a0e4c6cb54f19b2653be1988d84a9cf364413280e305821b249e582f10516363a664ccc908c9538619583e904ca00f49d454c9841a081434082b4a98f05246c2540ba14a364a9d7c37d1b254ea606e8070a723038c3658464904b479c6c6820501c62094416888922e2216422483e908ca33242e393cb1b1e4ef46ca81af1b0a09549c4c3311b2533261f48449113247c41e68cc91b3614ec6d38da087cf0f9c8264273858e09cc9c48692a52f0b3c186830504fe04648fdc44f0739479e07182cb04be3a861f48ea0a3a31434865515f887e36727c4c5cb1e8a3e228a1cd9d0b8e0af47a287970876413685d8d989e8b000400591429c07171c2fb85e31b1a368c15e82611b3a0fec7018e2b80fa10e43cb4e03a176366a6f9cd85272647ea6d5ccf10e9d369e21d8da7104a20b47d14da785821b2421d86930c92369c1e5917110623e8a6d3ccf1070e0e2485c8d970a3a4ea2664c00d05821b24071843b23d9324e9e58d8e82830504649826b1991324e135814105821b2407188da82830f9c21d87f7106a3e8a02fc4490ba207f403d82cb19260f2c40d882122e244f4780832100be358c40e405f81b2017c6c48e2b01da05026b1c19f028d357e1f183e920892cb65968d5ba816138c26e8a0299d333a47014c15987230526acc585209935260a9815702b237ca68ecd1d05260a2c6d54d1d9b4e0a3c7414057886a015c295812299e7270c51e811315fd2806295842a930303748f38ff8928b053c09d48ab88aa33642fb803307b50aa638382ff06a20aa217cc54f252d0aa6455829f00fe0aa44c087070e160be417f8a0118d652f46a48ed31a1e25143618d1d0ac6053401e874b1ab603746798d5d0af64e449d3843b00ba356268ec563029a00f436184371ab603749c88cf31ab934669d78d7699e7158c2bb8d5f087a33cc416846299e7357c0d8807b10ca0b146ab4c6b831e5372500ca010e964f3c2c14a0191562604383870b05fe54c4a5e8945940213cc6ae48ab85fe33cc8af8c6b06020bfc14488ab02e61c1c385835102462514a5e4c6ba9ce03748af867b0552086415a803d0e0e1c2c18082ff05120d446798d1901121e3c8b8878300e209a412e8d611a7a1b64a52820d2992358c2e38d59087e531c1e684cf18d5346638383510e1605cc7a28123297a05fc0a68d1d036e343a4a2c17f02f634744a28d18a2bf1c1c17f94e10e0e1c2c17f83f906a231aa154d1d1055219ec8af54e785fe539a9e8c0d127a1539e38394e099e71c1c1a88cf2a9c30d446ad54dd8096049aa6dcff90c9a20bc4138404a2bf1d2c8af8434a99b0c84780521780a6049a8e8c2ff0dd90aa617f82a90ddb1c1c3764f898596098c3cb49818e0e0bfc1a887091bce34a401e91d101f6343c01786f10dee1c2c17c82891f12053c0918d1d02e6063c19e8d5719e6094406880891a7a1e3c12e83230faa26027c4d1d101f603f468c87091bce34a401782f91a1e1bc437b833d1aae094469e825d03f23e228e8c02f0de21bdc38382f905fe0d4490b91d11a1e0cf46ab8251139a0c8c69e51d1a42e1c1c17f8351297a040c8e881b72999474668c8d1d23a205d44d654cd804600a4903843705fe1c1c1a88d191ab60374076874b0602533290bc2ff0e0e0d44a5e8d5b01ba03b4014874b06020be40a681551a1e34740819217036e346421b94cd83d605cc0cd829f1a923f2c6ab54c999b217ac36e54c78e0e2e127f1c7071fc552f638383511a014e4606e83f908ca476c0374a0194021c1c3859391097a131c5cb53918e0e4e442608bc0a96f467c23054a5a7964f1415a54a18e0e52761a48d609ad728642778d6a9433013c50c515f8e961c24385805508620e441de4f458e16048c0f583511a3a05546804ef3a2be453472fc01107912c865908f5d04ba3e7a590c26304d23cea559ca05164126e672f8a56935726e44d54a2f84d2098c77949bd84320a924dcc9b903a2072c51749b99566072451a49ab937a26e40e789aa9e733ce47a2549b8ae6)))) (q (q (ReplayFast.packedGroup 6 0x360348da51b0a0194006806680d33614063806904a232e466c83211b32053c6c48d93036a06e49bf8da11b2a03047a5406980d200346c240c18f5a1ed48b98823018207dc102820d1b16363c783828905164ed46c840c184a633642e385e51b32368c22383ed2299019e6c48d95037236840da8d87018e01a412982511972171c1908da522a6112c16687b32ac6201442c80db00cd01a66c481b5041e08341ae400d801a03640a780691b4a32e4102820d1b16363c01e806d0f0e1fd46ca812b0fe2215a034c14f22be01a401e82111b1501a60a7800d1ec603640cf806900da00249e3406980ca00340cf80d92ac244d2006c00d00d2361406380651b4a364c45b83311c9101a6063806906420034032814f00d636946c488b7036a06e410293bb26fe368466c85c71b323d2c25884470f6a208c1e64069818e0944102800d00ca22dc6d2400d833e031c00693bb2796095c6c588b71b1e0c84a7b8da500f60b1c6c287df1b3a3624a9280dd036a4dfc8ad400d911a368c0cf80b5018e171c2f285eb0bd236946cc8449001a36140dd81bf036e36546c38da11b120b343a9807901b24acc3cc879f1b2e45cc42c86970d8601a4128909303ee363c783828905ca0c246c84069818202ec678824d29ee0cd409f93771b1500364468da30bca36942f58d99089204ec0068da1037201a209dc88d1b4602d40638251040a362c1328d911b2604ec1868639069104ee6c982651b220df4034c7df1b1100366cc84b11b4a171c0cf832102761ed4411914d079e01a400680112ac2456a446c19f016a031c678896104d209ac6d08d8b1b26364472493bb06620cb419083331b0a36540958d89036a0df49da8d8726fe0c3414e915317f61eb43d987b9100a3cfc0b091e51b3613d44468da49973031c12985e51b4633646cc82510642171c0cf83ed12c2368422393891b0a12c48a690c3027525860df81b91b0a04ac6c448b79b1609a413288579b4622dc6c8406580ca1f6e6cf93930a8f05640db8d8880cb151c0328d888a8f031c0a78d851b26151c64c8d8c8a8f03248af87db1b46053c6c28d930e7e03640cf8d95059a06ec6c38079015e215c3cf8859037e36843a98cb9211219246d08d87033e032427884ef0ac625842a384f91b36106c1c8847b11cd32e62e385d107b23662032d15f036e06d40dc8d851b0e36846ca80651b2636348458cb91f1303746ce4cb9859a1d4c03c819f01921e8445a880909621a5c6cc85c707b11f6e6c9915f018e1f6c6c680651b0a326619895528fb7172c13182cb033e1f6c6c281b71b120364aae8f888fb70b2c0cf814f1b1206d40dc8d871b42365403c8323048e45743eb87db01b6200c404806799323642032c14f1b1236540dc8da10ea6364c3418cb900ce1d8c0328ac8a29b12c41e64cb99b2a0b340dc8da10ea6112c0da8d8700f2067c06380af0f42200c404908b0d2e171c12b93cb064232e46c7508b818e1b0c8528d910d9236727b1c3212126363c163807b018e09441028d8b04ae04ac8aa8da3089217ac6cc47df8256368c06c8d95033e031c3ef83211c92424c12b8d8b1b1e17ac2f28d991b4a1124a7d8783232225161f48d9c8fbf04ac6d180d91b2a032467882111b1609946c88d93116e36943ef8d990bd63d8a45bc0c9016a031c36c85e525021aec9e5926a8fbf067c16684490fbe12c46d081bd1b0e4dfc03c915a8fbf45348b1807b073b00346c783cf0b8e4f2a108c12b1b460364063820528824eec6cc85c70bca369422492b326f6365a095c0d9018e04ac6d288b7073a09a46c58e49278a54a419085c71b320fb41088da1037a361c8ba87b52182208c3c2806f000e22646ce439d916e04ac6d280d91b2a067c06480c719e2251419091311b1600f48068251212601b42e385f50bee07dc6c7877f0f06448c6cc82c529f61f7c3bd84471b3636841ce864904ed25160958da501b2067c8458d8b007a473c0368d870efe06f43d58da1128a12c44558d98a11704ac6d280d92a5236641f6821100e636843bf81bd0f5645d46c348b78256369406c8d95033e031c6c8826b116e0c848b38bb1900a4b0245bc26b1b2a0de415f80d91c92362c01e92ab05120a2c6c7820d211641f41438d990b8e19843bd8d9a825703646ca819f018e55840958d87037a36843a98bb11b221b1c1359223116e0c843f98e490f0644746c54bb181b204ac6c381bd1b42112cab0819f018e030405d8cf12aca09a46c58d93040a392410893c506420ccc1968d990be21c1408593771b2e47349e48bb10efd55966d0844b2aca0c848988d8b2ad34554ab3d09300f6363aab2cd951b421d4c225868301b2067c8b3880510b232642e38763278a245c8aa8d8aa44703641bc826b24460dbaa94c0c70bee4eea108c0d90962111c44f8d9c83830a74184412baac2067c03c812b1b32172422483ed0eda558c13482051b1504ae0e1812b02b6070403c956101921a0c678956500660844102820d1b160f6c13485f922aa448c22295291b355596ab09563088a366c1cb80c907a5558e07a8079033e031c3cd5561859a3652aafc32104a155761fd8d9caab303748f45529a7020e72a8fc2c71b4a0aec6c895292a3d555e8498d8eaaab113c6d054e588760b441f494e52aaa00dc01e803f1b16365c1029378a9cb1dfc40c83cb0b8e) (q (ReplayFast.packedGroup 6 0x216432691e50ea60c8434c85c704b109c66118d85035e01ec46f832304e210dc2298455015e36846d2880323c909c66118d85064607f41308d91035e01ec46f8031004600a400682e30fc6200440e827706e219243a8868f1b4a0b4c06686c101d2178c6c48da3029e098c8a34261984636140d7807b11be00c41388d9b04c2363419182e105c6207421c8d9c85c310dc2298455277a36841ea8da484c309846c3810b0212308c6c281af005e33c42fc82e1019610dc229845504b24ef46d08da506420f5640291e485c333c41308d870212042c2fc83d484e309846c3810b021200c4678844d04e2358c6c64271889a09846c38c231b0a06bc03d88df01da00c40fe832305c61f8c400881d04ee09c41b483710c920b848e891391b421f5c2a290c105d10b8e3ea92450fd109866118d85035e09bc07680311be6058427a8ee30be236340fe82e31b36432c32490ef1f8e09840328ed485c703b46118d85035e37cc0b084f51dc617c46c6803107b6171c1718e031b493b8e229844d1b4213e46cd45f191be308c6c281af04de3c1c9de885900623b8c6d283d50b8e17c42f593831b46366c363864d0d253d8e8c08f5f86420952783c031086e3b54771c5f707b53b5621b8da5088a3d7c6cd4df3984636140d7807b11be1ef4057843724cd1efe3df88050fce1eec3ea81fd06463c1c12082e1247936d60f98d889ac717e41ed4cd9807e550265cc25f1b2132662278d9a992714742884c23820604141ab45f98be217e43824b6d805e094a46fc8df2ac2369209ec13d21863d6a459c8b31b09237e01482b900460f3c018801b005e33c4a4b88df04a625862f78c2291bf00c401480230036525c45bc10b06ad22d600681429157050c6c243e780660f5a015c1a721450096017800d298e10fc06e85c710ae00946c6820d0bd6363c6d1807b058e1b143cf886510b220b4349864d1b360f9c230402590ae03740fb802b004a003416588ab00f601f46c78d9b059e081c2268d8b019a03a412e8d890486053c8a8877f23a522ae165843f01ba07dc40e87d5049222361918d9490af06bc6ca481b85a6033422b9412802306bc3c180dd29f6363c3bf88190012004443282c91b1a4f2c2e385f7113236623f8c1af01ba053c3ef83930efe1e0c40c87ab026e002400887db1b4a22ac6cc843b113253ec2e38c92872703746788c8d1b2e0e4c03783e907f636646d185eb07ad1f7e0d780dd0002001c001803d026e362c3da9161278a208c2e388991b3217dc6d287db887e0b3440e47ad9b1e01ec3bf88650f2f364c197cd95035e36146b1832f06a91db612f8ee28b030e2421d80dd25660f2c0a788231b0a53947618d8d1b0e0b2c6ca80792359151e06c815900dd0d061a08443836636521a0c3e901ba1124163807b015e21943d090c10efe208c1a084430ba236349e28e2d1b160c8401e80712aa236142588e5f1e95110e03d82c708920d0406e879f227a1e8441183e9001a1db48a68d852aa23634a668146868303743d0882307d200342e3876d229a36140a181470636041ca7b93751bce362a13ac2d106120a2422780c11b3647c440d91730682363c163864d04e90d062278d9b23e2208c3c483e901ba0a748498d8b007a01c46ca94f7059a36140d7877482770b1c5b640c18b8e03046c682d11c5a0c3418494a50cfe18fc1a28d928183171c21d80dd001a17446d2845705a61aec85086490ea23654034920b019a363c04081fd1f8e361a034c2c900b236140d783231b263b543688d8906e6053c1b7880110064584aa480ae801b00346ce813b1b3203241f980c080cb23cc6d1400d9b3a003421c8d9b02764132006c4431b12367406e800d1b1a019403c80010012361c0dd8d851b2a053c6da92a880cb367406e8069001a36340cf80651b46098c1ae879680cb00346c6835d019204ec6cc80651b4a178c2ad8d971b3a0374034800d1b1a067c40e87970f06097c6468d911b261f6c36c834080cb367406e813b1b3200346c6819f01920194165881d0f06323406044439b3a0374034800d1b1a067c0db81b51b0a361c9bf8d9500f20b24191879722b6097c1318d9300ca36446d18ed51b4901a62e3813b1b3236740068d8d033e032422183db267e0e1c1c78d9b1b2e01f401f8069103a47b48f488150d86098c1d68d931b46169446f4443801a0f3e6c6835d85923652034c7db1b3a00346c6819f007e3234034877f047a1eac43280790012361c09b81bb1b0904fe8ac806e827700346c6813b1b0a3654164819f0376361c03c8d9d036e362407081bf1b420fa485186c3087620748b8813f079e17441ae8da4879f35a41e5825d04c60e246c58d931b4644ac6cb435d9b3a04ec6c281b71b1203840dd8d8700f2067c0068d8d1b2a0b240df8da107d2428c36180c9018e171c2e686bf1b4640c4322421187ba49ba09fcd9d027636140db8d89037e36842b48d9f0b0204fc1f289f2827f367c09d85471b0904ee6ce843b001a36340cf813b1b12038409f84b11b4206f46ca8d8726fe0b241918079029e456a09fcd9d0276362421d80e1113d04ee6ce843b001a36340da81b91b0e36846ca80dd096222d2095c4471b32112c2218da51b360e5c47940c1a596365a034c7db001a36340cf913500f2361c0dd8df31b29003600680c71932364a033c5eb04a5) (ReplayFast.packedGroup 6 0x38b40748d891b3a0ba66c982e386420cc4199832d1b0a1fc46ca426184be0af406d85c71c56450c6cd42479b3e0fac6eb8d95066236149c984ad035e3bca122c5950b8501860d2806084770b642f29422846f0e3c47941c78d020c220b0c013116901861bc81d880470cb46c94013848a36641708d9d048a36641f480611b4a008c6118d8511be004c7c4837110ae4802011c0611b4a0ba46c682611b42008c01481611b12310465c41619f12004c1228d991846227c6c240618026308c6c282e91b1a3e2446f82451b321744a988d9480273e246118d8510ae36541228d99184636141748d8d11be03b419180131b4a0dc440e879922b61e0c3ea8161078a0f1c13b82e91b1a03b411d80610ed105866118d8511be03b48ad881d0faa45c41748d8d048a0b8c6cc4013846e0ba46c682451b32237c2e88161103a45c43ea8249002625141e54161848a36641748d8d0ba21a0c1308da102c2361c01880230052003403d807d1292363c6cd844f0a1a106c06688470cc6071a11bc2e91b1a09846d081611b0e09146cc8031001a032c11b807b00fa363c6cd82d70a1a106c6d285610cc617440e38948846f08dc6c882e91b1a237c40e87d5048e369416b8d8f04be44e2123c2451b32237c2e8825f048d08de1748d8d048a366446f82d3059e36946c785d100f608dc3f442e9873a308c6c282e91b2a06bca99439d84c2368417482d51b1e0b646d2807b11be0b446c880db184636146ca81af0f4220ac1e188650f861e7c40280cb01da00bc006839d1b120de47b181af0ab215842b1875103b204cc1b743c382c2361c1228d9909ea14342048d9a873b0ba416a8d8f00f6237c1688d9101b6308c6c28d95035e1e8441582d91b4a032c1308da102c2361c1228d99073a12b46cf85770bde42bc6cd84f508110e7617482d11b22036c6118d851b2a06bc16a8d8f00f6237c076802f1ec50ba61ce8d9d048a36646118d8501da00bc1f48b6d0b8e0f3440f90c104a20c841748d94873b36741308da102c2361c1228d991846361446f802f095a367c1e18131029e36242bb85ef1b360e743ba43c3984636146ce8f8911be03b401783c310ae1e6a2f7c44f27590f0e1228d9907d209846d081611b0e003403e80011b3601bc227850d0f12156441a856308bd0e762e3825284c336541228d9901da308c6c283c31e961ed4411916104c236340d884b111be3e248c094fb07390f0e1308d8d0642308c6c281b1005e0954a99825084c3308c6c2888d048a36641308da50ba2308c6c281b10962237c0768f890f624602130cc231b0a06c41228d990962237c0768f8904c20dc60b08d87006201ec03e8d8f1b361144330816f08350986446918082c336541b88d9104c236346118d85064605821b8c3c31b4a09846c68c231b0a06a403c82451b32237c0768023005200341698f8906e203340748d891b3a053c21d888d22b50dc61e18da5184636140d48079048a366446f843708a2115c3d08d9b1b423674411838d09620fa41e4416182c2036c1308d8d0bde09146cc8c231b0a008c014800d086e10ec066832b113636220b0c0db078636941308d8d184636140d482451b32237c0768031001a032c16b8d951b1e0c8c3df837102c2111c22084f51b42366c20d86b10ac10f0e7c48c231b0a09846c6888d078512ce8f88d9a878709146cc8449184636140d488df00f21e84411879f227a09846c685d101da456c171d15d0492004c03583ca84c300bc13082e301b60f0c6c842e384c20b8c01784b305aa0b446c78d951b223d7c1b844b384c22db2171c24505c23662130cf890b8e09846d185df0bca0b8c1228d991b4a1124611815b185e36140d4807911be03b4018801b004600a40178cf1230212b46cf85f91b22466418d8b43067a41fc25945f98b8e36541308da30bca36942ef82e3048a366422485ef848a36646118d8500f206a407688df230212b46cf84b11b421e7c40287990f7232541b4815d1b120dcc0b9922c86e309146cc8c231b0a01e40d480ed11be46042568d9f096236843cf88050f321ee493d923d02e632541b9922d1b110b8e1228d991b4a11246118d85035201e446f80ed006200bc006832105c6364406d825121261e643cf80cb1b1e1ee442c816109ea4e0420d8d9b0c9a3cfc34c92a31b4109866ca82451b320984170c43b1b390986611824502b6181c13082d91f1217bc6c281a900f2366446f80ed0062006c0118029005e0034678879f015e201486082e11e96368422b83710ea215842408b4304a10986617946b0bf61bfc0864245984636141228261111a3632130c245064200bc8cc90931b22363c06d82611b2917c60a78d88848b00c41eb926708a636846118d85086e06c46ce80dd01da237c2268d9b00fa46042558d9f22b61e8441a879f10b244f422a8da50b8e053c6c98d890be2368c2f5873f1b1a13c427787e9048e09142bc847d1b1e097c6c584a512ea36422f8c3fb0d8a119429c86968a8b3df46d1427784ee01c21eac25f0eda09de002824084e3098c7a2915c84c301ec6118d8511be03b4014802f001a06bc1308d9104e23634168827723fe03a46c4814f05c6456c8af8da50bee094a171c2d105c300bcaaf427784c236441388d8d05a2308c6c281af00f6237c017843708a6113422a80af0f3e36846cd8da51006))) (q (ReplayFast.packedGroup 6 0xbfc72390ea80bf00946d186d91b4a367436d8cf10e9e0b2c1b6825d1b1603dc6c783411b4210ec1f480dd005a00946d1800d083a365c1c492b300be4e4c2b985811b6903de167946e8047366401680251b4633c4065843701ee1d34095827501820c346d28d9d0d8609cc6c683df294a0c2c2f483351b36113c6d083411b1e4a5c0118704866b0fa406e91f122e220c42304273851210dc165836d04ba362c14e8d8f068207f41394275825610dc01682751b1a4ebc6c480d91b3a0dbc6d2845708a20cd46d08d9b22e201f4204436f85960db412e8d8b1b260a746c7832f06821dd41f3436d81ba3a8219ac4510966367213ac12b05fe1d340128da3294a17946d282751b390c2e8499131056909d601280cb1b4609d46d083411b1e424ca0582e385d23622095c025005a032c6d19281061236946ce83e901ba1b0c5ed8437002600341858d8d0256362c6c9837d1b12365417181a52126543c6c791910f0653ea185c3e9086e0b2c6c9837d1b1236540d287751b36113c6d088bb0ea620cc42c86968257475c9e240f7804a032c6d18cf101ee1f2c01280cb1b4636ac36d82a10556363c6c5825d1b1a364c8528d891b2a04aca64919884e709cc6d0864d193103de012802d1b32368c6788d9d01ee4a042288d9b23e2208c3c48305007a49fc6c540f7886e36640168d9d01ba0fa43b38f3519e2369407b8d8d0616366c2278da1068244946c7430b886e36640168d9d07d2037479a87671b4a03dc6c680251b4633c41ff845912ce09d2182c3e9275100b66ce80251b4600b40608da5066a36342e88d990b8e4cfc6cd844500fa01741658013001a33c406e836d059e482c1858305061a114c14e86c31b42362c3a7825d03f200f41b78d9f073a207489a87d504821ae419083d1aa1e36221cec1a71b1215e4a1f436f87f2159494493a886db03740128da3005a03046d283351b1a17446cc85c7267e366c6c783371542365a19bc64d088a00fc1f9838b249a536c2d2925881831b64348402d866a36342e380251b46030436c82fb1b4a367416585d11b320374006915f06e600b499f84531b36368403e8d950ea606cc1b680ae81830cd46c685c7004a368c06092810612369406582cf0ba2363c6cc855b1b2e191432083db267e43fc8bf83871b36367422280dd07e6344ca6d40c1804a0cd46c682f71b3a0a242e38da30c8a19042d283371b3217441f480c11b4a08946c5829d206242842e7845122fd089612e81f9007a4ea411287cf0f0d0cde0128da30b8e190432283351b1a3674006933f005a114c19b84551b490cde6d08d9b087201f406e83730d060b2c75c91b11b2a1d4c0d9879f100a0dbc11e921115e500b602e80cd005a0f6a19ac5c71c5a09c69e59364804b004c00694ad004a171c2b082711b1a0cdc9e28f891b1600f419a8d990b920fb46d2807108a2115c3bf8d9b1b4220647ad8d93096253bca85433585a2198a138c025295a00342e585cd1b4a36641699214804b009402d8d8d04c601746cc8f891b2a0b2417085f0804b52b4009800d19e2009413182691b1a362c6c991ff05a244c41028333086e0cb47c493771b2e09c46cc92b3073a36bc6c44271889a10b2012c3351b4a181c0068449004a36342ff82cb0bea482c6c78f8900f645ac6ca87d507a205846c281af0646457c13843d187ee365c953915f27623682012c449066a3694a568607001a47fc0128d9928d636741f694ad002633c406e85f91b1644c4102872d26ee365c1e4803f10461e249d44025886e004c22983d11b3a36843478037217a0934012468f9b3a0fec36280dd27521e1c3c48879106a18cc232872f0ac615942788d9e889352b42248d8d066e0b449e28d8b1f1217e46cc8663878636722fdd12304a517e61f6803d086e004c006877b00e2366c3bf844f103236841e6914d29e2542a224c3351b4a003416585f52416363c7c4916b22a21dfc2fc8d99089217c22fcd54519b201c22fac2cb086e3e242f88d9908a611346ce8da11b360fec2218e2a8be30fb46b44335a95a00341698d9d019a037421b845508a2115c6cc8d9b1b4247c403e9171066a15843bd803d1b164f142048d8c8ac3098c1348d8d278a362a19ac00d295a36742288d9b08aa36648f888230f1245c403e84571b4210dc1fd80dd05a633c42048d8d0bea0cd4aa7806f1b0a364c6d785f0866b004c6788003007e00f46cb8d8b226208149bb8321066a22ca204d3b11b290f9eaaa8d9a879310ec1ee921884ef36646c682bd01ba10dc009800d23ce369422884571b36368403e838d07d2110c3cf8865103a44f43bf91710792542c190827684cf369422b8da103ee037421b8205041a362c6c7828b08862312113cd910d96036c22a844d1b4a366c1298205041a362c6c78267044d0f0e9e28d8b007a0f0c22a844d1b4a366c1e38da307f609a43628980878f0f9c03343c386e20034a114337801a0dc48ff412b9b2604ac6c882e31b3904ae162826f00f60e74a9380d90642016c00982db066e09ac1328da31b1654b4102843707861024037812b1b2e01541e34409886e016c0098037007e365c1e3cbc71efa366c2208d9887871dfc3ff92c082570f8c0958d991b4217ac93243379b22365493c839d2a4e0c8406d8013062e4b0440088050f06459ca7a83371b090e760a794f086e3) (q (ReplayFast.packedGroup 6 0x83403e8d9b004602cc7e48d8b00f2361c0048001064205846c281af019e02e40078d9101d601a49c980590efe1eac9658d991e9636842bb85ee80b3099401180cf017201c4a70805880d304dc8a2911c80b700940048001064205846c281af0046033c02d8d9101d236746c483f3029e4f1c037405b804a01ec6c78009064205846c281af0046016c1958d89029e04dc5d887b280b7008c06783f300d220640608789106a016c6d186cb08c1016e1068023016e4f2c033805a8183008c05b805d257a09946d193cb1b16510402d406987e61dfc41692bd1b464f2c2f28fa31b4900960b08d85035e008c06780b710ca20743bf91711b3a003c0128d911b2e017495e82651b46362ca2093bb00b736642e383c8804b05846c281af0046033c432877f017202cc058801319e2003c6c880eb1b260cb419980251b1600f413294e123d201666cc83fb0a8900961029376801f008c07482e2800b0c840b08d851b2a06bc01180cf01720014a2c929504c6097c6c58da31b223674001c02510ca20748ad877f0faa000c0078c8d00de09246cb83e90b8e00b62ad8d98804b008c6ce81611b0a033c03d80091b1e04dc4ba90c11b2e1e146464005864205846c28d95035e008c06780b9029e362419580e91b22097c0128d97259636641f480050002002c949876c804b00fc02e83f323d21dfc00591510481008e011816110ae3612011cd9d00b2008c0128d8d057a097c06d8013001a00b46cb803f07e601748f4877f001645441208321027500b60168d99071e00b46cc83d3005a36642268d9b00fa0f5c2e3805b1b29017601f83f32751016e02c8023004a363415e825f01b6004c006827522b9016602c8da1087a367202cc02d1b324a9c6cb8d9d015600b46cc8023004a363421c83f31b36098499f402d9b3a0efc01180251b1a0af412f80db001a479c13b83e9087636940168d8f01060b5c06680591b0a215c463800590ca20748f492010efe1f54002807302660902016cd95004a36340fe807b0876008c15e825f01b6004c006802d103a1f5413a8240805b004c00681af1155009601180db004a0ae416c82d51b4a363c6ca8d9d087e1b2402d8d9907d200b46c5882500ba171c34b86930ea619346d08da71b35017601180db004a0ae416c8da505aa363c6ce805b1b320fa40168d8b0282368c16d843f00f6364c123873f0c86191433b86e080b7367401282d51b1e0b646d280cb0046036c02d8f7d0bd6365c99f83371b35016e01282d91b4a008c6ce86c905b6368c371826b07f62b12016c03d04ca0a2c0fd91f300e100966ce805b00460b6c00680251b4652b413583fb019a00b41138d9902823694133845708a209646d08d9b0642110ca7884b1027a3d6c00188230f120c12016cda307f6008c365826b05b600b46cc85f70dc62b12016c5c7086e0fec01186cb04d6036c00681411b4a115c22886ad1b42366c8f8882122e21fd441893911176158c6c481f306e60bcc17a8d8f051223b2012c023001a33c40128d99087600b42e385e50bd2177c6d282c10d92017403482651b16364c4128e4906621a5c3498d95065a361432487530e0a06bc6d087751b36113c284917880d3036c1828037000e00fc01e88991b2e362c41085bb040a1fd4118828905e10176364843b07d2036c3bf8789103220d4664402d804a366401182db001a4eec6c5803d04ca0c143c387f529ce094c1339422804b17ac1e340239b2200946d180231b3a00b46c682d10bd60f0a016cd9d1b22008c02e800d018200b421f84391b4a366c1698085019900b66c8802d00d2363c1618d9d01ba03dc03d881d0faa1fa41908013001a04ee1398d9481ef01a43cb40c180d2363c0fe82c31b3a03746c88023005a032c21b8453089a11546d08d9b1b4a110c326807b0f421e7c40487e70d2604ec3618289061101a60348d9304ba362c6ce80dd1b22008c02e80251b460034905812b01ee25d4229844d08aa1b0c1be8d971b42366c6d28d891b2a0fcc03e82cb034a428a034cd9d01ba3644011805d005a0034060920b00d210dc229844d08aa362c6d08d9b1b4a07e403e82cb08864752060cd931b3a03746c8802300ba00b40128da3001a363c03d82c322d61f5489e81c10182033421b84530f3e110c6d040c19b1e021448880c11b3507066c7807b01ba0b4c6d28d95065e1f6a060c5dd0bc619b46d2864d122501a66ce8d91004601740128da3001a482c0958975089a1b0c6cb8d9b00bf00fc1f989808047008c6cc802d001a367402f8d9b00d2363c041920b23fe363402c8d8510ae0d743ba406984de017c6cd8d991b3a0fa401180251b4600340348d8d07be08ec8ff866d12f23692034c26f005a0b0c3cb877480bf36646ce843b01ba008c0128da30026003404291ff1b1a017c03481c11b1e03046c98da51b2a0cbca7d87d51e0209d619082738646531a0e0c00d0da2482a034c023001a02148ff8d8d1b3210ec06e802d004a368c0e08da505a6033402c8d8504e6363c709875100d23652139c43b01ba09bc6c98d95065e0c8ca7d87d50fd1070621d83e901ba00b4009800d05960db412e8d8b1b260df46c48d95034a04ac6c787ad29f645c43ea83cb1e02001c190950f00dd04ae16781c080bf008c006808523fe36346ce8d99004a368c36c8da505960db412e8d8b00be) (ReplayFast.packedGroup 6 0x2cac66740d38342034a2efc7170bbd252e1f38774863712fc79242478636091a4a2c719262d2506393895292271c446ac491180f64aba483c0db2325237e21f8fa291b319bc68a40c38b4a030a00bc5a5002d231e06395229177097c9d948b588823c4a195c6f306550b5629182d4842310ec108429f853e52d2459c5271e6d22ae28c9426913f19e494c489b81a243f244cc2ff2065225e01c91ba911b1144709485b8cde3ca242bc67b172520f628d92f6865f061c197482b8ce24a12412c66f23c120865b18cbe822f0f7408b47ff8c3e20f23f8c7131281104628e84108043107c01047e9a0764c3a3f3c623269d1f8e1c7839909491f7e6318c750a7231c23edd0bb0861050628681408faf014488840d381a651123e7c11f0246014c64f47cb835245ea3e0c28f23051efe16b866125c51ee60d9875327c90e561ca83eb1abd1ece29084e70af50cae37c870106551ec63d881cb03a229823d8c9b313d11eb627090d3223d1e6e296811900c91e5e27d83ff14011e4680087368ef719ec96c4775a85e00523b4c6270e420f142c2823d0bb11d9638186fb0ec2142c1ab45918b0a16443b245e18d020d4c2f094968ecf1a8ca1c46d7a32e232a368c67b05fe0f7c5c946c18e4a1234a2e85d305b2392209ec1b902791ae60e884d50add096e344825b1bdd1ac6273814301f6041c68f4699828e1a5e761944a8d230cf4347d02f06ad19b69cb87328cd742ec91946638b260352304c74716461d022fcc585263d12d626784b48beb468428745f18a4615fa2f7c637120517a683e835488132e0c5bf8b5f169210245494149a9be05222efc58d0d1a175a161c2e505851776335866505ae1afa075c68901d5107e2ee84cb083d17762ee84cf09b6316a2eec9ed098227ba2d3c4c5261e317450184cd192d160629384a08ac312741ce455f80a650f21cbc3971a3a36a20f9c0e903e5151630a954689671aac87f445989ce327a09bc345062e04dca25444f8cee1702226ceff029e3a4a224c5b70c811116427885d030215ba221c219126910261b2889687cf19cc84b43bf877e1d82122c67104890f7e11782330cf647021eac4690e2637b21e8c1a303a90f3e36b874e80db1654050867d048a328c103804d054601b21e3c5e520190f0e394854f0d661d721dfc383070231043af439d80a645041de4397810e347474082971d390e4e06b8039120e47c21b8c39b07a50dbe5278b91022627721b6c4350a3a106c216435d8d0e556a1a0c69d28710cde3948760866b47741aa433381fa05c2197c0fd036a05c2195c39b07ad0c2e564862519010bd6299885a85e74f645ce42f18cd6108415a42e996563382171c2e30c12184c56042e39586187c57242e18ce6516a16ac6f121590b2e31c94d48587188434489a11c6d09de38c931712963e94461814b11b109d633a827f056909ce930874e84cf149c7de426184c23efc12e8f8284c3098c1348f4684931a743af4247a8964d9408193cb0685090634d8ed8847719ec17f86e484631a8493642278d020ada107c8ed26890836018801f023d07f65ca811314a507e65c5811314910706042844f274905860f680e90701057e754814d1c7d05060de953e827b43142af413b85fe0e0209bc72701ef3b0c19e40eb8c1216142d340c1a1262bc2059c675266e0ac43419402815b4bfc5938f8f244102ae33a827f0cd5028620a928680db026c05b90db050d01a63398681002901963408b1880c710f40d9886480b7048c6fc4059a12e45da016c43d01ae13e40af87c10f7a20ac3c88403000e022a012c0e1251d008e0278bc68027173c35f84510cd5003e03f800e802304bc720400f812a528a006c40f000b19cc95d4003801e0c840098d8d02c236140018023000a44c46c5951f2aad0016002800c801f001401180eb1b2a008c6ce80131b1a003c0b08d85000a36240a78003015a02a406782cd0fbe3694036877f0022518a009c35d0005003e00183cf000a362400180ad1b2a0afc6c88d9d05d2003a002c003004603a46c882bf1b29000e01180b300060014050832a800b0014006c0eb0045001600182e11b3202ac0b08d850046033c074915f1b3a36246d28439000a053c6cd8d8d072e3654a2c826300c900161708d99087a10fc6d08da50bee4992001c1611b0a008c06780b91b2a06bc0068d9101d236746c4814f000a3634191945904c64a546d180031b1500160b08d85004600346c880e91b1200146ca91311b1655a4007d1311b1600f4011837102c236140748d89029e36740d780cf04d246648498da3041e363c2f494fb0f060e4a006c005001a099412f805b1b1608146c6400d8046033c0b08d851b2a06bc007881d0faa21943bf8005017200946cb800d1b1a0c8ca2c915d07aa36742e38063060a00b2006c005001a00f46c58205004602dc128400d800a05846c28d95035e008c067800f10ca1dfc0128d97016e004c00691352a1e36241958e4900b2362a012c03f0049003e0028d9502c2361401180b70166004c03d807d0002002c6c78d9b001e362c1038fc91b2e016c012877f22a201a47248d8c80d30c8c120405b804602dc12f82511b19009601180cf0026003402e806d06560f42007c00502c236146ca8265001e36341918904801f559c002cd95000a3634012805b1b2e3674009807b1b1e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x13bc6bf4ab789de2c42139c54b04e5162e2c58b5e92630054464458b956e1c1c2c5894b1b4123ee49888fa973b24c45ce493b926224ea240c93109012bbe4988aee8faf24c43eb4c45926231121dfc931077d178649885e0838324c40e04e7b926243b2118c9310461003e498800e804724c40114e4792624dda40dc931103538fe4988ffa9c5724c4a144b4392622d0a70dc93125f5384e49890f698f324c463c4c899262322262ac93118a931064988c40874324c41d04e0b9262528a18cc9310631380e498913a9be724c4a4b4ded926252c2485c931121536e6498930a9b6b24c49d34daf9262481a6d6c93125a1077e49881de9b5724c48754da9926242d2066c931019900d649880349b4f24c483f4ab78b162adc274812f1b4e36821adc69d19de09fc38086f925060d6c0a0875c9b4f252c37b876f1fc636963959413095e52443af4d9790e64c7a2c5cb5f1b422adc5be852527e6162c6ef8d970de20924061458b9262152c766858a956f2adc5ba4da38e0e252a55bcb5f156e36826cdc11313a12ade55b870712962adc383852518ef36745be4ab7956e439a36bc52f0dad2ade29590e716ee2adc63b812f170a11a40348713170618743988b5f25f2366c5bd4c77825e309c6338c7700d231fc234835f164a026485b88ca956f2adc8734da186c2290a6cfcc2d06c229a255bcb7d1b3a1bdc378892b061e13bc4988ab69b3b42b41f380c28c0b42ec302483f8b0a1c7441f4d9b813242da6ccc69d0cf20aa4370419b813227f40cd83ff2869365e33c942f01320194154909b279a4b22222c52b1fe505e62978445220a443c41b8179291511160be84452739365634080990569364e3bb92db0d9d2fce5f8861d17e52b0e312860b158536463378d8f8d3a1b726c6c02f2a79269e39489a69b17414482184f91dd1362613f90650155196e87f865b06b1168e2d187049b0f146c2738d868b4724c42d14d878a9615ea6c2c6ab1db135a60a086649acf14748fc42738ec21bc437d937302de05b428c850f1b5a09ca6b1c6412095357e0da818703d53566498807f29ba00d483f8581875e16024fcc24d13f1350e07d814296772cec0a14d1f87120eaa68ed0131f3617448134d1b8a32512268acf7b04ba3ee2678d449045d339633a866699c31c249764cdd8a364c9a66dc25d1d2133665fc8153072d28be5178efb04ba3c2266ac67f25b1333e0998e7a9993131c36b4cbf8132089a65dc09f00dd32e624e8a1299331c943a24c978b0a53e264ac469241d164634286cc8b1f163c2c84c8d80a65412643c675262a4c6a583d189160d31c623c8cbc95df52b41df4ae995d22bbc6728627190d2bbe30d860f18fd2ba65638ae90c1a2bba637cd1b1c16416a300c7010dfa1c0c300952f28d5318e1ff907a98bb4f2c4424c5ba1f640c24cec67d076a149c4ce4c498a8a53f43674c338b3208142e04c2f960a134c57f464d8c9a3f4249dc08112752d8ea618b6317551fbe21f87ee93d319f42e9446393d2118a526c64d2a9527a68cf808c91f741fc25248dd895a12ac7f348bf88de30ca240c705090211fc01a48918982134c56a485b887e1b2423247fb8b0606e42bd47579ace485c2e140f3a6ca03cc3af471b8e66229c43e866d0516194a350c71126110c9e19386a10b3623748c3869d11f51a8619388c904fe33bc42d86ab18b50c9e4648a4104fe453c6118a3f06ca1c6c6248cef0d061d5c45f87fb06aa0c443508241149e0c9c51646a1919209fc1aa831d063e312467786a1015619d47e69187002627a45268c2f11223f249df46a18d5e1a8462dc8dd230d31266a188c89847376c4644bdb809a08ca47dcd7d1191237652788c904fe1b0c47d906511b926f616d89bc91f7185451648dd948223240558cef08a21a0c527827f0cea461c47d8fcd112229345ed86cf1126225443488a91d7e0864152827517ce039c06683551b760d64795816d11b92f6e46480ab1f9a0b6c5e182a5009a086449a8f2b25ce2f6c20c949693d329044648ed90d56453c3418c23062e28fc8be88c10eee27a43108a2c93d329044f486ce98474b9c46448919192290413f918714ee1a0c51682eb0d9e224461190850d56453c8be9365147d308e5209187119230bc51682eb14ee1a0c2ca80851f9a293c611841917b63cac388866c985f09d42108244984709fc1158c7897b723249738cef0d0602ac13f835911bb0d84524831f02b63bdc818914f11ba291a5e3d07d0ccd2f0e13f92269763336c66e4b9d81063a525c9c07923b11f2e25587ca96db0fa46dc4b63978614fc5ce4b239976335258fc5330a5e31ba58ccc39210e45f2578d1c306852b961c288c8959340ac7d88f9e83fb07f44f04ab5887e3fa2557ce1b0005207603d82bb103929de13f8f3c94cb10c40e2842a94c310540024a5b86e2181252ad2b90dfe0352510c6451b81187e30f8f04943f134c8824a038d564aea4f5c9eb16fe18bc54f49ef8e22186439949af81ae26ba4f6c58d263d27ae30c8b1e937326e45cc49e985d628b2093c031003e049a4dac9b50c4a18bc61349b5955e2ad24d9c0550b7647ba0fcc1f913ad26be21c87ae9343278c52a8113172d0a369a5828c930338540a68e7c92f30b241628f848f631ec46248a770392287a4baca2113d6073c4da4967935e296c0e88a6492a7) (ReplayFast.packedGroup 6 0x4ae2420c967108252ec7398ac1167219dc38486071dc2048c99a86dd06fa1d3c3418b810a3a282c4754ee58cee30cc5988dc504593b8e2cc834316624f1436f4ee1967e19dca5686071dc20ec41dc8319067a1be42e091b726c93b8690e85bf17a21be419e4ed583de048c7208f1506de18644d54e738e5e2b042798bf38cee4a8259fc607047521064208b3e92cf1cbc5608bf31e3a396c02a85930e5a2ce438494ad0c0e0ed41d884e9025e517c18c824d090200d42ab8a0726ea553408581ef1ce63ccc7328eed135605d43178966998f02e406481f097e73c7472d80550b261cb430383b128be093411d822c97df1cac476d36511da2fc2591c72b0fd12bae3038d90958719ec6d786e495832bac2bd47e79646331a2bdc7e715861f9c2bd8ac095d72fcc575860726ca512c18b872d04762b2c4768bee9d9f188c31289bc9d9b02d405c855c9d5302d4a95420f862e512c9b2902f041d3a8638587049d2b1c2c23c87049d231c2c6d38b429d171a6c2cd8cef11912b2e337869b0db9131e56584c7159939ce8598b811415380e3a486e498bf13c4a5d902297b723b49b24aeb8e5a1cbc567c35101ef0c5c07b4abd85622f6c1594abb959e2aec3128c670982317a55dcabd09822aea185c30b0c5e2baa6c3c36121ce18bc5164aeb8c462baa6b4c6790db92b3e317862309ae2b3a65fc70f0a66435263ec7d7094931de1ff883c97eb504c22b94388d230c5c3484bf38e5e4d82347c68f068503de07b835697e30c5ca258bef9d860d0a5a2c24d16891ad622b8e3e8d671ad435980cc867f03ec19f4bed8a4e10aa53fc539098e23aa357ccbf00ca3ea47724027a6c21abc5be802714fe3a7400a8017097604d253fc021162631dc3578b7d004e29fc74e85290e1647e253fce9d114e29fc5bd884f165a19cc5ba932b0746436c5bc846b18f929fe2778134937b29fc1b18a308d5f2e0c5898b7d004231dc45686af0d0231fc2b346af96fa00845898c77115a1ddc4de8b7f04fe19d476c92710d061ab435792731fea104c16d83550bc20d624dec8ad0eee229c43486891d7e26f47fa4be389e24092146c34d2049009e5be8b13051a009a4b9c8a5210a3aec2968ecf25fd0a361468b5f17064654452908522fa1a0c1b2871512e64d2497c8b7f1db2159a589c021170d009e5f58bf317e200845fa870f17c60d7c5898bed004e19b25f6c6830d121a1c5f68ed917dd358e87d8eaa98cb1f7c299853f18c9066604c852b033131fe3438d9298fb14cc3cb419b8a56066a63bc733232a1c545fa4c6d8d5a1abc06646058c0a4aea124c2490ec239f485781bd25d6523a610c3171f1d21ee395941310f650e2592c69d0cde092491286fd0df235a41ab4a5b86061b8243dd2ef26c902fe592836314cd008605f910100411b5e26386d68af7186463e40bf970627440108c6d017e15ec43d8b7d0e461d84aa1832121f63a545bb8a9316f61324099862103963b84857851b267515ee0108c2118da14842738a5b1b0e358c1e194ad0af615443918c57019a07a42c140bf80423084636872316920d1488a9413017e0efa636c87b13a22df41468b851d2a00843858c6d066e14b43d68b7b0a4242b2636cc2114b618f4636872b28260c5c1878db3188931b65498b7f170a2d241a683811c5a3eaa622c84d0ebd21ee52d8a4290cf219c43d955a987f19cc95047cfa4261f3a610cb5f14b636825fcc6ab0fb20f4c9694b11816e429a55bc1b7028d296e01085290e1631da079c72b01e523667458ef902a639ca430c21f16f9210e2a886bb0ec51fa62a887608da31d84a55875e8cb727442678b768c9f31fc4fa84cf18cd162e294870b1b390db637f870314b501a614b8a7e80432dd42c594ad004243fc8188069107e550c39182490cb6193c383836d045e523c0de92ef1b560e146d687e909d62fe457e436da062550c39182490c9e19ec97581b91b5a215c368801f00aa0db241fc551073a30d462a465ba95a380c0ee92eb108501a65ba8021206214b487f86830cb601a441f84b316fa3a745bd8b831526169c52189d10ace188488f88610d02364a41fc65b004213ac6b140698cb601a42c5465b8b16008481890ff2a861c8c38394ad04e6154441f8c57019a07a41c28c891d0231b4355865b2936358a41fc58b004240c42a88273295a31141a290ff2a861c8c3838a0903ce30fc8c68e3f019a2c44073873f18424f548a08afd01fa51442419487062218045be8b8315262ddc5bf821f08d220fa010cb750b16008486b88d925e23a441c148d98b16008455b88d921ae52b47488381070643146d54e91869a2bc6395831726ca504c12393cb15e10e76181839c956f162c0108e9121ae236455b834c9d2352b41c083830c970c0c17d81e118aa192c0664ab784e61caca259413048e15440b848d9a1ae2adc46c82ff002a190c6c848d9a95a0e14a3b88d903ba3b3462a875e91b352b41c2947703ba315473e951b0df223649c64ab7a95a079c1c282fb156d0e766d58c550c950086010812f073939f6a448760873b162c0108e9100d3252c03486f70de20d543b787610ebe2e740f180911de20e741e04021804239f2744ce890ebd39f65be8e7d1d23191c9b08e909d3b290c74ac36315f93a4627781231486366c7334e819d6605c418f94869cfb148c6ce864726c2)) (q (ReplayFast.packedGroup 6 0x346e38a8731114e20e452089cf1daa2d846de8d1b16c917661e285d89b7307bc397834f1b3a309c2788f149b3b2a444e78d9580d62d7a61ec36114592ffe3578bff1879046e08e811b1c3530f63578b6b8e12252a3cdc23d16d51ae627990248d5f367486e8d9d187a365496e89db171e1ae45dc86af05521ada35cc0bf0e2a1cc445788630f361ae26cecc3d017e005c88087150e62229c434836120d24a945214d958ef62c6a639c3611359005e38a80bf0e62005c4534c3d817e1c5439888a710d231cc5b48d95187a2d826cac0bf0e2a1cc445388691b2a2da4a0b83a30cf645bc52089cf16ce1eb4296811917d931ce05f8b690e2a1cc445388691b2a21f42c38c729b2b2da49ee8d879522087c57d4cb786c228fa2c8c45b0b2132066cd8a4298fb1ca45aa4c79a8ea161c5318ffe802f21f405f94750b0e3ffc10c83a313fa005a25ac4b5028e40740db8e4098e74f7453cd41714c708641d189fc83a3298c0e88a7882d700a40b5454d8a32153252dc67914b5009e397802695d314ac6ce457b8af62ba242dc0e310b5096e38b825a8f8303443e041d781c2075a4fcc4c71b7122ce2cf89f8898f165c263449b88f622ca0c8c1910936048a55ac2c11569315e0638c56822f035c08b4c678c6e1b0212dc62104b5037e06f9508804b069c012402d835a00b2162c3fb26d9075e0d381d684070b141014c35a95a3f123f2c6190fc92cd63388b34986352b47154c2fa95a31e258dc0172a7127f66ca8b1b13f9309e1b0903914952c665208a531632295a602cbcd16a62f2458c8b6886db1bec1b64a1189c6132c5084beb825e40925edd19518fe22b245fc8bf1861066e1d1819a96331a1c58c454b8a960cda5e8c147036e0e0a59fc51d0d0210d404b8e2a961b30bc1b18a4509a6292a576cb5109a62d2a575c1cb0ae12b9e30e9186959f0aa493a47e7a5fa1f9a289c16d159e144c3818f8e959f05b428a4ac1853a0d520b5c031003631e46f6827902d60332300c6f70c010c2e388830a957728b44f5c36314f915360f0854c8f73112c3dc46df86c628b2185c7130e2a3012110c709285d02fe4f5830b044202fc36f85290e16042c39793c3267a009a110c30b0442042c36f80bf0e5e009c59f90e6936b0d3457740bf8dbe042c185872f017e009c110c607136902fe36f80bf16723a7205fc6df2a7602fc25d82210dbe3a7205fc6df017e005c5be40bf8dbe3b3c05f4aa9802a3a72533c68125411b7e36f86290c4618bc1858607136a2b9a4f4c729291e09cc3b0875f137b06f474049b58b263ba24b9c3fb07da404236fd10106170c2ca59433d961a0d8c529430b867a0c2c59c86df0c5e439a36fcd8715210cf659f830b1cb63c7402a86070cee46dc5e8835486171cbc9b089e90e5e4d8455d810b067a19ec18586df1902319c5f58b3f184e0d9445c852d0a7e31cc1b08cb714cd1b7e185862f15390c2e185833d137a042c3118625155219ec7f686070e6a22948428ac1136a2c6475d89730d06319435b82a90dbd2b0631190e6937b2cfc19ec9bd067a2df24dec6230c4a005c4de49e98c0e19e4a6a484183ce005219ec62f0c462a72085cac110821cac085833d0ce22bac56785aa937f03ec8e1433d821621043958ac10e1252b430389e9137e19fc60e822b18522b3c18c80351b4e16ac382877b0d4a16d477c80fb094a3374290833c937f2104560872b137e16ac4f486070b2644a45ed945e959f164c57649bf93d22b04085944f15822104395810b0cee2f3c3038bd1159e45bc19ec84115824ad44df810b0c0e19dc614872b0e5e13c4a5d8c3506a207bc739833c986b19dc78386a7256a1caca0990c71d59125e24b9448959f146c74a85b518f92b16a2192910eb9131e1d8943285a34f2c168410b9e02042c2d5424d979e44a411684830415042e4f488410e562b04384872f295a164c08583c318d22c8c3b0854b019a09342638acf0f47322461a44c7979e44a42418b42849b2104395875f0d5631a456089e9003a08ac9f4410b958227a478088410e5e131c79284ed0b261cac38494ad0c0e19f4a198f09076209345a18319045a00d42408ac502162fd4a099099215a0f4c857842708e61e8c5214f2595822104303822b00aa20ac63492e326c93c4e0268051033927a678089e90b553c262c9945d071e517a783c6070db93c1635386dc9e03210456092b513d53bee3958c450ebe0b641a14ef98e560d0a779c6a928713b861d98ee09dd30ed4a194ee58cfe0dd2771c31728f932165848363002a293a576d4ad0c0e30a42df945f049a3b82562c1011425224606380b506110b4616882528b57224439785ab158a186464248918c5e18a430b8aec898f32843158891098d210642094b293d32b0430389e89dc3164c1dd8e909dab19dc29093248a9b15342bf4c7d8c0e30a438494ad0b7e1bfc37c8c7c90832b0447088408d4b094c59893b885a30b44158424f8e5a1a9412785fc943b26c40e481cf143939ce72080fb023e01447394eada95a181c76a8ead00aa0c6477283429dab19dc3808ee2893f127c3a74e73a95a181c2e285c112cf0eec70d4841a97639cc4b3872f15822ce433b884106a2181c5608ee11da9390672081551e2926fe4df86190c5e27da4dfc9bb0c2e26fa420c607158219dc7398ee10d2e2102770c3b5268e) (q (ReplayFast.packedGroup 6 0x3b2c5ce4e3b8d0638ea7bac4f1193d31763958c5d26c93dbe24891a303f13b8e453887d20aa453c7718fda82371bfc08d81fe86734d94a2593cb0671281ea0985770709211ea1c94131842206a3abca070ead0ce681783388aff1484423857e9ecf1cac1df4f638df21ca432292cc9ebf116c65f49198ce224627a8c6871c8b0d347224f4b86c62be27a3cb0306c629227a2c1e904613d061c290c525e236b226dcf3709b64d8a79fc5670d061a143af872919093cde4e183631359137674e84dd1e6b292c794c3631609118e06b84628157105405542f184fe0bc2792c551019932c620a82e11962299278bd3cb06a92f9e5f391b29e0f524c1aa4f0189ae468a77cc6071b8202fa777c4c928413b9623880209dab1aac79e4ecb816a52626f0c2a12319181634e87290b3618126e9c40f01990a6e172829a90cf219c9ee4d9787621382536c38d271e22d24a6c67b129929ae33793cc8e431c84535846f14d9330e8e48de10a89305e30785871ba6365a538c147036e4baa390c46b08d229c22a5c54b180e1c7460b454b8e3e1c84661404d8a960132762c67104aa26ec6194eb785ca19b25b7cc7b0709210e06380c9108517561e285d484b32dbc12c4eaf89e604bc5c04305807a0c126fac14f1be938665578e188ccf08c4333464f8e5e283c3274ead8b0a175a706c4570bb932ce1d188e6995b19cc8464caba6de0d5a23fc49d08fd145629186731c190e5e0a6839688ff049c689441982d2147c23f84190a2917562c285d50b534d542d44487995a32ac2434cb1816e02e435f4cad996632b46584ea788b64342665c67303e9279e50e89e6998b46946654b5788264a1a595cb570a21254e78b814f1d5d0ba659582e912a614bc6624e738cee170a641cc8307f93806323936117d5193632694009bd316ec3214beb89e62faa4e2c9c51bd1320e64183bc93f7026c2e78260930326040aa814f1c010ff673983fd13f53a0699f94431d7139ce4fd83f507f24122706c42b267e11c26f2c0310779376627184df15c5309675b8ec4951b3fac1f48fe493ff3b2c0a68e6493f738341f983f720d5030634d882501822fea4e2c3f907d237924ddd093078e3cf2161c9fb13ea27fc4dd89f705862712545c14d1d4d026e612809a919b3e6c0a98e9290e323344384a83aab247a40688dd895032a042e585cd20312a067ca85c91f4129fe5458a83150229fc5464e6b97f63cf43214e419f2a0fa47cc40138026199a715d0bb0bc63ae2706d04f07f641126decdbd04ba097c7a84dbd9f1a09947a04d959eea0fa47b74d1380a60ef266acf5707d23d6211ac5bb0469193612f8fc10c9a3f5a648c3eb1c19323e7d783e91f65320e1c784728bcf179c1b84c7b816e031c0f64811853a2042632c1ed018e0c223efcc650fbe2c7c63d4c259a263092637c0d903b111c62388c6e92e712ec1fa83eb1fc209947b348fb91f60fec1f9900a92bb25cc64141db83b625748fa4c83a0420fa480b4995a1f61d82438c995200d20de438883698f320e48e34c3d82260e9c7779418984b39ac6484bfd85a61aea4cac3e3202507361d381cd1b9523ee81083f72009187e30f8fdd1855026e6418c8e809b265421983b50a4e19f45fe8435009a23eca03809b0172106c86f4c058a464dc444f87fb22d9283e27184cb141d2ffe434887d282e544410b4b6f85b21d7a2b8c4d30ae1066e88291a3021e066a57dc08300fe0ad253cc58d0d1a4c7a531c67f253d102e33f840a929b49dc6d792e9019922fe970821725ae0b1ca5745d98b1a1762357c94d117d152e1da8cdc89c319f409644758a5e1e5a00bc567002e11d44e64017802e11d42718b4888eb138423a84b5139d138600b84e30cb511d627084751b71138600b84e321ce11d600b8475184a1c5438584e10a963b944ed454b817e1ccc453887d0b0e233c531909489c3529c4ec4475802e138426d847489c3005c2a5870b0cfe0dd4270949e8a97005c294870b09c64f0c0134017802e159a208c67d0762104200bc54b002e535c5a3454b8a961abc00b8cb68d5f29e4357867f0e12152c00b8375151e2d445ac952108b62d2253ccb390d5f005c05f8b530e6e229c43e88690b0e29e4484454b968e005e2a580171b71152e00b854b187a0d840358a428a97365454841c98392074225ac35f138501964ec845b13a1005e25a872f069e01942a586af002e0c1c57d82eb1fa62c6639784ee95f7005ca5f46af896a005ca5c454b80ca12d4397834f002e0c1c5b78a910e5e2bec17284ef1fa5005e00b87090cfe0dd400b82211261019603288e3002d019600b8cd51261005e00b8db9017e005c25a80650e2a1cc42a588ad0eee21dc397834f187a0bac2a283610d9e293c58c8a470d06507409990fb0c8e3aba2a5c6af1521019600b84b5230d005e00b8bff096a02fc38a8731115a21dc63c8a9d0a8a2c6c6028bc50d02026403283c30a964b2263cc017096a2f225ffcbff18f236e663989ce98f302fc25a8bff1b721cbc1a781ef184e31e26dcc1ef0e5e0d3c5208b67039631e63238f1697ff12d463c802700d602fc5ff4c79817e1c5439888a710fa02fc4988c7913b52ffe38a8731114e21f405f893118f22a72357c06b004d12d65ff86af017e12d268dd0b9023112d66dc872f069e346c76a8c7306c21cbc27784b5148d) (ReplayFast.packedGroup 6 0x1b3c16d92e70bc20d620fdc8c90d061a2476c8fda82fb011c65b8b468223011c00b8111195e0444023817d03f63fb439988a5210a453c00b821b1fae005c1528b648437005c7eb8b6683f7011c00b8feb022105f602380170222148c13f83f12785044602388c880930a146174047808e188c30385a5009208ec01340499d9e011e023868125420122059c45b15d5011e0888049008e1924059872f24fa523c0ad94cf0e66233c45383a3109e3dd479a8b6d234e3d1a088c0490a4e1c2c856811100921c2c0238649220227a4139948f0616210c1998c711966233a088c0b324f901260248681043a05f402381110e2a086c39981fb115a2e546c986850d063a5c5c8421b8e2a215c10c93dd10da22b4596873083f71a0439988a7115a20e4427840d03f6086c11186830ebe1d8c37e86f10a5a0d5c3a78df102b614740c0939d26ae2e6a111c733114e21f445685871b26194c1378355062232545d2421b977e364c34186850ebe1ca45dd41fb8e6622b43bb8a4b14a6364c0fd8685149d04463408aed0e6e22b42068b591b261a0c3428c7d0ebd01269b1804702fa088c7a58715043a161c3248373212a1ccc4678049114e22b47948b0d074a21a441c887d10ee1ddc088833d1e7e07ec36686cf0ca64b9422e8cc30fc104461b1891b21ae29f49728fd3043608f49ab81791226044453688be8447011c51f8a3d1e3228b210ec0b3008e2e647f69247170d05f602380b3299e05f45cc831f172a1ccc45693630d020b549f68d9282fb02cc02394cf02fa08741118273295a0c5416a876118ae15442a78fc6863f52b46ef86f10ec220fc3af431586c63d1c78789c2844702cc291872f24fa1a043a781231372137210ec58714ae29141398a49148e130464a87310622229c1aa8357135a21f4137815b0ca64fdc515417da99e28fc5a58b4d09821cc44538c791399011e0238681254205f20fdc3370e5214b43af8df10d06070c74386ce82fb011c2b38caf0166295c7f68b991fd62edc78789e4808f011c61f8a50808f088c2b38047147a2bfc58284d30e6e1e4445383a31072436c5818a1f02fa3f12023c223161a02cc0fd82230ace49f43398737114e22b44348839109e1ddc1b18f35067a4d8c47c8a3f26561c541d190db149211ac50f850107fe280c9728585126a38dc44e821d052a0c5436980471052552a111c0b30ace49f429191f90de21bdc339835706aa0c3c3b0875f1f1619840f490b10856088c1c241fb816607ec2b38b2524f907ee9f780b30ace533c0fd831f176e107c5cc8731114e20e44dc9104863f377c37a93ef063e15344558f451cf507ee0fd864b14d507ee2f885230d3a29ac630854f14b60bec06640b383f6299c8ca88ad03f602cc453886927ba103426d870f119e01243408c7f051222bc431887d109e20e42d78bbf172a3f9c1d2851d172a134c4f081fd0f5a122c296846708da2d0c28745afa32a02cc0fd85230d021d3c4568c7f081a1cbc7f044dd869a340226dc0b3232a07ec456868118fe294c206c68107bb0bfc6e7868321e902ce059856683f73f348ca88a5210a22b43bb88a710fa21a438783dd081a161c9ee833d0d0e22c4a899349243e1b3407181b303f610f4462440d816629421eec0b31f9a465445388690e1e159c2c393dd101a2a8c38786870e350c7e2a693ef0a4619e452d86e114ca10346d540b3981e13747f284db0ce6465445290850e1e16940138f010a4e4f841ee80b30a661ff47f440b38e1646544538869016609fc10c85a10b5e0e8c97387030dfa0c7c3eb88e687bb4654456877717662eac1ee845b175e1b347ffc6831db13c068ca88a710721cbc780812f1ffe50347af8b8c981f13747f284db0ce60bfc9508c0e9f630d3409d4c0fa32a229484288a710721cbc0978fff1f62303c5bd83a717193ffe5bc940d171513767f284db1e8e3f3426e4e3ba53a38eca0444dd867a169401384dd1ebe3cd27e6c5a522023f327fdcf2903024cba7f5c4151b11136e33992a10a4647e437b92e709b53fa65d982a5177d3f9e5298bb3172a2efc2698fe3943e3f8c9e94fe59ace1bd43798b1c9fc705d49974fe1869a048c0fe8d009e032ecc7808b94963b0b84988868316393c061d38f009e8b07847a24fd786e60c9e1b0832696870ffc45f497d8b362d0a302c66f17f6424c30243dda32a22b43bb88770b0a03e4a3083dd12f93f4e54b8b011c6e2e825b6cb0106c6291a2fcc60f0bf12d5e12f8b6c8b4316845ab458188f616023d1c0b10f4535660258d588f730b343dc402b81c200aa7e8c015067928761b98a1c90f721eca254b6d88762db20fcc17303f1178604085e080b34e5402c47cf8a361f3c9964fcd89b62c1a7a0cb9d26c921365fa941328721cac6ed944726ca0c5ca258c2104f23acc6448f41109a0adc3a4896117e13f1e3d180cc995f09fc6d98cae90af22647e388569f931cbc3214fc784f24bac9788dad0d4e43d27e2cb05160221545814fc19b561b827d9d493185d32562608c949bc34b646f093649f63461494e42a5a53a1a0c6be40b3854a0b6c13f9195115a1ddc3878bbf0cda02cc3448bba89b7465445384db26c6503474e4fab869a0e027d4c34d1c013e961b18cf29f4734d412e8d449f1b33cc1b187cc882f105c08c4f899b560e023bcc4d70ef13e0e1a88c5c9efb)))) (q (q (ReplayFast.packedGroup 6 0xdae0858d650de61bd433993650506512c1b9832106d20dac0d981a50ea22c746c08d23205e11540f181c08587015c6ed81370bba1c2457a863f045e34d40fac1f51549015e12393650506376ca2580570bba1d2495d8b2b0d5a0b0a02bd36505060c5c4958ddb2896015c595845d019907d66758b0e80af4d94967865d0862091c6ed80b9016a4d94446944b0e9e1c2c384822f00ae05c4599855d03d222fc1c2829f03e9015e0b2947703c60a7c0ce81251426015a599c709045e1c2c05a8333166634dc6998d2b19f61d4c4dc4b338e121c2c3e6897d1f4a340a4bed06f179910c620a84310dea177612391f88863512c0b6872d062e166c12393650506143c382874925620b0e1618385053e10c2161c7491b5a10c2123c74b1ace1d2c1f3944b1bb62cac3a5874d062e24ac09b887b067240bc0b88333197a006c0188bcf12fa091c37c8b3306fa52542ee83db187e148c20e84ed0b860e544f482c29667512c6ed8b2b02e21d2c18b892b197a006c018897d1e2e2f3c09b8b330c7e3ce455d4b33a896376c595817100361d2c18b892b197a00c44be8bcf026e2882595c89124a92c663978d96961b0ffc3418eb90acd1eb6471944b26ca0594a7487ad050a09ec00a47ad8cfa386ca758e0a89ab1c1c57442f18cfe16541788244891b13543d642d98b2618dc392945f1c92032c16c83d3091927ee6e089fa960b1c8caa187610e0e19fc1598deb254e319a159caeb0cfe1d7c3b08b0317fa02dc16b83850566477c84f4b0395d63112576c3451ecd2baea158cae95cf0c5c78b8bf095b718ec33b8c1d0c761c9c3528bf0863b19bc13f82ff157a0c749734ad58c563ada566c0bf2a252b2e6ca83f91ed92b161e18b2318d20332557c36313852aae5a88b4b169a09dc4e64a6d81b201ca50ecd8716d1052e70e814b1d0926c64d88a1d0396311a0e8d237166507260e881cb0392312a527c637259928f6088801692273334606823d15b51f9e48987e7198111a62958cf08157147433980ab196109de25e853908d209da0bec59504fe32d40be4a1f817e1cca29ac5370a6a23d2501c8a7114a213c8428e3a8f57178c9d04537887242a2223c7ab103212c42238e5f0a6d27de01f806f26b2036478149f59b1a082a489c7e7198923767f788dd1d4612a474f48d39226234c132825f1cfd10be0dc903082a7055c21781531bed27a66a48b8087370e6c562496789861324566491391a612b466d8e82918b032c8fb430d83e6031c18648bf80363792441caab02662b52186c0e906191e4e44187929157383c0a68e7881f327dc07c89f48e771cec71a433f841a047c18c833e913b49949d0875c910b0ed490e433b8df60cea436caa111f5215e0fe89b90d120dba421cc2d187631346298c4309ba316241fcb3121fd05860b083829043307401a822b13f108a633f85990452170a3f1c6ff1cba369a3f0c51d26751eb6997910922091e760918e6720c23eec4dc8e1706dd1e5e00a927c8b5f268409185ae8f230e8c3cb44e1876a13823bec2931f851c6e2ca82e08def14e4376432b86562a842df46ed8ada4d446f746dbaa0220aa35cc6890f39046e4b3811a84a7094c6c685fa8d6b0ec41dc83188c971b6c31f457b8c0e15ec3968bfb0c962092333d0d718b90ce619c872d0d21192e85d94528c4b000c55782971c651836a2b89c28c1708343f145d5805e006c0188e9109d516bea0982e91cc907fe106849a823b14a408e8c8d03fd168e7618b2a86771c0c19d44bf8c1a12fa2a6c60d0ba912fe23484bf20a514061ff920c89bb134438b83c50a7243ca26dc72b1109122ea2684a088db19e433382310506374c33240a1a6220b84050902d1d5206f45ce40f78e5603da209c77d26f90ef67f88566854b020c03f82b2801f044400b80470a560a94007809917860aa49e1400f854a044400b800f0c0e182c3128acb153d003e08880170ce6011c39785a5001e0d2411783750dee1bb465583551a1e424c69e8d5706460ebe8ce8a8e801f04443978047002e0a9433985a506920ebc321869b0fb2003c59691a908d9003e412840f0d361f645fd82851f4e424ca56852b0092003c70584f30ed6323402983bd26de2084074893a875f1cbc0888349008e005ca568049083e1ae2024c6732352012433983af08262802236d4ad00910ef61de8d1323d50a96152841f02221694236872f069e005c013864712ba23ec85d83af15425144002446d8e5e04441a78b190e5e1694323934b20491176636800c88ab38343324443882600d210ec6730a56468410e440d87461e421d2c52b0ce64bcc577431f8ce6103c50043159b4e168a088c111054b1c2c574804684eb14ac34092c325e642b437b82238ede0c3c3b086b50ebd086e22984550ec507ee2798c82822304440fd872f0b4a0d3409d8e00822304440fd8015008d044639781fb0436044210ec415164d086e33980470e5e438c92f821b03ba078c1a6823127f63e2210dc52b26821bdc7d583570606058c33990e324be08c49fd8e7a83f7011c3978588806700cc99441118b4a3ea2024c0491c15011e08881fb008e2b9a0fdc047002e3a2c088860b008e3f6a088c047002e04444648d8503f6110c7ed41fb84fe09d404b817d8b4230ba088c047002e04440be914f0e2a1ccc45687771192461c13f85a103f6) (q (ReplayFast.packedGroup 6 0x175405a86c5113513467cc843d0baa02d434a8831105e1e0c3c686a51f0e039c0748dc91dfe3884268889a8d8b350c22646a5857e3e42312c8bb112d00967cc8f9d087a18946e480e50d2a3bfc7cc843d0baa033c416802517261a9422646958baa3e64067845e804b20c44168783004a000403746259f323e7421e85d5019e01dc34a8e930362189234acf991f3a10f406786950d832e4c352cec31dad1a562ea8f99019e47f2316d0bb1f2d189643291fc8bc338a42eec5bf1f2d175672080b90baa4b2c7c945d587e63e622e1d23b1dad16fe0b981771dae03f446845b5a7a2010c144828f1e761efc7c2455d9dfe02d42ae45af889a05544df8e288b43226c2aec44d02aa11b2268c44d08db350c71442fd9dae3b0c74942f79c4238a215aceff089a05548a48e2884c330cca7940db905a1f0c06d856b03b20bac4c3413f8876037422f883122e21e0c09f42259a161d3a04cc099285907262e7902a830705a4643416b843a0052001c23b11c619fc110810f133a10742638939104230740fe80030b2605aca28847309e61754360416ba33605ac34389b90e5231a4a1c947a82d71074275816b017e52144d0416ba0e20fe483b4003821e2674110867f11c6000c2df86f90e0207f48cd836f0d0a05ac96f85ce82d71be4983818280070884087899d0cfe1c243a7851d11c6131c49c8821000608ac2da842702d5060e09784f3134216ac83b416b927205ac0c1829d185d060e9f3826f03061c8c3958faa8307466c0fe836f29a22204460870d0d0a26e43aa8381070a43142bd83db0e7a11cc3ef416b9be622dc38240038cfe307411087091b824b342e9921d110a1be41d1800306de466c3a788e30aba0b4428e8427056a09bc13c816b05fe31140fe85cf10ae5344130887f152a20ec6408f6f09a22a6a0b5c8e30442221400192cd0df213ac2d3874106a2268477c9024800719fc2e98c1d00061a9411d8221110a048c96686f90512169447181ef044a26ac590930706a1000e110888502464b3437c921d0cfe174c6e08c1d05121c242d281c90e9e238c57d855d05a2147421389f905fa0bdc0018c450b4211b40b58225030628c451a85af1ba905ae862816a88db2bdc5688a3913822b842368ad88b4337042e785a5164209844fd837d044a1684316861b176228a40e58a7a8b43389412e8e2e839308844428123259a1c0490e867f0ba6370414487090b4a3c5c471855d11461684462822517fa26ac3d881c90d0a09822d7ca310c2628da0e4c1c912e9168609181ef06de08944d889e6844b381c7078e091c2a0fec112457b83fa26841b786a1233515763a78427056d141e22d920c891f11aca9b448da5ce09fc6be8d891b66168437e835908a21d8485085e0802719d4973827f0e02004a236c1cb0919115600a92eb03164f0a225d1f90acd10c638f8717183d10765218d9b16e9105e4698dbc881f133488b410d8dfe1c04086439f95420f5c018814518490e5e26184bd13b10dae3888c971b750ce61cb86251c310b2600e918e8587324464741bb8d8a11820b6c4f50aad052e07c8014802313cc00840f9a8964d9414183171256376c1b980570d8619bc1a081c101f20ffc33082c306d6103c37083031b5624ec0b681bb0672042c88085f102964e644be91951152123c7a3414b824608bc190839f05923bd40a58f36873f34dc77e8e8f1c4e1d3c45084231b8d0ce602b836b26ca512c33780f90cc21b8418b892b1b5605b41a0840f0586376c0e0822f0d8604dc1b981f506720b247c0839f22de0ba21cfc1231342389a19ccd2b1eaa0df46ef833885931924190839f0591103e4958f8f1f810e7e166844b23ca1d4c5de42c9859a19241908d330e9e141c8178e8d035e0da44038809059210fc7bb42c9859a0c5c34982c90b8e4cfa1b5c40f01f10b0e9b280f900ae0a0c18b892b2896058c20782c286733bd47b28f610ad22f02164c2cd0d2a1a4c3a985c71ee23c5c2e88f42858739ec123c1e3019903e602b83171256512c07c8163048e1a7c1188dab28ed091e02b80f90cde438c33240f9862e015c4128f17289603e437986f90686359c81740f9a6ca0c5c02b866f050624aca2586650d3e03e40b68dab070a36b476340f980ae20940e08137048e015c34f93650506512c49d83850db20c5c4958231037a3c5c81783430de2070409b8ddf058644041d1855b024604bc27685af13d211cc07c42c3862e3c5c02b869f03820d0409b9101025e13b42d783fd0af60f643ef879c848f20941818643246d070602b83410cde4d941418285062e24ac6ed944b026e1654a248b39038220943328b351e2e1a0c34f86d9070a06d47a28dad048e170c2ad851d0aba534c2788dbd14fe2fdc3ef8acb138a0a5c5464247a25208b45e7805100aa510c0b88cdd09e60e5474e41c180ae4d94330944b14b60c5c4958247037a015ca248ddb073e4d9433081c10cde107478e8e810dc24404091841d2896141c817813706fa17c42798eaf072a2742123c59508d9070602b94490b2a4d941418285062e24ac6ed944b07020e0c18181b5031608c47c4939f0382105c19c4057848e3384161810b00ae091c6ed81370c7e08bc1648d3523f10b266ed822f026e015c31f824723f20b0c085831700ae3c5c19086f11aca35141a182c906d620043ea8fa32589) (ReplayFast.packedGroup 6 0x3bfc2d094fa80bf00041a98f851f2225e40118f9d03660a3c7cc80231f3a10f406780390f5d013e0828ed2804b3e640118f9d087a033c07380e51f0e3bfc0128f9106f20afc0eb86c10f8500967cc80231f3a039477f856901ce3e1c2ea80cf01723a4c22683d10f8a1f0c3e48783088e20d44fb805f1f2a216c7c9855b0bc63e82011c5d51f32009477f80df00463e4c08b89f7007e1e043c6804f17ae074c6e480e71f0e0de47c8404f809e37240128eff01b63b5c0ba8e290096000407f8141023d036e0118f930baa009408b89f70efe203c0a080011f3202d408481711dee036a027c0231f261754012811713ee1dfc40781411dfe00047cc80b502ee013c76b8f97021205c427a88f4828305cc0118f931f32045c78580911b91037e0d28f90809f05fc1bf4023804a3bfc0a08e930346045c0008f99019e4a9c7ca843b046a039c0278f8702b21e0c40e8f850426037c03e80791f2e3b5c084802281bf037c7c8415980023e64182805f04124de206fc0251dfe4a9c7ca823501ce3e1c7cc843b02823a4c0d181170baa0de406f877f0f860c1402f8c6f0b76158c0108ea88283000408291c2822f1574012c0010e021bf405a8d3d004a3e4c08b8b3b1d2623340a6857723c638a208bc0251f2602c405c80b71b6a3e1c05a8dad1b92175444d87810f1a00e400086fd0e06033c0588d3d27a2010c045828900c23cec0b98ed700aa49040bd8df30766049c7144025816202e405b8db51f0e02d46d68dc900021bf438185d51f32033c69e80251dae045c78593d102f60a2414b8e291e7603fc02887d724820e1c2d28e98822f009476b80b5016e02e46d68dc9016236d47c380010e021bf43818d3d16763a4c466814d035215dc7148ecb01fe3e4415f811705120a5c79d87d7219a106400a41179f32175403b8ab51f42000437e80b50e0234f459d8e930072223c08b89af0f1e3e547cb8783267e178c3124025816a02dc05c8dad1b923e640588db51f0e00042ea8061111e4f443c58025101e15dc765814101b713d406d4025804a2332030c0010e021bf43818d3d051e018206dc8f51f2d01869fe8f8480bf175444d8a6d1b92039c5594025862e4dba000cf9900be3e5421d80251b9206ec7cd80e51dfe05640738f870baa01842a38a6d00023e440ac81a501be036a030cf99004a37240dd8f9b01ca3bfc0ac856b01ce3e1c06787850f8e01847c843c98f1220d429b862c804b06ec7cd80b508da100c7c980b10172009405b83c91dfe36d47c381bb1f3617547cc889b27a21dfc3c48289052e0a3c40788351e763e148e592e31f421924330954b1f2d100e05880b9004a02dc1e48eff1b6a3e1c0dd8f9b0baa3e64268889b27a21e241448297051e20d479d8f85239601544b892e31f4216ec33084030a1310e47cb44d183763e6c05a846d919a055c23644659a7a1d3a1e4c03903763e6c01285d51f3215ac2a387810f121e3441a85d51f32033c05a8e210116117c71484390bb90dfe2df8e2886670ccc76b41bb837637247cc805f1f2a10ec01285d5017202dc05882351dfe36d47c38403079a0f241bf8f928793086405880b9016e3bfc6da8f871f3210ec201860700721754067838908ca1e3c3ca9171102a20d410883c9075a237c230871d1d5a4d5475f4465816202e405b8db50aee00e4067808b02e60e040f743cd9f0e3cec18291ab00850dfe2dd80211e3508d66e480391f3210ec2ea80cf0b421e3c414883108be158c76584f5019e02d4710808b116a17820ddc05f1f2a00942ea8f99019e039c0728f8703760f347c9804f06fe0c14037890700763e7c714849d012608d21bfc77f00be039477f80e71f0e3e647ca843b0baa3e441bc80df06fe25ba1e6c0e51dfe039c7c38f991f2a10ec2ea80cf017202dc01f92b300de171c3bf87890f06203c41a83cd0d861b247d086bb1f2219240d294fb2a963e143308f96879b3e640728eff01ce3e1c21d85d5019e3fe42328f970ac6050476b807909a106ee2d78efe80bf00942ea8f99017234f49538f93079a3e7c0dd8dc901ce2acc7c392bd0d961e1c02f88791f2e4cfc2e386310c660bde085800e837734f405c8025079a3e7c95385d51f32033c29d8f8701d20bdc0dd8fa10a124cfca9a8f970eb63fe436190a0837710fc0dd4509810e009469e85ed0a1210b217bceff106220bc3c1878d0d2a0bda284c50923f6332c765453b804a3e6469e80b9079a3e7c2ea82db0d9649941b88b830be61b8a1e6c5e724c900967cc80b9016a02dc69e8f9d087a00942b48eff1b5a03a46e48f87079a3e5420187ab07b20db485f44038baa3e640678f9f0c4a1b2c9c243cd9f3a100c7cb80b5016e02e47cc85691dfe36b46e4807701d23e1c21e85d5079a0a2414b828f1e763e143df92e31f42192416086c9156a377429e924b10650f3605a80b701723e642b48eff1b5a372401c80e91f0e10f42ea80cf111e1e3c3ca91710f0620d43128897060a118436182dd0f5e14ec10883cd1f26171c2dd864088073e642b48eff01d23e1c05a80b7017236b46e4843d0baa0e34362888f0f1e1e2c8b8880f1eb614bc20146c59f32175406780b705120a5c1478f3b1f0a4b8c32484051052203c3c1882d112e0b9423045a18386175405a87830b410c1655f83051e75134606f8f90804b3e7426880248d2b))) (q (ReplayFast.packedGroup 6 0x42ec93483d716ee3e5c22993751f3a145c01084f918ea14e429a405f805200ae69e823e805300ac7c9802901924b2c02f8e9300463bfc01481b91f3a3e54016ce4109622dda014c05f119a00ac7c9802900be3a4c6e480231dfe00040a68e2900a601840f581f31abe05cc2bb8ed71f3a03d40168f97072237b2030c02b1f26017c749814d1c5212740298061262604a2030c02900463bfc02f8e931a7a00040158f93029a38a47c881af1b92035c0f68173030e4d9c76b80f500c23e7421e802d1f963e5c7c2865d05420052030c0d700ee00049538f9508763f2c7c28b9d1f420b343e8938a80bf008c022ceff036e1a62014c0231dfe00a47cd88cd02ae3274714402980563e4c0118eff1a7a011474981b700520fec7208f9f071e013c1eb8147067642fa014c02902e6372401c8f8700be3cec55f921b23564ea202fc02902e637240158f9300723e1c06b805500c218943c0878d0f82017c044406180aa16ec1178fd92809011601481731b9200ac7c980391f0e035c0118eff029a38a402981871dae06a40228f9f15660fec9d487810f1a486c3e080891e76017e7c28289236d011624e8dc9007201847ca8e4100be10ec361804480c33e1c03b823713663e8479d8abf1801017e6e48f951c82017c2af86410722171c1c98f9680bf3e1c6e485bb0b6e3cec55f82b700d100a60158f931f0e372402f86c30d921b2c7d08f9f046e3e54720806100523a4c0a68e2908fe16ec1e6402980463bfc00081b703da018c714841d0d62051c76986470c8a00bc0148ee080c703ec65c405f80563e4c02f80619f3623340ab90c91c51017e02f8f9f000200ac7c980231dfe34f4030806b157e2e0c2dd847f1c52053474981b703da15e49e1822e80c3008c77f8001245e3e7421e805f1f3e00ac7c98f871b92035c03b80611c8208dc7d082c100c6158c3b881ad03620bf2031c1ed03de067c1b987ee80c300e406b93852751017e0008f871b92035c0118eff0c0e28141fd862517061e24371883500be48bc7ce843d08c1017ea568607119a1d1c0db8ac7046202fa022c0d7296e022a015c3f31b9200aca5680231dfe009406b80771a7a3e44022828924c61e543c68835215211842b186c3061a017c902819f036e1e6474988cd12f205341508e2903221d3a02fc0231dfe0a24931878b1f22009469e81dd1912017c4bc82cd05423e843a79367188211440c58e291f3a3e5c6fe8ed680bf3e4406b807710ca06bc0d58e931dae040c0a4404580463bfc7c8802501ae01dc000804502e62f5c3c58795106a1184361830905720b3c43281af03563a4c76b936526dd01160118eff1f22009406b80770002415c022882f105a20d4413878d17ae017c030830905720b3c169886500c63e147d081af03563e745268e931dae3d347cb406183c2009406b80771a7a36ac0308fa1059a219403181af03563e747498ed70a9240ba030cc41079e15e49b8405f80463bfc69e8f9100ee4814982819f036e224476b87a1119a05ec1668e291f4206441e74045a15211842b186c318c900ae6e48f87008a20547c38dc9005601163c788291062223c02188df05120a3c79d8fa11f0a081c3df82d7050e3e5c324954a80573e1c022807700463bfc8b88783112e189495e8abf04ca00ac714805100be01847ca8c9d1d26023455a87ab1f4102360988b7680c338a40118eff071210ec1e58d1f04220eb438e84850b0a048464e9353030e3a4c4398ed703522ad4756405f9c5200c407680fb01fa3a4c76b81a9156a3e844798f95071210ec1e58211075a1c742c785a91d5900ae0118eff1a7a0534749802b1f2a013c7698031020e42fc1eb402b87120eb42d28de71da5009621f843d1f4231047ce402380460d5c0e18ec30899008e0e181551c52113418b901c800302c405a80010dfa018477f805f1b9200940b9802302aa0ad4714804b067d008e02f8dc901ce3e1c0118f9d00c23bfc7cc85d5019e00ac0468f848057069c2b4843d00f60aec488881d00561f1c3c181d905d629b2046c05f1b92039c7c380231f3a018477f81a71f3215a421e80010e021bf438180cf1a7a4ff476b8f9100f20de4897402580be00946e4405f80463e740308eff1f3215a421e85d5019e117c417878d2716023471480611dfe017c05a817302ee0cca046cf9900463e740308eff0ad210f42ea80cf008205fc189808a80c3008c7ce80b9016a02dc6d680e91b923e1c06d8e2901fe1eec04680611dae06b40bd80f102b9023607f878f016a02dc05c8dad1b9200e4067808c81ff036c71480b5016e02e46d68dc9000217543c1889b029a013c74940db816a02dc05c8dad1b9200e4074805f00463e7400086fd0e0617547cc80b11a7a03fc1978ed7035a036c08282090fae0e1c0848ab3046608b42d285bb05123e4c93188170759042605a80b7017236b46e48077007203a47c38f9900463e7421e85d50d4a2a0a082c0b5016e02e46d68dc9007203a47c385d5019e2afc79d8897052e1e043c6808c81b703a47c380b5016e02e46d68dc90baa3e640288053157e3cec7c98897052e46ac931405f804600043818c931f32008c7ce843d000202d47c88353062e06cc7c2805f1b92039c0728f871dfe24442b483790f8e0ad4637405f80023e441a98f8500463e740d98f99087a033c02f8f8701d2) (q (ReplayFast.packedGroup 6 0x3742e380071c5200ec0208f9700fa3e4416687b90d86525414f828912423722014c02d1f3200e40228237071e0f4c5bb845307f23e6c27891b109d6010441e8028805b00b401c40459f323e7c1fd8b76807300ac000804480573a4c7ca80411f2e001c714801b007600e4720802b1eb500e67498f95096212b47ce8f9b1c82000477f85770372001c714803b00823e5c7ca838d0882006c7cc80dd00de1dfc3c48819101e20d488c88b5080a118434284f52a3a3e82015c81f104643043c48cbb1745000601c8dc9000200ac7c9400180023e642b480411f2e006c012400180023e6c0208f97000e38a400d8f99007203842b58dc9007600941fc85471f261e2441a806080033e740298e410036001c7148f9d007603640378789106a1dfc3db80531f2a3e6401c8dc900d23a4c0d18001037a170a034cf9d007237247cc80531f2a006c0038e2900760364037877f0f1220d40df80df000301fc0208f9708820e3440c83cb00fa000443282b9019a115c7d0868b08c100e600380391c51017e409882711ea0eb427a85a50042155a029c45307a6001c24d805280b313d420d404180823724212842308c900e60bf80388083001c71481850073001c71480391f32035c0038e290082006c9c5878f0f4e0452029c02d09d500e607780f105f900b67cc802d071e42ec7cb83d308a63e7403e94511f422a842e380dd007200fe3dc8f90807300b47cc838f28a23e841e980cb000234f436186c91f0e00e429181c70fb500e6214908c805b3e4c2b180891f3100969ac91db0a6d001e016803900a6001c74980fb1f3200fc0128068807f148464e8582800f3e6401f80591f2a001c7c98d3d011610fc7978fa0807f001c7c980531f360fd402f8ed700e63bfc0038f9300a63e6c01c802d0ac6006c01f87850f8e034c9188dc880e7001c7c98053007200b40008d3d00e63e740dc85751f3200940458dc9087e4f8c7d082af173a31ac2458d5880e7017c76b80531f3600b42b1801b09561f2c3da90c110961e1427284850072006c44d8069a9ba372202fc00700a600e402f832f193e048a02fc05f1f3a014c7cd84ab000e3e4c01c802d0ac6006c77f803f0f0a212427284850245017e0038053007200b4759934d024500fe01f854680b33e640038f930876022a003cf99000e3e540298f9b00360f9402f88310f0601647cb84211136372202fc0071f2a014c7cd83e5087600b42b180dd08bd01660298f9b07ca45c402f8f5a800f3e640038dc900b2009600d80531f360fe444d8789106a1e143e387810f1a034401c802d0ac6117c21e843f08723e747d08f971dee02142da8ed71f0e034c0128efe800f014c7cd8039003600049f184211f323e5c21c80dd07f20234418882f0f06209c8c8806f00e63cec00391770546101455982370c9901661c780531f36006c07680fb01fa3a4c76b81a900b2372403481390f6a20d4046cf9900a63e6c016856301ba0fe40304059871e03ec74980fd1dae06a407680531f36006c034813921821e1444d83f91f31014e0168059011a027c7c98053093a47bc291867d0fb5027e7cc8059011610e4316408d805a000401c852327c60164046849d0cd5023601c812280b300b42b1801b1f2a3e64720843b01ba022c7c9813f08be171c418878300b2226c8c88dc91e7610a429185bb249e190a045c02d0ac6006c9ac91db215100e60168563003605cc01c8dc9031e063477f8ed70342022c7c98f9901c207543e2878326b1022e01c8dc9005a34f4214837480c31084284845e807300b40b9809f1f2600e477f8f9900c250549538e40807305cc0c38ed7007232747494039811a00e4068878b0115027e0b9801b1e163e62046c7b7270d0186070801b00724a2a02cc01b0f06226c0398dc915662c842148058805b00b42758f9b0b4e00b600d8f99005a3e6c1fc806113e501a6255808c80c301a47ca8061071e3e640168f9b0aca023692d8f9c8103014c04080fd121501867cc802d1f3601a47ca8f93193e0184044c01b07924d62034c02d1f363e641f2805f16ed01862b585651dfe3e7422990ae80bf12a42568f9d137e3a4a016cf99093a3e4c1f98485003600fc9ac87811026347c1d58f95071618b2014c01b0aae282c7ce401b80363e62011c123023e0404250401b803601840118eff000200b470f401b80c200a40118eff005a006c000806100463bfc01681eb00d2027c05483731a7a00a402f8f9505121d3c15782ad1f0e2afc89f8304805b017c7ca80231dfe06dc74981b9005a3e72034c08900c200a40118eff03c201a400dd1331d3638a400d814d02863a4a034cd3d005203741b9805f1f2a10ec157874f1e760a9c15680688113008c77f800100c207b40db8e93005234f40a68e29215a44ca030c05f0052008c77f818f032638a4720814d1d2601840448f9d032602240db81470286136c0b387de811306dc8e190fb020e136c2d1855680d33e1c55f8a751f09018601480231dfe064c69e874f00c210a47c940618052008c77f81891dae063c71481571f3615dc7ce856300c23e5c27c853480c3008c77f8029032634f4998405f8052008c77f8d3d00be018471491330d0201a402591bc80d323344a18063a266012c0c792292465018602f8f9300463bfc0a68e93036e013c76980311d863b5c0a3833b07e6) (ReplayFast.packedGroup 6 0x3ac50b90e507461162098c06113c226dc31089e513aa1c6402f86870b0e0b9c328852d18ee285a002c06113c226dc31089e513aa1c6409889d921ca531486c868314c2001428089d682630ca403089e1136e18842d289e50ce61a042b380f5096d0486a6286f680bf279409089e300d2276c33e8709211a017a090c9d513a627442ce812113b60e9c09885ad10dd04c64f2806113c2017c4e8812113b6274c383852320be112a090c9e500be19f4194406193ca018409089db11c2017a090c05f00d2418c4f1406184ce278c0348bf313b5017e09089d313aa0e5c4ec89d109d60c6c457805f13c601a488d941113b6277430380611df1017e18d88c3128a1a0c87c89dd09ba0e9c02f412193a627541cb87190ea243944ec89e10242276c4e8845b0ffa1bb44f180f713b904864f0875121ca274c4ec8c2b13a103de2c9863713a22754774943313a60e8c47189d909d643e482589e11d4e2792077c4e701de2774079c637290903be4ea871913a24ae423c8a170d7101ce03489e301de36e403484d513c501a6098872f147a03cc4ee856700d227843b389e50e1e2744923813e80d304c451e806900e6270c07b81310ace02fc0904073826228f4034872f051201cc07bc0f713c904c60078ddb026101a630e872f0ace01a44f2807302431a045ed40698e5e03cc4ee80690ace235c5918bf5158a27543d189b70e2620344e1404b994611e466e804b205903be4e8870711ae04844ee806f136e189c0458527215a270c17280ef13b2116c369889310d24f7c259856681df149c27380ef0b05048604587230e0e04844e1908f14ce276430f89d28243022c39182890242276430f89d326460b7c2b341218b4a022c29189d50e3a493c33985670d0a03d42a640f781ee1c1c09b89cf0eea31ca07bc3170e56159c2d288d713c603cc05f89dd21ae03dca1c93650d0609bc433821901ea088c42640f793c603cc4ee8e970d06273c05f893118e64714090406993c628f403489e501af0d4407b406993c6159c2c38a3d017e1c3c8ca80d7114e21f4034868713c227441d3813fa202274a079c9e30ace161c51e8dbb114e21f409f80f313c904fe4f18dbb114e21f42b38587147a1a34034407393c61c3c4e1807313c604c625a80cf139d04a62fc9355132504866ed93650a62159a08fc9d10996275208ccab70709045e2c985d3021a093208ad413002d04365f085c082130c5c34741078a9e15446d5410595022b22081cbd315ae0f1456340f1840e03c2080d07519da177a07fc1f51a5103d630689da81cb147433c80e5082a4a34286811881e30a1ca49903481cb19e428e874f0cf23b1c37a8b2701e2147433c8a6501ce039457240f18cf2147407880f50a261d3c15480ff056e0ac40498b9d0dc103fe07a86790a3a1d3c1f882a31d8d03ee00b8f2a81eb03c433c851d0a1a4a32078cfeb0232147433c85f4813314ac340809881df07a40f08c6907860332076c1131695036e3978a208153037c5d980db01522e54a158a5301da2f7c38780ee81db03c406d80ed15d6159a078c0db28560cf2076c0ed177e037c5d980a9172a328432480db1fa208845298179174903be78789e081db238c06d40df8a3a4c0406d40dd8a3a48d206dcbc9174a02a45ca84c11196229c41c8dcb170503662358a0281af159c069c0bf119d03462c380f2819f03e408840a9819e2f242c580a8819f50ac054c5270e1642b419e409fa36e3cf2045c03913c101fe34382008097012c07e818d023d00e633c807f14d6159c04486a313ba00e44db89d10c361b9431d89db1f7a149c28e852313a6275c24789d88073278c01c807f14d6159c4e8876713ba1634a1c86830fe2275201cc07f013e3eac04f89e3001e276c95a89dd139a022c1a580170d3a1f6474089bb136e08f401c409f80fe19e437289cd0cf20b2c4ee871f00fe2744303863b136e276c11e858501121a0c34e85d70ace21cc4348bff2832149c4e940898cf21b8203fc0890db243fc03f89cd13c6003c4ed92b5136e38b41a689dd011b08f4000408980fe0222045c6791b1e005a044c9cd0cf253544ee89b7263a08f4000834d20c6412c95084ea80ff235c03f8303108d01fe4e78c73159e12d2039c567101a26da037c9d100e6276403789db09d618dc825407393a601cc4ed89d513a226dc31387070a4642b430681cc80e71c8c87f86370b2617bc33e84c704c2517a037c9d30e46187c4f086a321fd01a69af865280c302fc03089cf048212d2030c69b1b8a11a479b405f91ee276a029ca73078a29a2027c46b0335011628f818280831a141758c48807f4dbc87d95190a2100b60169361045e191c1a88f5c805b52e450e802d05d652fa016d361060e191c1a88fd480531c4421840259f6a41c42e8905a80373edc2e6905c800f02ec0de810d006900067cc80411f2e00047c9838b000e38a401d801b01ba0fcc9ac80251d321dfc3c085630b4a203c02f802111ea2c7c7ce400180720e3c01483d308a63e747cc94511542000477f80411f2e006c69e802d009e3b0c55b833b1dae42fc28b84f91f3e0fec4f8402d8072114c7ce8f9901ba3e8421b85c700823e5c03e8e93008a00b47c386c9007d01160d880dd1f4201047cb807d1f0a500416394310f32216441390890a7e101a016cfa10072114c7ce8e930362))))) (q (q (q (ReplayFast.packedGroup 6 0x7641008cf3043e5092017c7071296043c0408005024213240dd81e9222a00bc80e81230592222c52a814506fa31ec1288dbc828b132446c87cd233a072c667402f821e02040028121099206ec0f49115005e084c4f485811da20df4862903107a60ed45b188dd045e09947bd402f828a051c818802f179e031c5b182511a2906ee002810f222a1f840d6812109924cec2958527024607bc109936f156e29c48188d2116c606ec0fe8f331dda116c3d242138246043c0028121099240c45b189fe83df4cec2958527024606b43f08681000a445438390fb1d96427c4f441bb8246001409084c916c6399407681ef0375084655b90fb0af9083e471822e8403388c5f489b883f32b2c12e82c283e7424c71682b083df11bc0fc872083d707a40878081222a0df463d90c504a20f4c20b41e983d6299c0f48aba83d707a451681eb021e00144b381e9034e048c88a8005151e048409981cb1bfe2adc70841eb800a07a40d38123021e44540f58a95151e28b40998f1f1bfe14b455b85230af907ae002810f09862a520f4c70728562ba454e41d9845e37fc7118133075d043e0878a968167137c05941d797060b9457e415393d20df40a940ed939a03b451f41d58b7a08ba0a9c1531b7904d62398aa107f904a683e8de306a9043e002806b16ed02860358b488103020488a8b49023e2a3a040c005222a32643a286fd0102028409a810f02522a5a087c133021d04d654981298bd20232087c3c5099a0e7c75e901d1ca904065608380814332645bf811f153d020664c90ab010202840eb8bd51722040408781350242001413b84450779043e0408c9903ae0dba080c0811932075c6d8836e8143020464c8ba081031d1408786fb24ae02040ea9115193201cc000823d1529020605090ab03aa2a9c11e8c99222a0202050c1d50e8a02840948101000a130c099808d12823aaa080c135020228b2094c0a1026a291c080c1130009028624281d50e8a1d1c30386f90df6326485591150e0e07640908a97047a07a431d84c516ee2e7c1d381290202159c33780a1078e2f1a050cfb90142155a094cb9f298604a43468d670acd07a60ec8ba5024212143a286fb21560bcc26286ed0a5a530c3f08b0106c64bfc52341d983aa445409084bd0a7200140998d632045075e3a286fb021e495a0eac745021e1bec92b81d5193242ac88a8a3f16ba2d5409a8db116b21a2455541d5a22a03b400241cd8c160f4a069c6470c861a6c735406180c252ec471864e80c3159c20f8a6700c2034c42981cd01a6018458084cf139224744e540618b4a0184271802081a7034ca5d41d38e56512c9b29413037a3df43af40d38e5e061c20f8521147a1c2c069874f0cf62fba069c1cd03a6034c38784a283a712ec1d18c04839b073405f872f083e534c13984bb08f2327c95c83a30cb6128c9248a0e839b284432d41c98bc6496c8d841c7957e1cfc79c41bb89925152028c567017e4f72026c4c70065008e1da804d14aa014401141b982161cca0d8c1ff076a01a45f640418c2a0102011c023094d06b6383908e831b04fc0c641ab8c7608ea0d4c2eb0325069e54a81131459068e3b38af0834300345fc419f8dea0db20cdc71515a9064e3248acc8107020c6f941918c2616420c7c59f168906362c98a4e83130c2c2a5418781522f72006c6ad0019061626083d48307136461e417f816a1e8a0bdc0f9041d05e60f384af26ca03e46f0918d29260a045f7857f061105de574942b16f905d66c291b71da904fe31b813e82e7042c8ca41679bce05c20acc29d0dc9055e4a78c12829b05347644149a9fe45f40a1cfff0acd013e41c884f009d050631a80c0827f131c16c4131847a0d1c000412195362dec08fc06b000903de46a81c881e31ca43af86ab11d903be8da8bf081d739841f98e4e8117149c9ff4081800201ce716838080df545ca81406981ca346a01cc4530dd5001603089db0cfa1c2492180038006274c2ce89d080070194002800300de2744002942b135a1c244e9808b13c651fc45388af1072218c01c89d7220a0d8c4e190ad0a46276422d81810ae1000ea1589ad0e12000c01cc51d00d1000e4ee8005011601cc4f18541114e20e4032942b135a274c01c89d71ede44141d1836313861914415800280e70014391806528561c2401c954305663cda034d0ad155d019603089db285636e2030c0730009012e0788354800b001403089e113ca278c38789b727b62294842806913b6017c29383b50cfa04b4a15804b0102275c4ea806528d212e4586408188f2144466e86d524a101964ea800500c227844f289e30e1e26dc9ed88a7109e275c50b9078809701844f0800513c601a44ed811f00be0ed44f2870f136e4f6c4529085114e213c315852d11fe520c34185671d72012c1ff89d720f22752002c06113c20014032806113c226dc07589db0c4227944ea871900be1c2c29084e70f661fec2c1852d04b6277439289d10b0203bc1d180f724564d0c23c808128ce40b41ff93390acd03de4f289db00c227844db852d04b6277402f88d7017211742b3910b14ce03d2077c395193e449a075c00500be01844f080f713a2116c4ec84e70f660ed42c09291072900164f289d500be01844f0800513b603bc07b89d902422772002c9b700be01844f089e50262159c00289dd04b6) (q (ReplayFast.packedGroup 6 0xd7c03b406780ce01bc05f856700ea4b82033c56700de02fc033807590fe22a410f4067818201bc03b8373002e019c0fe895880cf01bc03b8373002e030403c807d00ce26a40b988a7109e01d44c88f0d131101d606f806e80cf01bc03b8373002e030408a894900fa01ec03a86e70372229c427819b00ce1a0c32a419b80f201f44cf80e5131a3c344c2407580fa01ec32b40678cf201bc03b8373002e1cb403a87090b26396c31a8f1d049e04342fe88b31a221ad4240806710221b8a08ac07d00f63ac2060c2130e1204544a480c1114e21f4037807700f608041af86a1124e39dc0cd874e8403080403e807b1d622692100c06f00ee0dcc00b88e1282650e461086831b4a415403e807b0401084e08a89490182229c43e806f00ee0dcc00b807d00f6266c2c68e510cb1045606088a7128e01bc03b8373002e512c037807706e6005c18b937508ce213c03c807d022a14b42858503127d083e13d87e2822b01bc03b8373022907067378076818301bc05f821e80cf01bc05f807d00f6432c0338fce80ef083c109892d00de070408880c1133e01dc11182318c0a252203bc21300de24b40e0811112ca1c5403b8a1e8447084c037892d03820444060899f12ca1c5403b87330c2e0082060c92d041e084c0e0806f022201dc8ca8607017e03044a48619121d084e10788e100ee01bc1118949256a084c10e897b2102266210ec06f0e1e05cc10e421380de245c0b9821284471cbc38889ef0e6a00146ec8a92841f083c03b806f11de420c4c4420f80de01dc107806f0e261c540e0895e841f4f6c399862915250706037807702161cdc4968223041e0704030422380de24b4067806f00ee042c10fc0610e6d0876037873313de181c05f80c11291084e0378a93120a243438a9320841f01bc03b810b041e1c4c4c2420f8e6601ba03bc07712a2039488088a7109e075a0d1c8e10e12512c0e084550cee0c5c17f92eb218a1b84372863503460cd2100c58d0cb1075e03c807d041d01de496820100ed066e427819b0a3a263a0cdc07900fa075a03bc06f0222251c03b88a7033608460be8566833721f403e807b2632534497a89490d063a5c4ac407780de0444453887d00fa01ec03b931929a24bd44a4868303363a5c4cf419b92360d8ca1588f880ef159c48d806f0222229c4a38929120216543f6884f0fd601bc03c807d033601dc34182190cca035420a820f926e4b5449f4201925a229c100820981f2159a100c87d03fa395c97a407780ee01ec14d41fd80de01f403d90e102e507ae110801483af4b54533897e82d3512c282941280df01bc49681d702d225520f4cd99285d05a60b48da282270d7c47e406f80de25540b4806f12aa00bc25d81e90fda001447c924f02261464886893e83d301bc4aa802f09ce24da0b4c7ed141101be0b481e912aa24fc01784bb00f201f4002893d126611bc29791a700de21444948845068a103c4a492530a0e25420f4c169132e262c4c1802f097601e409b81eb12c61c8c3b0852d03d107ae4cc813712c6260c01784bb00f214fc0f4ca2b11c905a64aa87ed291904760d38004815b179459840858512003c042814b0159021608e80852405047608e80ad06c6033c0888173114e21a414485a50411047605681110512052a056c1eb0e5e04740568357062e0d3a056c28903d2048404294ad002a02b40ad94cb10aa4df208ec08503d252b41448015015a2d8c2ab872f18bd02b623c841902d202b408e8df283d307f40f4808506c60a242d2820114ae05cc453886901f208263e68050840307a4144814b03fb07a41af808502420d8c1448a4116e62d840f7c1731262087418b841283d31cbc042811105120d7c585936929c654ec387862322d21cc2042c2f703de52ec0f4828912620d7c4978289001e4d94a25828502ca0124042840d29c502563668fdd0ad902162958673140210d404a808483df07a40f5c289119107a60908111021607a4a54873683d31cbc088810b03d2061ca1c8683114e22b4434887d0eee54547fa81eb259e07bc49a8a9e83df0444a1c86830e5e07a40c388ad0eee0a547fa41eb8ace506c02841e98222048408594390d060d042b3858729521cdc48488a710fa49720eccd0719fe1b2468641d786c223e20e5cff7115506ee0178c3682a73cac0a2c04721b90216042844280cb04840328c2703962902099cab91476073c571410f821e183c30a8a26821f28943108a28814341841318fae810308241038354807f4e6407a81cb0f9900be01788e3007e02040029115021e00bc291821113d20df40f481bb041e1c1c0a28ddf0266028201fc1bb005e083c040852302a6048c52a9115021e084400281e90e0e051446c837d1bbe04cc5a48af9099a00fa099c13300d6075c7414153a22a00bc29182110376083c00281e903ce2364471814580d6218457e402f8102445401790fb000a06ec0f48707028a27a40ec924f0cfa08bc0a9894b18f604f412b904b0bca43fa0ecc74d0a561474765909e828b0514295852702450516a3c8707129606ec117810f222a00bc87d8121000a07a410682c903d60512017c707129600ba01fc1bb010200140f4911506fa44cc6de909319b100be017851d222a043c01f8005024213240dd81e90e0e1f3c09189e923f2493c7de8c7b218a40c433e86bd045e) (ReplayFast.packedGroup 6 0x5a40e7839b14ce0d240088017025e06ac68e8bd2805319fc31a806504520b44178863b02e62384100801706922f4c01484bb14aa2b4c0468b14805323840b986350c76088410082f1002e19fc032822905a20d24000813317a600a40498e730e0207c40728357205e39d478883231836307c34681668267055c0994201844219fc0328e730df218d411482d103e703940844075914e21f47ed914f28fa4152032c67f15f60ee41d88df3076a18ec0b98093044223840f8835100ea13cc0328f1483e32c44663893b06ad024e180935a802318ec0e78a5511c204bc0b98349044218d40498011018e032412b83d9165240dc5494011869207c478a81230022055400241cf8c762384278415797a6055c11e8be5039e29620d5c6d9056d05ce0d5817283af2384642411589d600ba071c0e3087a06cc08a41bf81c610f40eb4115a56e075a082d42b20d102761a4809c82071e6c5a34007800e2384a838007020602940e188e1025e13a414680bf1709040e95a80a5000e070c33b88e10656541c09784e9069a409480980bf020602fc30d8bd2814b23840e18709002a21ea03ec1cb07f62602003c00703860452025c7290e462f4c39583491bae0414000875b014a01f2003c67703e6001c37c85c103861bf402540078cee4a7c00340cb867229f2003c0cb11c219dc0f9849707660eec384875f0ec21a9c2ac81bf2876113c2cc849f000d07ce065863b0b6218d46f480d4819719dc384896d0cee23840e180cb1e4607cc35383550dfa09220f9c1c30cee23840658f231d11070e4708b2481bb04348db40cb818e032c354951a800719f4950800280bf501c21985930e1239743f18db71d21000e02f92b50152017c47181210e5e04bc0dc88af10c6504ca15852d000615b488f845b1485017e2c9867d00be238c090872f09d204bc39681b9115e218c34b80dd13d250ac0f940dd8e12070c2b780dd298506e60dc871302161cdc03082010e224b3c5d04201821646548df81b883fb0d0403041f38e121d5a0f0c33110e100260048ab4815f002405741d780121e7a0e0cdf90009068e53384f2833b190c470864483370edc6d3416991c251240b481d2813b02745e941759bae07ca0b9c1a31f61059e6098c1f05ea30320a8c769106e372a09fc73f15dd04ee39f81da8273139c017411591c224c2089c6fd06aa231c39486bb0ec63e3ca8d410182ce512a076c077029621ea06fc0df18e903a609f909c81bf482456e40c18cc210b204dc28f052e3d22039c383070200bc383809b00e60aac3a785792542398a039d3f9120601cc3a186f904762c8496682e31545026e4818bd127f201cc06f802f1ffa026c27381e7024603b4721409b84764fe448180730182398c991809a81bf240c5e889530009026e46a85cf01ee0414436809a81834fe448180730e861bf45e88ffd155a040459040a78d0a2f62051c72b0e460d34a5686f107060e0404580a30a3a0302051c0a307060e0407486fd014e1bf408087231ec5028e04586f12206028c04587290e5601cc1c08383295a1c8c378874d0c96030457a8ab71ff9030617d83cf0ec6154c6da40a38e561c8c5ad872b0181022e394872b00e60e041c194ad0e46022c0f08ab7073a028c57a863f1ffa2d6c060c11116a5029e18482cf06a9028e471808b8e521cac039800107020b6c391870d014614b43b18683014a029c09d808b0182277c3368c108183030456f8cd70c5619b2060c08d15461844336408b814e1cac394807301460e0c09d872b0e521c8c00080a50222070c55b80c10b5604ec39187290c8a022c5f540c195ea18fc7fe8c090dae300a053c72b0e521c8c0398001014602941c0852d0ec60b4c1c180e925020c2434e8061017e2f8a052cbd31226055c297809c81471c8c0538aa50e521cac39180730002029c1c181c30146029411e8b5a814f1cac39483830386028c6648120814b1c8c3948bd302421b5c5d740a380e62e840008a97047a2d3204ecc07011a2b5a03ed0290b9a405203dcf7907d23dca03cc7611f1e39f203bcb232872504c5fa936501f22e740bf8bee80eb2384097406f8c2a5432033c42927aa067407e8cb880172ce452b400980ee0d7c0378079114e00240dc8713124600246ed8066801301e445380670c9201bc004800b0e2a1ccc303861d0c2225242cd80751cee01f477c810d02ea027403d8916813b01dc005807900fa01d403d88bd00ce45f43418a7711f901f603a800900de01dc0058079114e1c5439986111292187445e8067124a361476c912d133d002e03d8904801301ec482807b00f222f4033807700fa0d948be8ebb0d0600240608a770225002603c88a700ee01bc61c880b0ff2019c324809d0016002405380a3014a1a4c444880922c21f543fb8243064a12ac09c815111b60dea060c06f00f2229c6dd890e80fb01bc03c88a70e2a1ccc03e89490c2e24ca03ec07b1546019c0378079114e1c54399860700f619bca6a891680f701e4453806f00f601f438a87330c5e25ec037807700f2229c03e87150e6618bc03389ef1292166c45e917d06be1a0c677891e80fb01f403d8079114e25ac10e896880fb01ec0378079114e18ac8e4919512d501ee0378079114e39c403d80a900dd01ee033806f00f2229c4f7823080f3070453381c1109e075c7f5806680eb))) (q (ReplayFast.packedGroup 6 0x3bc4066408b8052007c4988029165a022c00f872f06a2199a045c01f0e5e022c0018f82811706e445388690216022c2b38b8f238a505a045c0290e5e042c0dc88a7095e22bc43188ad0eee001c0908187012a116c0278b788053022c014808d011e029c29280832666007c6c293ff0e5e0282053c525010636149ff8ce2814318f4a4e408f811e003c014808f0106246400f9538811f023401482730372229c41c884f2826512c296815b011e028405384fd220e11ac64d40a78052512ca09852d04e606e44538839109e056c04780a1011a2eca050c0070ebe1a0c0ad81b9115a1ddc453884f021609cc00f835f0d9e1abc27e8ab0811f023c5bc8b2f166e372ca158b3c811f0d9c27e408d805202340508ef31646001c17c88e10a4a253435b93eb0552077c0668f13011e0f7a046c72f011a020a050c8e10052007c0fe8341163500a600f80291191023634e8d690c0a0672014c0290117007c39780d6805300a40238077803e4372014c01f01063614762872f06920004193808c800f00a4391872b01061ca45e9800700ee2e9c5e58567097e2e12041c01f002d001e471800680ef01dc041801f0209020e3918b9680ef1c8c5cb8b8f000e1cac00f8017008e1494378933329c500a600386f11959001e00380770e46020c386872b171a003c00b8b89171e070c0c38029171614bc3fe8b7481071cac003800f00ee020c386808b014211ac0768735114e20e4427848907462ee423580170ce6029a076c0070e56022c03b80170e4603b2050c72b00ee005c39180a101db070c0c340a18e5601dc00b80291759022e395800700ee005c3398029001e020c38681210e6a229c41c884f0116322c24483a30142029e5cf847521b902863958007001e2eb2045c70d0106001c03b8735114e20e439580170052022c1d191a3219e2e6a045c6c30e56001c03b801710561ca43918644808316142c68ce680531be437d82e10eb64c42003c723172e01040c380070052022c5e540298e462a94395872917a62e9c5ad81511709001e3918b0f0e561ca45e98029154a2e9c38680a110d621d471b8bcb0386001c2b386070bb22e12050c7230242214405080a3802a34fa050c6790e462e9c37c869d01450106391872b0e522f4c0148aa5174e2d6c09086f90c2a010458782e50142214444a86cf0d06029c33980a385c219946318bb481432a941728bd30c2a1b0c43587dd10ea38dc136854517960864510856680831bf402092e70acd01063918aa50e522f4c3958b5b0082028c5b8408b86b60042041c723025d01e609d8470804b048c5518005034e1cea00dc01b0049007e00f88e300ef03b4050872f00ee0d340454077803e01dc0b980a10ec21b4473e80791d960e140de870106b232d4041812b163103b603b801f02e61cac18b830f00062c0a056c0bf0ace075c4f68af880ef028c577801f0e1203b48d7401f81de02b400f801500ee007c397834d074903be13a801e815b1cbc00f858900ef01dc00f9413015a0774a1c81e31e8102b6056801f2872504c5fa819501f638fc0de8198815b052c00fc0a10e5e008405680ef003e03c465781010dfa0d5c53382d5022613a4064821b02e222fc301410198ae311207dc2d3070903c600f80ad0475007e00f8111160d007e07880ad0e5e03ec00f802103fe07ea07dc021015a042c5fa80ef07b64edc07640f1a95a03bc395889d164650e4a098bf5021602b401080f1020e206c5fe80e70ce6145485893b7275503c607780ad0042281c09a40ef814203bc0bd80f081df03bc1e18c69066e52b40bf8f2481df03bc078c7290e5e26d2077c0a10ece504c0788c2102022132059c00501660482056cfc921ae44da050d4ad0eca09cc39780a301421d7c1a6810b01f24d9418b8ae717e20184077827b015a258438584ed1afd028605183be813b1cbc1464065800a01f454940539ca60fec72c404d8c7601340178608809b51c4470852709d5006e00d85cb0b923eb2008c01111c2012c0728556802300440b9867f009a170452f805300ca3c2437e87250e5a0d2400b8ac115662a92032c04d00a6004433f85c102e623841958065002e027461480a102b2217c1aa40a1869213a40978ea517a5027633f8011021a17040ac8c2e80cb0c5c008867f009a17040ac835480a7004460e805304e20952029c67f0022043452f805321260d54617838f0c01014e008867f0b82297c60e8709288e0c5c3969375116e391a026cb390e020d5413c85930b2e1be437f804b002205cc38485fb00a6013456d875880a705cc0f98016809b05cc1eb8011183a238433f8bd3009a08ac2e283a30776210c274812f06c228ec02980a0809b2f4c1eb8c3518620d0c1748349013a271c6cf404b802219fc02587010df23c143b0892b00223e3c561404b80ca05cc0b480170022297c33f85c102e6238486b804d0ec61d84353855b00950136a56867f002204342e088e11d9603040268dec818306f46d44065802205a4205817319be03ea008c065002216ec33f8103053a0a8c06086e08207019400885b30e1233948bf86d921d2108c913406580ca040c0dc82210c6a05cc0b48ee2820705cc31d82211e5502360818a9080cb05f431d8173044203ea014cb5b047a2a92008c67f05e218ec31a817311c21c2403282291ce60b4438086f90052) (q (ReplayFast.packedGroup 6 0x2a8c02480210b8e002401387090e9200f41178de705122af400e81f7273602546a082bd26ba1f548a887f30efe0bbc1b9808b1346191c6bc4095804e4e6c3a48709045e2af40fb801d0512379c55185c70e961c2c365809501a20dcc06b80710076049467e822503b22d5c2f18d0481af1dfc3c391510fea4d7417782bb1a71034604a87070e92009c384822f157a07dc00e8de70b8e022c3bf915126ba0d4400040958e121c1c32382c481171c2c038803b024a52f2021c00901161c2438380428117009c38480090e0e34ec13180878c8e355202ec3f30025010e135825f0085012602491b9040e4afc02a87491bf5012601387090e0e00f49f893611aa900f6383800900922a8c384803d1a821b2c021c6471a8900f60108707001201245518087007a171c384936b0fa645443c6877f0eda268c04586471af2010c02e8a191ad9021e2e380091a4a34bc5ab86cb0d9234b469a85e31a6d0126024826504be3492024c0271a4e097469d40218012009c38487070c7e2bd46aa8d791a8a097c55186c90042360a004c0270e121c1c3a48239001218fc57a93cb1aaa35e402480871a6a0ac413281f515122a1c54286c906d5021e01387090e92081404340498e120a24117804881171c243838647276d002638387090012025432380d68013034404a85eb0bee35e46c186c9154609946b08d35058a022c6b28d17035e002206bd3b70025034601380951aaa17ac0138d531aa202f61f48012812b009c04a8d53014b0fec0094095812a1b1c3658d7b0bee35bc04cc3ed002502561358aa2808734d40138d55008633e2045c0270e121d2410283312126021e55e822e804f009c037d0bb0e961d2404a87da804f009c00987090e0e1c2c0438d6f07f60fe46b98d710c8e13a436182a90db2158c1178d751a5a01bc21f803d08c5021e00987070e160fa404340278e120a24117802700df004c3a5874900de33dc1f487db19e901be3a5874900de022c85d8095943210aa045c0130e0e1c2c6b7808787d613bc6bb406f80261c1c38583e907e60fe403784ef1ae101be383870b1ad501266a782911a69009e9e7828900920b3c3a587070e16009c9da8583025e0a646984027804e1c2c20f8d5c80931d2c3a480870fb6012400983e91a9a0a4c69740499a5a0a4c6a540278e121c1c11780fe804335e400993b7247e0fcc6b640138026009c05283288027004c05292d90091004e0098021170e02540378ddb011636840138db10ace02540098b7d1706034404c408b80de022c013409580de009c97c808b826e2d7a009c01316fe009c27580f28093439c024806f804e01bc01784eb014a4a82037cb5f00de022c5c3406f95262d241b9806f014a009ca9d90e704422df404a8db1170502560a4862111821ddc63f8143162d022e037802700420294074406f96fe004e0098567152601bc34680d7004e04dc5a48095005e004c05e85c7014a05d411e80010e7e022c5be804d170618542e78fbe811701bc34680d7004e04dc5a48095014a183c60b808b05fe2e0a009c01300df02f45c34013812a01bc01380a5249e02f406d85c704fe12340098d7d06b2062c07d406f9526036c5c180950b8e01bc20440db812a009c026831d01ba036c5af40dd9526037404a85c716be009c01782ff11324f2c0e340dd812a009c383942f1b41036e54980db06e60c842e38dd70261036e04a8ddb169102560138707012902f605e953b0042088487380bd817a50ac01040bd804e3a74010804d0b8e2c14026872315da02f4a0f8c4480df2d7c34482eb1bb60c5c037856681af009c383817721cd03463108a92814b009c3838681012b05dc74e408b8c921b0c3a885c70b9e169434380270c8203dc0948fbf047a2d22024c137004f2e1404a80490cde19d4338802701f254ea024c049012a376c052942b01162e12024c0a52a7602545c280cf16fa1c24a3680d1014a54ec04a8b85019e2df448c94bb22261654090941f16f203640248b7481a30294a158b12814b2e1404a90e71d3a033c0be8b7c812b159c5c280d1014a3a7404a8a3d21ce4d9413c826f289606e4453887d10d202fca0b93dd06ba4b5c1d1821917060ffc33c809325d6227c862893a81a302542d28b12814b2e1404a8a3d0372229c43e8869017e159c2c3941727ba0e8c10c89fd018502562b38b85014a439c00f8b8716fa2e1404a8aa9014a439c0b98b830cfe02fca89868705b6197c15281210a662de42088b3f077230c2052c095155208845be409591c62df2047c46b0a661e448d1408d82fa0042045c00f16f9014e8b283ed00a500a604580950052169404181b9114e21f400f808e80530344014801f012a24c40038095014a020c0468317061e2c0a052c08300220292068c08b00ed0256045801f0e5e0254045801f02fa2322053c01f1191028633885950e5e036c32280dc811b022c00f808d01421aac53b88c8814302340018082812b308c0a9408d8116007c04680830372229c43e808fa0aa034486e408d8116007c611872f003e054c045c08b00520234047801f0e5e2dac016408f8106007c397942b1b0a18fc67194a107cd0236045808303d2007c0078083038654e2045c08d0682022a046c08b003e1cbc6ed802d01164d940148fa70ce21c249b282852896059418b876f288e001c3d68e47063e) (ReplayFast.packedGroup 6 0x44040164019805e004c3a681e701ba0062033c0ff0059016e072802680a702fc32f402b8056299c653402ba7ea2e52012d009200613e476d40198be2139c012801908e2496c8a0807d000900968e180310265006639f84e7003201e492d8127038100662b984e7003201e485d925b08a60e64593914107c2065a00cc019004a09cc3918c568033009405b810d09ce006401580530cfa19e40984053805604340098a01217601e2015c10d206215cc2bb80670209009608684e7003240c42b985770a9e154413980cd004a00ac0338a088057024421683c11de2450433990b8804b04342738019206215442a780cd0056014c086873f2062153c00984e7006e08bc02d9265259642ec3d58639085a039c012405b845e048c66a8f8d1229014e015810d09ce048c8188013006e08bc02d92a700a6509408e8f8d0c4e01ea02dc22f024603aca12811d1f1a189c7bc83f31ed500ae33e812f00560ee4086804d09ce00dc1398723022e016c095822c80b73704622402b821a40c495384e70aee09cc39186370b7616c402d8125005504be33e810d2062004c6f5926500f104360dd810d209604bc550838f039104be09d814120962c8c09b85250b06079409781f9002504be87f95430bca04d2086d04b0e4604340a1889c821b04340a08037005e0c1c8558347164604dc0978012821b1c8c87c889d0219050e2f190fe826b20fc1259422825f42ac0178347209604bc0f0832d026a19041228efa828300dc01794be827700dc01788c8826f00dc825822f0b720412086c3950025016e3918c5b16460432015c0130e7e3354015805b04ba26da09ac72321fe176c2f2810d268903ae72680ea8267496c03c40258e7e17ac55f802482631c8c3f481310d6643fa098c0130c822274238412f92e636f2004c009287504b60048314822f002408b412b801227d2092c00904a5047e00491f8822700244de410d80122cea083c00915d10416004908c82070024856410180120dc207fc009268103ee004930c81ef00249e140f38012448a078c009286d03be00493c081db002410540d980121c12056c009129502761aa8c69050d01fe01180d10e5e004c056862f042a01fc06c809c80ff1cbc068807f0046004c1a682150b76238c27993a281b3238c27940ad802602b42718004815b002c00980ad00260344005802301b21cbc0c38029069a2a9c07685671b7e544a076c737115a1ddc07686830e36238c0138f5f024103b6366845b01d3238c09040d981a203640be801681b3004c002806b297d027e47d80128047027c00580d10e5e149c06c802311c613c206cc3b5105619141da882b069a004c71581da815b18bc3148aa2813f0024068867d253501fe068867d00fe14ac046c0090e9d01fe068801300fe3be42ca80d5048a0e8c0be93630ef22db203fc0d100fe198c442872f0016191203fc0d1002601fc26b800b0e5e19f409683a31df21cdc4538839115e218c47190cf092202a4523818112ee048203fc01301a201fc4718d5a80ff002c397818701a2004c04185671732002433e8ef900fe116c8468b8c80db1e5c528947d1909002e03680d1002202fc8808b39002623846ad800b1e3a0e8c072808d0e6d002e068806d002202fc88080291672004c4708d5b18321cc445688770ace075c55d800b06c6455c056400b9672002c53c8a3e811b229c41c8d5b01d101b6068808d01a2165488080291672004c4708d5b0cee027c303863506161cc445388af1072218c076806d004e4d8c93e910501b23fec52540ed8026034447091011ab6027c31a8b390c0e0c2c39888a710720e8c07280e9804e468c9b1409f81a205040689101002623846ad809f0d0600a460c882b074623849818735004e229c4528839210a03a204fc5950cee043404f8dc081d300a48d18b8d253a2e6206fc5950156191436d802681a3003c022404f8d3a1d72022c0d12a72299c06880130e5e00a400b8b8f02a654e426b804501be009c02788a681bf444c60a40dd80120dd40f3806681b70024a1740d7801249d2068c111153a031608f8012804f00240138ae928562eb2059c1db002502561d983bb0631022e3138012810f184c009407186d220140df406f80120dd2024c015231a210418b936528963c1c14f816502f20312023c31706aa0d5c14181630199010e0048dde807b19dc0d8403b840e2f3c3c940378012423a013cf47006e2eb41088a491e8e0d845b28037175a00ec5da801f01be05cc5d98a990c56009c7a8403b82e62ecc33f8137005e05f40c68b4f160a2a642b385cf175e05d406f8687047a18547df873f000100de7a38a67149200dc5da836116ca00ec00987ff176600bc25d8f471716503442e81ad016500ee5248037176a3d1c009836116ca00ec1338b8a806f169401b80468077169454c831d0c4e159c0c18004806f29247a381b9114e21f43978361175a2d9400f80cf26ca037c2b3826f2ab60d7434190f5030d009e0dc88a710fa0c5ca3e8003175d00861908144803b002418b872b26ca083c382400980de002400983eb07f235ba004c009004e1d243708e030f56004c383870b09de3462004c009004e1c2438380210b8e01240218aa3003a351c69d939b22d645443bf80371346021a01bc0270e121c2c91c80711a4e00dc01d8de7024a33fa00ec7070086)))) (q (q (ReplayFast.packedGroup 6 0x2ea158001801600546ed800b002a3fac06888e30242000c00a800b01a23b14011802900ae1cbc0068b5d17aa2e6411e89ef09a600044538349107205cc06f400d8016023c00a400b9192005400680f90015003619e80a724fa1b0c0018015001e4b9458388e31a12165409080ab2981000e0078003008a0c5c00a859b001a1cb406c81b9114e213c0858003001e1cbc0108a1b002e3a54015801d005a191c00f855709e241ca00ec02708ce1ea44124017804200542cd872d01b2119c0dc88a7109e000c0078029002e1a6c4128a6107fe00740134021802a1cb4006859b01b2000c01080170a4619cc2cd869b14c21f6404480f909062f9c45f876a8043440400bc015001a000c39780f90059003600a8017001900763f384fa801b0054938859b0e5a036423381b9114e213c001872f001a007423e8e950a4e04040138021025a066c01580970f524ab2015c003002a003c397852d0fce013c32381a0804309f4069818e803b166c39680d908ce06e47f5800f0052009c3f38400802f166c396909101b1000e001807e802b008400a800300550056010801d002e14a402493ff0029005e015801d002e0084397803b26ca512c0b78053007a01da029d3d70daa081c8db80350cfe05cc3228c28807700ac00e804900421cbc9b29447007609ec3f181a3257100ee015801d00420c5c9b2944b236a40bc1a186f900760352015c023003b01fc0248021003a02fc02b800f0e5e06e445388ad0eee014c02f831726ca09bc00185cf27960184091857b090e38c4036802b04be1b3a036c87d00d901869b2805f00a6012400e872f04de15ec39780bf030a048c2e7806109da39a41de8ba880bf01240f5802080b7116c0094053802e00840b98049003a1e5c090817306e602fc02980e5004e016c00a8a4480b7134c0dc88a5210a229c4278839064244147ef929d0dde4f4a029c12102e60d8c57f808500b5005e00b8049004200444984017803a008402b80530152088400b8003229e41543f28fda80a724c4024c8e300430084024800f160d008603c85670e5e014c0c380bf232a229484288ad0eee1c3c02480570e5e520c0c994ed0d0e4d240d482ed05ba10f40d9807d06d20c84722802080a7014c29180f680a7003c5dc8053017e46544578863001e00147778b9e80a7012402f80bf0e1e003c038946500a61a0c0418a6714dd020e0078df121ea0ddc52e40718a66016a02fc0bf232a229484288ad0eee1c3c02b805f01a20c840549483032653b49a481a90a7a01c203ec803015d017e0078bb8809302fc02b800f01ae017c1b980790e1e465445388ad114a213c3bb908501a20c8403e8049289612bc0ad8027010602446699483032653b49a4854300e30b7403840918dd24f4c343802a810702fc8ca88a7109e003c66893d314ce3292024c0d700be0124068407d806e012203cc00f003a2f3202fc01d001e2f3402b80d700be02a40d4856680bf1c3c06b80170372229484288ad0eee0c8400780bf00ae313c628819329da4d24a4182dd01c5007600f800f003a00a402f80790ef654e203cc029003a007c3978a670059017e02f801d8052299c00e80a680ef1cbc270401d810600a400f872f062e511c1ab8165023600741a8888680bf003c03b405780ae2a9c02f801f297d017e02f8057154e01d60148ddb0045017e03a805700fa008c18b805f1e2e01e4579872b0442298c084407980fa008c0dc88ad0eee01d402f801300222a8c03c8191153d01f602b8029154d015e03a930300ea01f43878079004e14cc047801100ae2a8a047c0270a6629dc34194a911d502162699113115e218c453884f10723f8a03ec0790ac601f4013816b157501f603c94a900fa01e429989eb00ea158c8898cbf117223ac45388af087e1a0c166884f10c64cbc07081a5010a0ffc27d84ff08ee05743de80ae810b437c75c8015146501f603c80750cfa134c88988a71072213c0478aba80f3003c0748a9c80eb003c54e406792ba004a028ccdd004d003e007806700a1015e3fe801280a3003c0dc88ad0216015c340856700a20f74028800f0ace015c085868101522f6c082801f0372015c453812114ce2e64a07801280a3003c0dc88a710d2014410c887d0ace015c2c3810b282e0e8c4fe868100ea02a45ed914f00ae299c014407580ea44040144075801e06e4453886900a2086443e856700ae161c0859417074627f4072872f03720c5c03a872d06a21a42033cddb00af015c2b380cf00cd015e03381110372229c434810b003e16949ee897d00ae19e403c8105010901e603c8067022206e4453887d062e51f4083817b161101e6072805780ce04440dc88a5210a229c43e886902160c8400f837300f201f402b858727ba41bc387868711620d749a482170a5a06cc10183ff0ee6119c27b8f53004d015e033811100ae0124528405780ce015c088407d80f2019c08881b9114e21a4085918b27ba015c5a0407b8a1e009a03cc0790152019c04281110372229c434852300f6047c028407b80ce044400f906f0d0e082203cc72f030e01e40338111037222b43bb810b2a2a007c553407980ce044408581b9114a4214456877728e614b4054951500ce021472586de80cf23240618079119214942d2872f00cd01e603c802926d22324a71800f03de448203cc5a50e5e) (q (ReplayFast.packedGroup 5 0x72c023405da03a5464252405b801a095c07886ff195100767bc801d1ed1004e02c805b0026412202dc01d00b5016605280588027004c82d405b9d6a3c840a780048083010402d80a5003a410427c8ee680b7029400e90468083362c02e804080b3017405e903e80a7014c02e80bd2079014e823801320b1013e027800c80872a8c0028aa105c6014c021805b1105015e29c8ba0808f011c50a8a22808f14fc02340539d8202f476440478a66283201ec5b1012a3a8200ac0030029009686281cc802f00bc39f8017016642ec2f587ab007a04e4216806311ce067c05690c4802f00f40128637005e1cfc09c849d0932124c02781ed218a48bc0da81b7039a005c029804707223fcc02c405394ce012a027c1390159012e117815f01ea3d62024c0bd151638f2015c22f00563b0c67487cd006500f6878802e804b00bc39f8139017202d405b80b102c200f41c14023804601740124047817a405476e84f9201d011634088e8808715840a68e6080833bac83684f920cd00f60ee82468047008c80d403b81fa452a01acf79017a3dca019cf57017a3d62016c02d1e4e0264798402d817a029479640279cc238e43648e6c8047407c27c8ede800f2a1c04c8006802b005403d401f803e022c0268bc480270f8c009402180d6004a00fc61b002500761fb8012802f144401340158a36009a008c9a70139003e00081d0800f008c0038dcd05163742003c09b0ef9000606b8043164a0004a4780e52202001c010876080030004021835a80030004391800c80031d7c000802d01ee19ec86b86d90022089c0498427012e108c007889d0741002e517898102aa09a46fa4001802a19ec07b802d0dba1b943538daf0002146c2aa801e8003010c00a802d0cf61b7437281d306021a0c6c8804b0476435c8808007001e1d841a3831101821d0c1ac800b04de000200ac01500861c8c6c88016802b19e40218d9112621b946c8948f0ec20c0ca5680c0801f1d847c78c5480030054000801d0312003c4ab402d8cd2012c9f5402b845e004c2b08df901ea3352014c0f304b1008e7a48dc3051e3d3a010c1130ebd007e0038760802300449f58de7006602040348035012e0154216400d80260014035800c800300045e5401d8002010200bc001014500560008bd2801f00041d4400d80022a92005c00117b1000e23c802680030054000800b005214a407f801f00061cbc03a8023005a02849b2400b802a002c0688ddb002a002c06880f90e5e00b433780030c861b7400080150016034407c872f005a19bc037822f288e0c5c001864300ae004c317800f0d061a7c02392c71d9a1f9c32f897d1efd) (ReplayFast.packedGroup 4 0x43a00ec3b307763704a408fb28037003401780030026126492781d5068a04a4027813916de005e0068013068a00bc0a380030e7e1cf424e8493009e04e479c800500ca43146d6800f019603bc1438dc1008500565e780ed1c25004e006802f000612640098429249d004e0068013005e000c24c924f002e00542248072802f00340178003093203da00ac00d002e4fe2009c00d005e000c00d801700261b0c24c801c8027003401780030036005c24c8013002a0076224808c8037003400193f91542019a00ac00d000600bc9298aa1009a1274027802b156e012c02480048027003401780030926240c00b8aa100260054026822f01ea00ca00ac00d0e4e1904478803c8027004c0108aa280270034001895b005d000e006801300a2000c00b802f0e7e013c09c801502da02cc85d83d907ae0324018914b00450056006802f00061ce409f4013801a00bc0018017009e08341eb873f0165000e006802f00061cf404f40038a4e0034481804f00ba006c00990bb039a114c00a80c90006010401d84a4803700340278139004a016463d90c51206493c7f9867d2202040c772822f027a1af400e805300b617fc00d897d00ae4e62001c00d005e04e402790c5019211ec001849518e2011c0b6925b27ea3b92023c00d008242eca6c805900a6))) (q (ReplayFast.packedGroup 3 0x1cfc1a28493000a180407d8010800b003401780130e7a000c01c92ca80030034001802f0926004c39e8005000e00241a28029132a1cfc24e804f0272000479c806518f610bc00b400980aa0022000c007000a0004448800a800f0034017804500050016533800d001600141338890800b003401780030926004c39e800b01761cfc5508345018e095c00a804f016a0714064849d02723ce40078aa30d7e001407782871b8204640214005800a032c55b802d0036021c003401b82aa009a005c00d005e000c0098499249e07541a28129028e2a8439f873d093a124c027813900360fbc01680650016007401f8035003e) (q (ReplayFast.packedGroup 2 0xe00083611b3900060068001005e000c275800d00320ca2001c003006e003400081148007031455d400194ce00340098345181600340028001000600bc009873f0e7a0d1424c8493009e04e400390c518f6009407885ff04ce3812003c00d000600bc009873f093a03140324005801a0004001802f0026) (ReplayFast.packedGroup 0 0x31400080db000628b2000c001297d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38197 : (runProg 6 (evenMask 217) (s38197,get4 s38197 0) p38197).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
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
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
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
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h84 h90 h93 h95 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s38197 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3609,(R Z7741 u28 28),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R (R Z4859 u76 76) u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1885,(R Z5474 u107 107),Z1885,Z1885⟩,⟨Z2663,Z7051,Z2663,Z2663⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3806,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u93 Z1060 93),(R (R Z5064 u84 84) u107 107),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u121 Z2128 121),(R Z5697 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7203,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4127 u26 26) u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1224,(R (R (R Z5199 u26 26) u90 90) u107 107),Z1224,Z1224⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6130 u28 28),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨(R u121 Z2962 121),Z7416,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u30 Z664 30),(R Z4594 u107 107),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z5359 u26 26) u90 90) u100 100),(R (R (R Z1654 u94 94) u95 95) u128 128),(R (R (R Z1654 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2505 u104 104) u128 128),Z6702,(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,⟨Z3352,Z7565,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3649,(R (R Z7761 u28 28) u104 104),(R u65 Z24 65)⟩,⟨Z883,(R Z4886 u76 76),Z883,Z883⟩,⟨(R u102 Z1957 102),(R Z5588 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2679,(R Z7090 u104 104),Z2679,Z2679⟩⟩,⟨⟨(R u7 Z306 7),Z3840,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1106,(R (R (R Z5084 u26 26) u84 84) u90 90),Z1106,Z1106⟩,⟨Z2183,Z5771,Z2183,Z2183⟩,⟨Z2855,(R Z7243 u104 104),Z2855,Z2855⟩⟩,⟨⟨(R Z488 u76 76),(R Z4218 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1341,(R (R Z5249 u100 100) u107 107),Z1341,Z1341⟩,⟨(R u126 Z2386 126),Z6334,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨(R u57 Z3034 57),(R Z7463 u104 104),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z707 7),Z4698,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1706,(R (R (R Z5385 u26 26) u90 90) u107 107),Z1706,Z1706⟩,⟨(R u121 Z2550 121),Z6898,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3390,(R Z7596 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R Z7803 u104 104),(R u1 Z40 1)⟩,⟨(R Z938 u3 3),(R (R Z4939 u26 26) u90 90),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u7 Z1990 7),(R Z5621 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7133 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z327 71),Z3884,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1139 7),(R (R Z5132 u84 84) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,(R Z5806 u107 107),Z2245,Z2245⟩,⟨Z2877,Z7276,Z2877,Z2877⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4286 u26 26) u90 90),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1392 u95 95),Z5307,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2415,(R Z6430 u104 104),Z2415,Z2415⟩,⟨(R Z3118 u128 128),Z7497,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4765 u76 76) u84 84),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1770,(R (R Z5401 u26 26) u90 90),Z1770,Z1770⟩,⟨Z2608,Z6942,Z2608,Z2608⟩,⟨Z3449,(R Z7633 u28 28),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3761,Z7828,(R u4 Z155 4)⟩,⟨Z977,Z4987,Z977,Z977⟩,⟨(R Z2053 u38 38),(R Z5670 u100 100),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2761,(R Z7165 u104 104),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4014 u76 76) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1193,(R Z5175 u84 84),Z1193,Z1193⟩,⟨Z2261,Z5852,Z2261,Z2261⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7358 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩⟩,⟨⟨(R Z625 u29 29),Z4342,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5342 u26 26) u90 90),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨(R Z2453 u107 107),(R Z6562 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R Z7534 u95 95) u104 104),(R (R (R Z3260 u95 95) u125 125) u128 128),(R (R (R Z3260 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z794,(R (R (R Z4796 u26 26) u76 76) u90 90),Z794,Z794⟩,⟨Z1821,(R (R Z5417 u26 26) u90 90),Z1821,Z1821⟩,⟨Z2644,Z7012,Z2644,Z2644⟩,⟨Z3519,Z7708,Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7745 u28 28),(R u1 Z12 1)⟩,⟨(R u65 Z845 65),(R Z4866 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1897,Z5482,Z1897,Z1897⟩,⟨Z2667,Z7069,Z2667,Z2667⟩⟩,⟨⟨Z268,Z3821,Z268,Z268⟩,⟨Z1076,(R Z5070 u84 84),Z1076,Z1076⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5701 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2830,(R Z7210 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4154 u84 84) u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1231 u84 84),(R (R Z5203 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2332,Z6158,Z2332,Z2332⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7421,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z680,(R Z4611 u107 107),Z680,Z680⟩,⟨(R u1 Z1663 1),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2515 57),Z6886,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3359,Z7581,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3665,(R Z7766 u28 28),(R u65 Z28 65)⟩,⟨Z897,(R Z4895 u76 76),Z897,Z897⟩,⟨(R u102 Z1969 102),(R Z5594 u100 100),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2683,(R Z7097 u28 28),Z2683,Z2683⟩⟩,⟨⟨(R u7 Z314 7),Z3860,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1114,(R (R Z5090 u84 84) u100 100),Z1114,Z1114⟩,⟨Z2194,Z5779,Z2194,Z2194⟩,⟨Z2860,(R (R Z7252 u28 28) u104 104),Z2860,Z2860⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4255 u26 26) u90 90),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1364 u28 28),(R Z5255 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6362 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨(R u121 Z3055 121),Z7470,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z716 7),Z4727,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1732,(R (R (R Z5389 u26 26) u90 90) u107 107),Z1732,Z1732⟩,⟨(R (R Z2582 u54 54) u58 58),Z6905,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3417,Z7608,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R Z7810 u104 104),(R u1 Z45 1)⟩,⟨(R Z943 u3 3),(R (R Z4944 u26 26) u90 90),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u7 Z1996 7),Z5634,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2719,(R (R Z7140 u95 95) u104 104),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z331 71),Z3915,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1146 7),(R (R Z5137 u84 84) u100 100),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2249,Z5821,Z2249,Z2249⟩,⟨Z2888,(R Z7285 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4295 u26 26) u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5315 u26 26) u90 90) u100 100),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2429,(R Z6454 u28 28),Z2429,Z2429⟩,⟨(R u126 Z3204 126),Z7505,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z770,(R Z4776 u76 76),Z770,Z770⟩,⟨(R Z1787 u3 3),(R (R Z5405 u26 26) u90 90),(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2619,(R Z6961 u28 28),Z2619,Z2619⟩,⟨Z3475,(R Z7648 u28 28),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z160 4),Z3776,(R Z7843 u104 104),(R u4 Z160 4)⟩,⟨(R u4 Z986 4),(R Z5000 u100 100),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2086 57),(R (R Z5676 u100 100) u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2769 u125 125),Z7169,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4030 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1198,(R Z5181 u84 84),Z1198,Z1198⟩,⟨(R (R Z2289 u100 100) u107 107),Z5860,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨(R u57 Z2940 57),Z7375,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u93 Z635 93),Z4359,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R Z1574 u29 29),(R (R Z5346 u26 26) u90 90),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2463,(R Z6610 u104 104),Z2463,Z2463⟩,⟨Z3319,(R Z7541 u104 104),Z3319,Z3319⟩⟩,⟨⟨Z804,(R Z4834 u76 76),Z804,Z804⟩,⟨(R u4 Z1825 4),(R Z5447 u100 100),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2648,(R Z7027 u104 104),Z2648,Z2648⟩,⟨Z3525,Z7716,Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R (R Z7749 u28 28) u104 104),(R u1 Z16 1)⟩,⟨(R u65 Z853 65),(R (R Z4872 u76 76) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u102 Z1902 102),Z5491,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2671,Z7078,Z2671,Z2671⟩⟩,⟨⟨(R u102 Z288 102),Z3826,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u30 Z1081 30),(R (R (R Z5075 u26 26) u84 84) u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5706 u100 100),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2840,Z7216,Z2840,Z2840⟩⟩,⟨⟨Z447,(R Z4172 u84 84),Z447,Z447⟩,⟨Z1235,(R (R Z5207 u26 26) u90 90),Z1235,Z1235⟩,⟨(R Z2344 u125 125),Z6202,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u57 Z3020 57),(R (R Z7444 u28 28) u95 95),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z691,Z4639,Z691,Z691⟩,⟨(R u65 Z1692 65),(R (R Z5377 u26 26) u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2522 57),Z6890,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3376,(R (R Z7588 u28 28) u95 95),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3691,(R (R Z7777 u95 95) u104 104),(R u65 Z32 65)⟩,⟨(R Z913 u84 84),(R (R Z4909 u84 84) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5608 u107 107),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2689,Z7106,Z2689,Z2689⟩⟩,⟨⟨(R u71 Z318 71),Z3864,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1124 u94 94),(R Z5119 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2207,Z5785,Z2207,Z2207⟩,⟨Z2866,(R Z7258 u95 95),Z2866,Z2866⟩⟩,⟨⟨Z500,(R (R (R Z4266 u26 26) u90 90) u100 100),Z500,Z500⟩,⟨Z1375,Z5273,Z1375,Z1375⟩,⟨Z2403,Z6386,Z2403,Z2403⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7481 u104 104),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),(R Z4746 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u102 Z1744 102),(R (R Z5393 u26 26) u90 90),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2589,Z6917,Z2589,Z2589⟩,⟨Z3427,Z7616,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3737,Z7815,(R u65 Z69 65)⟩,⟨(R Z964 u84 84),(R (R Z4948 u26 26) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2019 71),Z5640,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7152,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z335 4) 7),(R (R Z3978 u76 76) u84 84),(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R u71 Z1161 71),(R Z5154 u84 84),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2253,Z5839,Z2253,Z2253⟩,⟨(R Z2901 u54 54),(R Z7297 u28 28),(R Z2901 u54 54),(R Z2901 u54 54)⟩⟩,⟨⟨Z553,(R (R Z4303 u26 26) u90 90),Z553,Z553⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5320 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2437,Z6506,Z2437,Z2437⟩,⟨Z3211,Z7518,Z3211,Z3211⟩⟩,⟨⟨Z777,(R (R (R (R Z4787 u26 26) u76 76) u90 90) u100 100),Z777,Z777⟩,⟨Z1803,(R (R Z5409 u26 26) u90 90),Z1803,Z1803⟩,⟨Z2632,Z6985,Z2632,Z2632⟩,⟨Z3498,(R Z7691 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),Z3784,(R Z7848 u104 104),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1044 u29 29),(R Z5021 u107 107),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u57 Z2097 57),(R Z5680 u100 100),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z2803 126),(R Z7183 u104 104),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4040 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1205,(R Z5186 u84 84),Z1205,Z1205⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6030,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,⟨(R u121 Z2949 121),Z7396,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z647,(R (R Z4478 u100 100) u107 107),Z647,Z647⟩,⟨(R Z1579 u29 29),(R (R Z5350 u26 26) u90 90),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6638,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3326,Z7549,Z3326,Z3326⟩⟩,⟨⟨Z808,(R (R Z4841 u76 76) u100 100),Z808,Z808⟩,⟨Z1830,(R Z5451 u100 100),Z1830,Z1830⟩,⟨Z2655,Z7035,Z2655,Z2655⟩,⟨Z3546,Z7729,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,(R Z7753 u28 28),(R u65 Z20 65)⟩,⟨Z864,(R Z4882 u76 76),Z864,Z864⟩,⟨Z1914,Z5502,Z1914,Z1914⟩,⟨Z2675,Z7083,Z2675,Z2675⟩⟩,⟨⟨(R u102 Z293 102),Z3830,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u30 Z1093 30),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2173,(R Z5757 u107 107),Z2173,Z2173⟩,⟨Z2851,Z7223,Z2851,Z2851⟩⟩,⟨⟨(R Z465 u26 26),(R (R Z4190 u26 26) u90 90),(R Z465 u26 26),(R Z465 u26 26)⟩,⟨(R u121 Z1276 121),Z5219,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2377 126),(R Z6254 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨(R u57 Z3030 57),(R Z7452 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z702 u94 94),Z4671,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1700 65),(R (R Z5381 u26 26) u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2542 121),Z6894,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3384,(R (R Z7592 u28 28) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3708,(R Z7798 u104 104),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R Z4918 u84 84),Z917,Z917⟩,⟨(R u7 Z1981 7),Z5614,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2697,Z7126,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z322 71),Z3880,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1129,(R Z5125 u84 84),Z1129,Z1129⟩,⟨Z2213,(R Z5794 u107 107),Z2213,Z2213⟩,⟨Z2873,Z7272,Z2873,Z2873⟩⟩,⟨⟨(R Z515 u3 3),(R (R Z4276 u26 26) u90 90),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R Z1388 u95 95),(R Z5281 u107 107),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2407,Z6402,Z2407,Z2407⟩,⟨Z3105,Z7490,Z3105,Z3105⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4755 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1757 102),(R (R Z5397 u26 26) u90 90),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2599,Z6928,Z2599,Z2599⟩,⟨Z3443,Z7627,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3756,(R Z7824 u104 104),(R u71 (R u65 Z125 65) 71)⟩,⟨Z969,Z4964,Z969,Z969⟩,⟨(R Z2024 u104 104),Z5652,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2745 u61 61),Z7156,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 (R u4 Z339 4) 7),(R Z3990 u76 76),(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨(R u71 Z1174 71),(R Z5169 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2257,Z5845,Z2257,Z2257⟩,⟨Z2911,Z7352,Z2911,Z2911⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4311 u26 26) u90 90),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R Z5324 u26 26) u90 90),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1497 93) u94 94) u95 95) u125 125)⟩,⟨(R Z2449 u107 107),(R Z6542 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7526 u28 28) u104 104),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z783,(R (R (R Z4792 u26 26) u76 76) u90 90),Z783,Z783⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5413 u26 26) u90 90),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2637,(R (R Z6996 u28 28) u104 104),Z2637,Z2637⟩,⟨Z3505,(R Z7698 u95 95),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3799,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u93 Z1051 93),Z5039,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u121 Z2115 121),(R Z5691 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7197 u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4059 u26 26) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1212,(R (R Z5193 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2310,Z6094,Z2310,Z2310⟩,⟨(R u121 Z2955 121),Z7407,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4500 u100 100),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1614,(R (R (R Z5355 u26 26) u90 90) u100 100),Z1614,Z1614⟩,⟨Z2493,(R Z6682 u104 104),Z2493,Z2493⟩,⟨Z3337,(R Z7559 u104 104),Z3337,Z3337⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4845 u76 76) u100 100),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1836 4),Z5469,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2659,(R Z7043 u28 28),Z2659,Z2659⟩,⟨Z3574,(R (R Z7737 u28 28) u95 95),Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3610,(R Z7742 u28 28),(R u1 Z5 1)⟩,⟨(R u1 Z828 1),(R Z4861 u76 76),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1893 u38 38),(R Z5475 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2664,(R Z7058 u28 28),Z2664,Z2664⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3808,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u93 Z1064 93),(R Z5066 u84 84),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z2131 u107 107),(R Z5698 u100 100),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z2825,Z7204,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R Z4130 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,(R (R Z5200 u26 26) u90 90),Z1228,Z1228⟩,⟨(R Z2321 u61 61),(R Z6134 u95 95),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u121 Z2963 121),(R Z7418 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u30 Z666 30),(R Z4595 u107 107),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z5360 u26 26) u90 90) u100 100),(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R (R Z1655 u94 94) u95 95) u128 128)⟩,⟨(R (R Z2506 u104 104) u128 128),Z6710,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3353,Z7566,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3651,(R Z7763 u28 28),(R u65 Z25 65)⟩,⟨(R Z885 u26 26),(R Z4888 u76 76),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1959 102),(R (R Z5589 u100 100) u107 107),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2680,Z7091,Z2680,Z2680⟩⟩,⟨⟨(R u7 Z308 7),Z3854,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1108,(R (R (R Z5085 u26 26) u84 84) u90 90),Z1108,Z1108⟩,⟨Z2185,Z5772,Z2185,Z2185⟩,⟨Z2856,Z7245,Z2856,Z2856⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R Z4219 u107 107),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1358,(R Z5250 u100 100),Z1358,Z1358⟩,⟨(R u126 (R u102 Z2388 102) 126),Z6342,(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,⟨(R u121 Z3045 121),Z7464,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u7 Z710 7),Z4710,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1712,(R (R (R Z5386 u26 26) u90 90) u107 107),Z1712,Z1712⟩,⟨(R u121 Z2551 121),Z6899,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3412,(R Z7598 u95 95),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,Z7806,(R u1 Z41 1)⟩,⟨(R Z940 u3 3),(R (R (R Z4940 u26 26) u90 90) u100 100),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u7 Z1992 7),(R Z5623 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z7135 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z328 71),Z3885,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1141 7),(R (R Z5133 u84 84) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,(R Z5809 u107 107),Z2246,Z2246⟩,⟨Z2878,(R Z7278 u104 104),Z2878,Z2878⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4287 u26 26) u90 90),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1393 u95 95),Z5309,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2417,Z6438,Z2417,Z2417⟩,⟨(R Z3119 u128 128),Z7498,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨Z758,(R (R (R Z4768 u26 26) u76 76) u90 90),Z758,Z758⟩,⟨Z1771,(R (R Z5402 u26 26) u90 90),Z1771,Z1771⟩,⟨Z2611,Z6952,Z2611,Z2611⟩,⟨Z3469,Z7636,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3762,Z7829,(R u4 Z156 4)⟩,⟨(R u4 Z980 4),Z4988,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2054 u38 38),(R (R Z5672 u100 100) u107 107),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2764,(R Z7166 u104 104),Z2764,Z2764⟩⟩,⟨⟨(R u7 Z344 7),(R Z4022 u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,(R Z5176 u84 84),Z1194,Z1194⟩,⟨Z2262,Z5854,Z2262,Z2262⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7361 u28 28),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩⟩,⟨⟨(R u93 Z628 93),Z4343,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩,⟨(R (R (R Z3261 u95 95) u125 125) u128 128),(R Z7535 u95 95),(R (R (R Z3261 u95 95) u125 125) u128 128),(R (R (R Z3261 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z798,(R (R (R Z4797 u26 26) u76 76) u90 90),Z798,Z798⟩,⟨(R u4 Z1822 4),(R Z5431 u100 100),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2645,(R Z7017 u104 104),Z2645,Z2645⟩,⟨Z3521,(R Z7713 u104 104),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3615,(R Z7746 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z847 65),(R (R Z4868 u76 76) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1898 102),Z5484,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2668,(R Z7072 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R Z269 u38 38),Z3823,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1077,(R Z5071 u84 84),Z1077,Z1077⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5702 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2832,Z7211,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),(R Z4162 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1232,(R (R Z5204 u26 26) u90 90),Z1232,Z1232⟩,⟨Z2334,Z6162,Z2334,Z2334⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7427,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z682,Z4623,Z682,Z682⟩,⟨(R u1 Z1666 1),(R (R Z5374 u26 26) u90 90),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2516 57),Z6887,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3372,(R Z7583 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3670,(R Z7768 u28 28),(R u65 Z29 65)⟩,⟨Z909,(R Z4899 u76 76),Z909,Z909⟩,⟨(R (R u102 Z1971 102) u104 104),(R Z5595 u100 100),(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2684,Z7100,Z2684,Z2684⟩⟩,⟨⟨(R u7 Z315 7),Z3861,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1115,(R Z5095 u84 84),Z1115,Z1115⟩,⟨Z2196,Z5780,Z2196,Z2196⟩,⟨Z2862,(R Z7253 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z493,(R (R Z4262 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1366 u28 28),(R Z5257 u100 100),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u126 (R u102 Z2394 102) 126),(R Z6366 u95 95),(R u126 (R u102 Z2394 102) 126),(R u126 (R u102 Z2394 102) 126)⟩,⟨(R u121 Z3057 121),Z7471,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4733 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1734 u38 38),(R (R Z5390 u26 26) u90 90),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2584 u58 58),Z6906,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3422,Z7612,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3732,(R Z7811 u104 104),(R u65 Z66 65)⟩,⟨Z954,(R (R Z4945 u26 26) u90 90),Z954,Z954⟩,⟨(R u7 Z1997 7),Z5635,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2731,Z7145,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z332 71),(R Z3939 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1148 7),(R (R Z5148 u84 84) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z5827,Z2250,Z2250⟩,⟨Z2897,Z7287,Z2897,Z2897⟩⟩,⟨⟨Z547,(R (R Z4298 u26 26) u90 90),Z547,Z547⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5317 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2430,Z6466,Z2430,Z2430⟩,⟨(R u126 Z3205 126),Z7508,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z771,(R Z4783 u76 76),Z771,Z771⟩,⟨(R Z1788 u3 3),(R (R Z5406 u26 26) u90 90),(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2620,Z6964,Z2620,Z2620⟩,⟨Z3489,Z7660,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3778,(R Z7844 u104 104),(R u4 Z161 4)⟩,⟨(R u4 Z989 4),(R Z5012 u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u57 Z2089 57),(R (R Z5677 u100 100) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2770 u125 125),Z7171,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4034 u76 76),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1200,(R Z5182 u84 84),Z1200,Z1200⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z5866,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,⟨(R u57 Z2941 57),(R Z7390 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4367,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1575 u29 29),(R (R Z5347 u26 26) u90 90),(R Z1575 u29 29),(R Z1575 u29 29)⟩,⟨Z2472,Z6614,Z2472,Z2472⟩,⟨Z3321,Z7544,Z3321,Z3321⟩⟩,⟨⟨(R Z805 u76 76),(R Z4835 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u4 Z1827 4),(R Z5448 u100 100),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2649,(R Z7030 u104 104),Z2649,Z2649⟩,⟨Z3528,(R Z7723 u104 104),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3633,(R Z7750 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z854 65),(R (R Z4874 u76 76) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1903 102),Z5492,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2672,Z7079,Z2672,Z2672⟩⟩,⟨⟨(R u102 Z289 102),Z3827,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1082,(R (R (R (R Z5076 u26 26) u84 84) u90 90) u100 100),Z1082,Z1082⟩,⟨Z2164,(R Z5707 u100 100),Z2164,Z2164⟩,⟨Z2848,(R Z7217 u28 28),Z2848,Z2848⟩⟩,⟨⟨Z453,(R Z4176 u84 84),Z453,Z453⟩,⟨(R u57 Z1250 57),(R Z5210 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2345 u125 125),Z6206,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u57 Z3021 57),(R Z7446 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z693,Z4654,Z693,Z693⟩,⟨(R u65 Z1694 65),(R (R Z5378 u26 26) u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2535 121),(R Z6891 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R Z7778 u95 95),(R u65 Z33 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4911 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u102 Z1975 102),Z5609,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2691,Z7107,Z2691,Z2691⟩⟩,⟨⟨(R u71 Z319 71),Z3866,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1126 u94 94),(R Z5120 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2209,Z5787,Z2209,Z2209⟩,⟨Z2868,Z7265,Z2868,Z2868⟩⟩,⟨⟨Z503,(R (R (R Z4267 u26 26) u90 90) u100 100),Z503,Z503⟩,⟨Z1376,Z5274,Z1376,Z1376⟩,⟨Z2404,Z6390,Z2404,Z2404⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7483,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4747 u76 76),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,(R (R Z5394 u26 26) u90 90),Z1746,Z1746⟩,⟨Z2590,(R Z6922 u28 28),Z2590,Z2590⟩,⟨Z3428,(R Z7623 u104 104),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3738,Z7816,(R u65 Z70 65)⟩,⟨(R Z966 u84 84),(R (R Z4949 u26 26) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2021 71),Z5645,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7153 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),(R Z3982 u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1165 71),(R Z5155 u84 84),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2254,Z5840,Z2254,Z2254⟩,⟨(R (R Z2904 u54 54) u64 64),Z7300,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4306 u26 26) u90 90),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u93 Z1490 93),(R (R Z5321 u26 26) u90 90),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2441,(R Z6514 u104 104),Z2441,Z2441⟩,⟨Z3231,Z7520,Z3231,Z3231⟩⟩,⟨⟨Z779,(R (R (R Z4789 u26 26) u76 76) u90 90),Z779,Z779⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5410 u26 26) u90 90),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2633,Z6988,Z2633,Z2633⟩,⟨Z3500,(R Z7693 u28 28),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),Z3786,Z7849,(R u4 (R Z166 u3 3) 4)⟩,⟨Z1046,(R Z5027 u107 107),Z1046,Z1046⟩,⟨(R u57 Z2099 57),(R Z5681 u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7188,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4042 u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1207,(R Z5189 u84 84),Z1207,Z1207⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6062 u28 28),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨(R u121 Z2951 121),Z7398,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z652,(R Z4486 u100 100),Z652,Z652⟩,⟨Z1606,(R (R Z5351 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2481,Z6646,Z2481,Z2481⟩,⟨Z3327,Z7550,Z3327,Z3327⟩⟩,⟨⟨(R Z809 u76 76),(R (R Z4842 u76 76) u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u4 Z1831 4),(R Z5452 u100 100),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2656,Z7038,Z2656,Z2656⟩,⟨Z3547,Z7731,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,(R (R Z7754 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z868,(R Z4883 u76 76),Z868,Z868⟩,⟨Z1923,Z5504,Z1923,Z1923⟩,⟨Z2676,Z7084,Z2676,Z2676⟩⟩,⟨⟨Z294,Z3833,Z294,Z294⟩,⟨(R Z1099 u54 54),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2175,(R Z5758 u107 107),Z2175,Z2175⟩,⟨Z2852,Z7224,Z2852,Z2852⟩⟩,⟨⟨Z473,(R (R Z4191 u26 26) u90 90),Z473,Z473⟩,⟨(R u121 Z1277 121),(R Z5235 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),Z6266,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨(R u57 Z3031 57),(R Z7454 u95 95),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z703 u94 94),Z4679,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1701 65),(R (R (R Z5382 u26 26) u90 90) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2544 121),Z6895,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3385,(R Z7593 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3710,Z7799,(R u4 (R u1 Z37 1) 4)⟩,⟨Z921,(R Z4919 u84 84),Z921,Z921⟩,⟨(R u7 Z1984 7),Z5615,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2703,Z7127,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z324 71),Z3881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1132 7),(R (R Z5128 u84 84) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,(R Z5796 u107 107),Z2242,Z2242⟩,⟨Z2874,(R Z7273 u104 104),Z2874,Z2874⟩⟩,⟨⟨(R Z518 u3 3),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R Z1389 u95 95),(R Z5282 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2408,Z6406,Z2408,Z2408⟩,⟨Z3106,(R Z7491 u28 28),Z3106,Z3106⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1758,(R (R Z5398 u26 26) u90 90),Z1758,Z1758⟩,⟨Z2602,Z6929,Z2602,Z2602⟩,⟨Z3445,Z7628,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3758,(R Z7825 u104 104),(R u71 (R u65 Z126 65) 71)⟩,⟨Z971,(R Z4979 u100 100),Z971,Z971⟩,⟨Z2047,(R (R Z5663 u100 100) u107 107),Z2047,Z2047⟩,⟨Z2749,(R Z7158 u104 104),Z2749,Z2749⟩⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R Z3998 u76 76),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1182,(R Z5170 u84 84),Z1182,Z1182⟩,⟨Z2258,Z5846,Z2258,Z2258⟩,⟨Z2917,(R Z7354 u28 28),Z2917,Z2917⟩⟩,⟨⟨Z599,(R Z4322 u100 100),Z599,Z599⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R Z5325 u26 26) u90 90),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R Z2450 u107 107),(R (R Z6550 u28 28) u104 104),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3254,(R Z7527 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z784,(R (R (R Z4793 u26 26) u76 76) u90 90),Z784,Z784⟩,⟨(R Z1817 u107 107),(R (R Z5414 u26 26) u90 90),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2640,(R Z6997 u28 28),Z2640,Z2640⟩,⟨Z3506,(R Z7701 u95 95),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3801,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u93 Z1054 93),Z5048,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u121 Z2117 121),(R Z5692 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z2813 126),Z7198,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4060 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1217,(R (R Z5195 u26 26) u90 90),Z1217,Z1217⟩,⟨(R (R Z2316 u46 46) u61 61),Z6114,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u121 Z2956 121),Z7409,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z657,(R Z4511 u100 100),Z657,Z657⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R (R Z5356 u26 26) u90 90) u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6686 u104 104),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3339,Z7561,Z3339,Z3339⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4846 u76 76) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u4 Z1837 4),Z5470,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2660,Z7046,Z2660,Z2660⟩,⟨Z3575,(R (R Z7738 u28 28) u95 95),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3611,(R (R Z7743 u28 28) u104 104),(R u1 Z6 1)⟩,⟨(R u65 Z840 65),(R Z4864 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1894 u38 38),(R Z5476 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2665,Z7064,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3809,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u93 Z1067 93),(R Z5067 u84 84),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2136,(R Z5699 u100 100),Z2136,Z2136⟩,⟨Z2826,(R Z7206 u95 95),Z2826,Z2826⟩⟩,⟨⟨(R u65 Z427 65),(R Z4131 u84 84),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1229 u84 84),(R (R Z5201 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2325,Z6142,Z2325,Z2325⟩,⟨(R (R u121 Z2964 121) u125 125),Z7419,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u30 Z669 30),(R Z4599 u107 107),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z5361 u26 26) u90 90) u100 100),(R (R (R Z1656 u94 94) u95 95) u128 128),(R (R (R Z1656 u94 94) u95 95) u128 128)⟩,⟨(R u57 Z2509 57),Z6884,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3661,(R Z7764 u28 28),(R u65 Z26 65)⟩,⟨Z887,(R Z4889 u76 76),Z887,Z887⟩,⟨(R u102 Z1960 102),(R Z5591 u100 100),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨Z2681,Z7093,Z2681,Z2681⟩⟩,⟨⟨(R u7 Z309 7),Z3858,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1109,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1109,Z1109⟩,⟨Z2187,Z5775,Z2187,Z2187⟩,⟨Z2858,(R Z7249 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z4231,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1362 u28 28),(R Z5252 u100 100),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u126 Z2390 126),Z6350,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨(R u121 Z3046 121),Z7465,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z713 7),Z4711,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R (R (R Z5387 u26 26) u90 90) u107 107),Z1720,Z1720⟩,⟨Z2560,Z6900,Z2560,Z2560⟩,⟨Z3413,Z7605,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R Z7808 u104 104),(R u1 Z42 1)⟩,⟨(R Z941 u3 3),(R (R Z4942 u26 26) u90 90),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u7 Z1993 7),Z5629,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7136 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z329 71),(R Z3895 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1143 7),(R (R Z5135 u84 84) u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2247,(R Z5816 u107 107),Z2247,Z2247⟩,⟨Z2884,(R Z7283 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4290 u26 26) u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1427,Z5311,Z1427,Z1427⟩,⟨Z2418,Z6442,Z2418,Z2418⟩,⟨(R Z3120 u128 128),Z7499,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z761,(R (R Z4772 u76 76) u100 100),Z761,Z761⟩,⟨Z1773,(R (R Z5403 u26 26) u90 90),Z1773,Z1773⟩,⟨Z2612,Z6955,Z2612,Z2612⟩,⟨Z3471,Z7639,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3763,Z7831,(R u4 Z158 4)⟩,⟨(R u4 Z982 4),(R Z4995 u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2055,(R (R Z5673 u100 100) u107 107),Z2055,Z2055⟩,⟨(R Z2766 u125 125),Z7167,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4023 u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1195,(R Z5178 u84 84),Z1195,Z1195⟩,⟨Z2264,Z5855,Z2264,Z2264⟩,⟨(R (R Z2930 u104 104) u128 128),Z7370,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨(R u93 Z631 93),Z4347,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1560,(R (R Z5344 u26 26) u90 90),Z1560,Z1560⟩,⟨Z2459,(R Z6594 u95 95),Z2459,Z2459⟩,⟨Z3317,(R Z7536 u95 95),Z3317,Z3317⟩⟩,⟨⟨Z799,(R (R (R Z4798 u26 26) u76 76) u90 90),Z799,Z799⟩,⟨Z1823,Z5441,Z1823,Z1823⟩,⟨Z2646,Z7018,Z2646,Z2646⟩,⟨Z3522,Z7714,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3619,(R Z7747 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z849 65),(R (R Z4869 u76 76) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1899 102),Z5486,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2669,Z7075,Z2669,Z2669⟩⟩,⟨⟨(R Z270 u38 38),Z3824,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u30 Z1078 30),(R Z5072 u84 84),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R Z2160 u58 58),(R Z5703 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z2836,Z7212,Z2836,Z2836⟩⟩,⟨⟨Z436,(R Z4163 u84 84),Z436,Z436⟩,⟨(R Z1233 u84 84),(R (R Z5205 u26 26) u90 90),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2336,Z6166,Z2336,Z2336⟩,⟨Z3018,Z7437,Z3018,Z3018⟩⟩,⟨⟨Z683,Z4627,Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5375 u26 26) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6888,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3373,Z7584,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3689,(R Z7769 u95 95),(R u65 Z30 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4905 u26 26) u84 84) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5596 u100 100),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2685,(R Z7102 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u7 Z316 7),Z3862,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1118,(R Z5097 u84 84),Z1118,Z1118⟩,⟨Z2198,Z5782,Z2198,Z2198⟩,⟨Z2863,(R Z7254 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z496,(R (R Z4263 u26 26) u90 90),Z496,Z496⟩,⟨Z1369,(R Z5268 u107 107),Z1369,Z1369⟩,⟨Z2401,Z6374,Z2401,Z2401⟩,⟨(R u121 Z3059 121),Z7472,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z4735 u26 26) u76 76) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1735 u38 38),(R (R Z5391 u26 26) u90 90),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6910,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3424,(R Z7613 u104 104),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3733,Z7812,(R u65 Z67 65)⟩,⟨Z958,(R (R Z4946 u26 26) u90 90),Z958,Z958⟩,⟨(R u71 Z2016 71),Z5636,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2735,(R Z7147 u104 104),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z333 71),Z3947,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1149 7),(R Z5150 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2251,Z5830,Z2251,Z2251⟩,⟨(R (R Z2899 u54 54) u64 64),Z7289,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4299 u26 26) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z5318 u26 26) u90 90) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2431,(R Z6474 u104 104),Z2431,Z2431⟩,⟨(R u126 Z3207 126),(R Z7512 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z773,(R (R (R Z4784 u26 26) u76 76) u90 90),Z773,Z773⟩,⟨(R Z1790 u3 3),(R (R Z5407 u26 26) u90 90),(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2623,Z6975,Z2623,Z2623⟩,⟨Z3491,(R Z7668 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),Z3780,(R Z7846 u104 104),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z992 u28 28),Z5013,(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u57 Z2093 57),(R (R Z5678 u100 100) u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z2771 u125 125),Z7172,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z387,(R Z4038 u76 76),Z387,Z387⟩,⟨Z1201,(R Z5184 u84 84),Z1201,Z1201⟩,⟨(R (R Z2291 u76 76) u107 107),Z5870,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨(R u57 Z2945 57),Z7392,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4422 u100 100),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1577 u29 29),(R (R Z5348 u26 26) u90 90),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6622,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3322,(R Z7547 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4839 u76 76) u100 100),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u4 Z1828 4),(R Z5449 u100 100),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2651,Z7031,Z2651,Z2651⟩,⟨Z3534,(R Z7725 u104 104),Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3635,(R Z7751 u28 28),(R (R u1 Z18 1) u3 3)⟩,⟨(R u65 Z856 65),(R (R Z4875 u76 76) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1905 102),Z5498,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2673,Z7080,Z2673,Z2673⟩⟩,⟨⟨(R u102 Z291 102),Z3828,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u30 Z1087 30),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2166,(R Z5753 u107 107),Z2166,Z2166⟩,⟨Z2849,Z7220,Z2849,Z2849⟩⟩,⟨⟨(R Z461 u26 26),(R Z4182 u84 84),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u57 Z1251 57),Z5214,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2346 u125 125),Z6222,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u57 Z3022 57),(R Z7449 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z699 u94 94),Z4666,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1695 65),(R (R Z5379 u26 26) u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2538 121),(R Z6892 u95 95),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3380,(R Z7590 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,(R Z7780 u95 95),(R u65 Z34 65)⟩,⟨(R Z915 u90 90),(R Z4914 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5610,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨Z2693,(R Z7118 u28 28),Z2693,Z2693⟩⟩,⟨⟨(R u71 Z320 71),Z3868,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1127 u94 94),(R Z5121 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2210,Z5788,Z2210,Z2210⟩,⟨Z2869,(R Z7267 u104 104),Z2869,Z2869⟩⟩,⟨⟨Z509,(R (R Z4274 u26 26) u90 90),Z509,Z509⟩,⟨Z1381,Z5276,Z1381,Z1381⟩,⟨Z2405,Z6394,Z2405,Z2405⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7486,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4748 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u102 Z1755 102),(R (R Z5395 u26 26) u90 90),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2596,Z6925,Z2596,Z2596⟩,⟨Z3430,(R Z7625 u104 104),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3739,Z7819,(R u65 Z71 65)⟩,⟨(R Z967 u84 84),(R (R Z4950 u26 26) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2022 71),Z5649,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7154,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z3986 u26 26) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1167 71),(R (R Z5158 u84 84) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2255,Z5842,Z2255,Z2255⟩,⟨Z2905,Z7303,Z2905,Z2905⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4307 u26 26) u90 90),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R Z5322 u26 26) u90 90),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1495 93) u94 94) u95 95) u125 125)⟩,⟨Z2443,Z6526,Z2443,Z2443⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7522 u28 28) u95 95),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z780,(R (R (R (R Z4790 u26 26) u76 76) u90 90) u107 107),Z780,Z780⟩,⟨(R Z1814 u100 100),(R (R Z5411 u26 26) u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2634,Z6991,Z2634,Z2634⟩,⟨Z3501,(R Z7695 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z194,Z3787,Z7850,Z194⟩,⟨(R Z1047 u29 29),Z5037,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u57 Z2100 57),(R Z5686 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z2807 126),(R Z7192 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4046 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1208,(R Z5190 u84 84),Z1208,Z1208⟩,⟨Z2295,Z6074,Z2295,Z2295⟩,⟨(R u121 Z2952 121),(R Z7402 u95 95),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z653,(R Z4494 u100 100),Z653,Z653⟩,⟨(R u30 Z1608 30),(R (R (R Z5353 u26 26) u90 90) u100 100),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2484,Z6650,Z2484,Z2484⟩,⟨Z3328,(R Z7557 u104 104),Z3328,Z3328⟩⟩,⟨⟨(R Z810 u76 76),(R (R Z4843 u76 76) u100 100),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u4 Z1833 4),(R Z5453 u100 100),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2657,Z7039,Z2657,Z2657⟩,⟨Z3550,(R (R Z7734 u28 28) u95 95),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,(R (R Z7759 u28 28) u104 104),(R u65 Z22 65)⟩,⟨Z871,(R Z4884 u76 76),Z871,Z871⟩,⟨(R u102 Z1955 102),Z5505,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2677,(R Z7086 u95 95),Z2677,Z2677⟩⟩,⟨⟨(R u7 Z302 7),Z3835,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1103,(R (R (R Z5082 u26 26) u84 84) u90 90),Z1103,Z1103⟩,⟨Z2177,(R Z5759 u107 107),Z2177,Z2177⟩,⟨Z2853,Z7227,Z2853,Z2853⟩⟩,⟨⟨Z484,(R (R Z4192 u26 26) u90 90),Z484,Z484⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5239,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6310 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨(R u57 Z3032 57),(R Z7458 u95 95),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z704 u94 94),Z4682,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1703 65),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2547 121),(R Z6896 u104 104),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3712,Z7800,(R u4 (R u1 Z38 1) 4)⟩,⟨Z926,(R (R Z4921 u26 26) u90 90),Z926,Z926⟩,⟨(R u7 Z1986 7),Z5616,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2713 u100 100),(R Z7130 u28 28),(R Z2713 u100 100),(R Z2713 u100 100)⟩⟩,⟨⟨(R u71 Z325 71),Z3882,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2243,(R Z5799 u107 107),Z2243,Z2243⟩,⟨Z2875,Z7274,Z2875,Z2875⟩⟩,⟨⟨(R Z519 u3 3),(R (R (R Z4279 u26 26) u90 90) u107 107),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R Z1390 u95 95),Z5286,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2411,(R Z6410 u28 28),Z2411,Z2411⟩,⟨Z3107,Z7494,Z3107,Z3107⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4761 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),(R (R Z5399 u26 26) u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2605,(R Z6936 u28 28),Z2605,Z2605⟩,⟨Z3446,Z7629,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3759,(R Z7826 u104 104),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u4 Z973 4),Z4985,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2050,(R Z5665 u100 100),Z2050,Z2050⟩,⟨Z2755,(R Z7163 u104 104),Z2755,Z2755⟩⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R Z4002 u76 76) u100 100),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1189,(R Z5171 u84 84),Z1189,Z1189⟩,⟨Z2259,Z5847,Z2259,Z2259⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7355 u28 28),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4334 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R Z5326 u26 26) u90 90),(R (R (R u93 Z1499 93) u95 95) u125 125),(R (R (R u93 Z1499 93) u95 95) u125 125)⟩,⟨Z2451,(R Z6554 u28 28),Z2451,Z2451⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7529 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨Z787,(R (R (R Z4794 u26 26) u76 76) u90 90),Z787,Z787⟩,⟨Z1819,(R (R Z5415 u26 26) u90 90),Z1819,Z1819⟩,⟨Z2642,(R Z7002 u95 95),Z2642,Z2642⟩,⟨Z3510,Z7705,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3803,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1056,(R (R (R Z5057 u26 26) u84 84) u90 90),Z1056,Z1056⟩,⟨(R u121 Z2119 121),(R Z5693 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7200,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4123 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1222,(R (R (R Z5196 u26 26) u90 90) u100 100),Z1222,Z1222⟩,⟨(R (R Z2318 u46 46) u61 61),Z6118,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u121 Z2957 121),Z7410,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4554 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1649,(R (R (R Z5357 u26 26) u90 90) u100 100),Z1649,Z1649⟩,⟨(R Z2503 u128 128),Z6690,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3341,Z7563,Z3341,Z3341⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4847 u76 76) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u4 Z1838 4),Z5471,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2661,(R Z7048 u104 104),Z2661,Z2661⟩,⟨Z3579,(R (R Z7739 u28 28) u95 95),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3612,(R Z7744 u28 28),(R u1 Z7 1)⟩,⟨(R u65 Z843 65),(R Z4865 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1895 u38 38),(R Z5479 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2666,Z7068,Z2666,Z2666⟩⟩,⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1072,(R Z5068 u84 84),Z1072,Z1072⟩,⟨Z2151,(R Z5700 u100 100),Z2151,Z2151⟩,⟨Z2827,Z7208,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4142 u84 84) u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1230 u84 84),(R (R Z5202 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2330,(R Z6150 u104 104),Z2330,Z2330⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7420,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z679,(R Z4602 u107 107),Z679,Z679⟩,⟨Z1659,(R (R (R Z5362 u26 26) u90 90) u100 100),Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6885,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3357,(R Z7578 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3663,(R Z7765 u28 28),(R u65 Z27 65)⟩,⟨(R Z888 u26 26),(R Z4891 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1968 102),(R Z5592 u100 100),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2682,Z7094,Z2682,Z2682⟩⟩,⟨⟨(R u7 Z310 7),Z3859,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1112,(R (R (R Z5087 u26 26) u84 84) u90 90),Z1112,Z1112⟩,⟨Z2188,Z5776,Z2188,Z2188⟩,⟨Z2859,(R Z7250 u28 28),Z2859,Z2859⟩⟩,⟨⟨(R Z491 u90 90),Z4239,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1363 u28 28),(R Z5254 u100 100),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6358,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨(R u121 Z3048 121),(R Z7469 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z714 7),Z4722,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R (R (R Z5388 u26 26) u90 90) u107 107),Z1726,Z1726⟩,⟨(R (R Z2581 u54 54) u58 58),Z6903,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3415,(R Z7607 u104 104),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3722,(R Z7809 u104 104),(R u1 Z44 1)⟩,⟨(R Z942 u3 3),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u7 Z1995 7),Z5633,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7138 u95 95),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩⟩,⟨⟨(R u71 Z330 71),(R Z3903 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1145 7),(R (R Z5136 u84 84) u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2248,Z5817,Z2248,Z2248⟩,⟨Z2885,(R Z7284 u104 104),Z2885,Z2885⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4291 u26 26) u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5314 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2425,Z6450,Z2425,Z2425⟩,⟨(R Z3123 u128 128),Z7500,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨Z762,(R (R Z4775 u76 76) u107 107),Z762,Z762⟩,⟨Z1779,(R (R Z5404 u26 26) u90 90),Z1779,Z1779⟩,⟨Z2613,Z6958,Z2613,Z2613⟩,⟨Z3472,(R (R Z7647 u28 28) u104 104),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z159 4),Z3775,(R Z7835 u104 104),(R u4 Z159 4)⟩,⟨Z983,(R Z4996 u100 100),Z983,Z983⟩,⟨Z2083,(R (R Z5674 u100 100) u107 107),Z2083,Z2083⟩,⟨(R Z2767 u125 125),Z7168,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4026 u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1197,(R Z5180 u84 84),Z1197,Z1197⟩,⟨Z2280,Z5858,Z2280,Z2280⟩,⟨(R u57 Z2939 57),(R Z7372 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z632,Z4358,Z632,Z632⟩,⟨Z1571,(R (R Z5345 u26 26) u90 90),Z1571,Z1571⟩,⟨Z2461,Z6602,Z2461,Z2461⟩,⟨Z3318,Z7539,Z3318,Z3318⟩⟩,⟨⟨Z800,(R Z4833 u76 76),Z800,Z800⟩,⟨Z1824,(R Z5444 u100 100),Z1824,Z1824⟩,⟨Z2647,Z7020,Z2647,Z2647⟩,⟨Z3524,Z7715,Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3620,(R Z7748 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z851 65),(R (R Z4870 u76 76) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u102 Z1900 102),Z5489,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2670,(R Z7077 u104 104),Z2670,Z2670⟩⟩,⟨⟨Z287,Z3825,Z287,Z287⟩,⟨Z1079,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1079,Z1079⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5704 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2839,Z7214,Z2839,Z2839⟩⟩,⟨⟨Z440,(R Z4167 u84 84),Z440,Z440⟩,⟨(R Z1234 u84 84),(R (R Z5206 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R Z2342 u125 125),(R Z6194 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u57 Z3019 57),Z7440,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z689,Z4635,Z689,Z689⟩,⟨(R u65 Z1689 65),(R (R Z5376 u26 26) u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2521 57),Z6889,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3375,Z7586,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3690,(R Z7772 u95 95),(R u65 Z31 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4908 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R (R u102 Z1973 102) u104 104),(R Z5597 u100 100),(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2686,Z7105,Z2686,Z2686⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z3863,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1121,(R (R Z5115 u84 84) u100 100),Z1121,Z1121⟩,⟨Z2204,Z5783,Z2204,Z2204⟩,⟨Z2864,(R Z7255 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z499,(R (R Z4264 u26 26) u90 90),Z499,Z499⟩,⟨Z1370,Z5269,Z1370,Z1370⟩,⟨Z2402,(R Z6382 u104 104),Z2402,Z2402⟩,⟨Z3071,(R Z7479 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4739 u76 76) u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u102 Z1743 102),(R (R Z5392 u26 26) u90 90),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6912 u104 104),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3425,Z7614,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3735,Z7813,(R u65 Z68 65)⟩,⟨Z961,(R (R Z4947 u26 26) u90 90),Z961,Z961⟩,⟨(R u71 Z2018 71),Z5639,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2738,Z7150,Z2738,Z2738⟩⟩,⟨⟨Z334,(R Z3974 u76 76),Z334,Z334⟩,⟨(R u71 Z1158 71),(R Z5151 u84 84),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,Z5837,Z2252,Z2252⟩,⟨(R (R Z2900 u54 54) u64 64),Z7290,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4300 u26 26) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5319 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2435,Z6486,Z2435,Z2435⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z7515,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z774,(R (R (R Z4786 u26 26) u76 76) u90 90),Z774,Z774⟩,⟨(R Z1791 u3 3),(R (R Z5408 u26 26) u90 90),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2629,Z6978,Z2629,Z2629⟩,⟨Z3495,Z7676,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),Z3782,(R Z7847 u104 104),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1023,Z5015,Z1023,Z1023⟩,⟨(R u57 Z2095 57),(R (R Z5679 u100 100) u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z2800 126),Z7181,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4039 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1203,(R Z5185 u84 84),Z1203,Z1203⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z5872,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7394,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4423 u100 100),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1578,(R (R Z5349 u26 26) u90 90),Z1578,Z1578⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6634 u104 104),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3323,Z7548,Z3323,Z3323⟩⟩,⟨⟨(R Z807 u76 76),(R (R (R Z4840 u76 76) u100 100) u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1829,(R Z5450 u100 100),Z1829,Z1829⟩,⟨Z2652,Z7033,Z2652,Z2652⟩,⟨Z3545,Z7727,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,(R Z7752 u28 28),(R u65 Z19 65)⟩,⟨Z859,(R Z4876 u76 76),Z859,Z859⟩,⟨Z1911,Z5501,Z1911,Z1911⟩,⟨Z2674,Z7081,Z2674,Z2674⟩⟩,⟨⟨(R u102 Z292 102),Z3829,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1088,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z1088,Z1088⟩,⟨Z2167,(R Z5754 u107 107),Z2167,Z2167⟩,⟨Z2850,(R Z7222 u104 104),Z2850,Z2850⟩⟩,⟨⟨Z462,(R Z4187 u84 84),Z462,Z462⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5218,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2347 u125 125),Z6226,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u57 Z3029 57),(R Z7451 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z701 u94 94),Z4667,(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1698 65),(R (R Z5380 u26 26) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2541 121),Z6893,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3382,(R Z7591 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z35,Z3707,(R (R Z7787 u95 95) u104 104),Z35⟩,⟨(R (R Z916 u84 84) u90 90),(R Z4916 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1977,Z5613,Z1977,Z1977⟩,⟨Z2694,(R Z7123 u104 104),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),Z3875,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1128 u94 94),(R Z5124 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2212,(R Z5790 u107 107),Z2212,Z2212⟩,⟨Z2872,Z7268,Z2872,Z2872⟩⟩,⟨⟨(R Z514 u3 3),(R (R Z4275 u26 26) u90 90),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨Z1387,(R Z5277 u107 107),Z1387,Z1387⟩,⟨Z2406,Z6398,Z2406,Z2406⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7487,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R (R Z4752 u26 26) u76 76) u84 84) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u102 Z1756 102),(R (R Z5396 u26 26) u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2598,(R Z6927 u104 104),Z2598,Z2598⟩,⟨Z3441,(R Z7626 u104 104),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3754,(R Z7823 u104 104),(R Z87 u68 68)⟩,⟨(R Z968 u84 84),(R (R Z4951 u26 26) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2023 71),Z5651,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7155,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z338 7),(R (R (R Z3988 u26 26) u76 76) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z5163 u84 84) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2256,Z5844,Z2256,Z2256⟩,⟨Z2908,(R Z7322 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4310 u26 26) u90 90),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R Z5323 u26 26) u90 90),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125),(R (R (R (R u93 Z1496 93) u94 94) u95 95) u125 125)⟩,⟨(R Z2448 u107 107),(R (R Z6534 u28 28) u95 95),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7524 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z782,(R (R (R Z4791 u26 26) u76 76) u90 90),Z782,Z782⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5412 u26 26) u90 90),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2635,(R Z6994 u28 28),Z2635,Z2635⟩,⟨Z3503,(R Z7696 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3789,Z7851,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1049 u29 29),Z5038,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u57 Z2102 57),(R Z5687 u100 100),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z2809 126),Z7195,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4058 u26 26) u90 90),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1210,(R Z5191 u84 84),Z1210,Z1210⟩,⟨Z2306,(R Z6082 u104 104),Z2306,Z2306⟩,⟨(R u121 Z2953 121),Z7404,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z654,(R Z4498 u100 100),Z654,Z654⟩,⟨(R u30 Z1609 30),(R (R (R (R Z5354 u26 26) u90 90) u100 100) u107 107),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2487,(R Z6674 u104 104),Z2487,Z2487⟩,⟨Z3335,(R Z7558 u104 104),Z3335,Z3335⟩⟩,⟨⟨Z811,(R (R Z4844 u76 76) u100 100),Z811,Z811⟩,⟨(R u4 Z1834 4),Z5466,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2658,Z7040,Z2658,Z2658⟩,⟨Z3551,(R (R (R Z7736 u28 28) u95 95) u104 104),Z3551,Z3551⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,(R (R Z7760 u28 28) u104 104),(R u65 Z23 65)⟩,⟨Z877,(R Z4885 u76 76),Z877,Z877⟩,⟨(R u102 Z1956 102),Z5508,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2678,Z7088,Z2678,Z2678⟩⟩,⟨⟨(R u7 Z304 7),Z3837,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1105,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1105,Z1105⟩,⟨Z2180,Z5766,Z2180,Z2180⟩,⟨Z2854,Z7241,Z2854,Z2854⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4207 u100 100),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5244,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2384 126),Z6322,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨(R u57 Z3033 57),Z7461,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z705,Z4691,Z705,Z705⟩,⟨(R u65 Z1704 65),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2548 121),Z6897,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3388,(R Z7595 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3713,Z7801,(R u4 (R u1 Z39 1) 4)⟩,⟨Z932,(R (R Z4937 u26 26) u90 90),Z932,Z932⟩,⟨(R u7 Z1987 7),(R Z5617 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R Z2714 u84 84),(R (R Z7132 u28 28) u104 104),(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z326 71),Z3883,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1137 7),(R (R Z5130 u84 84) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,(R Z5800 u107 107),Z2244,Z2244⟩,⟨Z2876,Z7275,Z2876,Z2876⟩⟩,⟨⟨Z531,(R (R Z4283 u26 26) u90 90),Z531,Z531⟩,⟨Z1391,Z5289,Z1391,Z1391⟩,⟨Z2413,Z6422,Z2413,Z2413⟩,⟨Z3117,(R Z7496 u104 104),Z3117,Z3117⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4763 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1765,(R (R Z5400 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2607,Z6939,Z2607,Z2607⟩,⟨Z3447,Z7632,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3760,Z7827,(R u4 Z153 4)⟩,⟨(R u4 Z976 4),Z4986,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2052 u38 38),(R Z5666 u100 100),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2758,(R Z7164 u104 104),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z342 7),(R Z4010 u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1191,(R Z5173 u84 84),Z1191,Z1191⟩,⟨Z2260,Z5851,Z2260,Z2260⟩,⟨(R Z2926 u128 128),(R (R Z7357 u28 28) u104 104),(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z621,(R Z4335 u107 107),Z621,Z621⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R (R Z5340 u26 26) u90 90) u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R Z2452 u107 107),(R Z6558 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨(R (R (R Z3259 u95 95) u125 125) u128 128),(R Z7532 u95 95),(R (R (R Z3259 u95 95) u125 125) u128 128),(R (R (R Z3259 u95 95) u125 125) u128 128)⟩⟩,⟨⟨Z788,(R (R (R Z4795 u26 26) u76 76) u90 90),Z788,Z788⟩,⟨Z1820,(R (R Z5416 u26 26) u90 90),Z1820,Z1820⟩,⟨Z2643,Z7009,Z2643,Z2643⟩,⟨Z3517,(R Z7707 u104 104),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3805,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u93 Z1058 93),(R (R Z5061 u84 84) u100 100),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u121 Z2126 121),(R Z5696 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z2816 126),Z7202,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4126 u26 26) u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1223,(R (R Z5198 u26 26) u90 90),Z1223,Z1223⟩,⟨(R (R Z2319 u46 46) u61 61),Z6126,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u121 Z2961 121),(R Z7413 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z4575,Z663,Z663⟩,⟨(R (R Z1653 u94 94) u95 95),(R (R (R Z5358 u26 26) u90 90) u100 100),(R (R Z1653 u94 94) u95 95),(R (R Z1653 u94 94) u95 95)⟩,⟨(R (R Z2504 u104 104) u128 128),Z6694,(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,⟨Z3351,Z7564,Z3351,Z3351⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4848 u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,(R Z5473 u107 107),Z1871,Z1871⟩,⟨Z2662,Z7049,Z2662,Z2662⟩,⟨Z3606,(R (R Z7740 u28 28) u95 95),Z3606,Z3606⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38197 ok38197)
