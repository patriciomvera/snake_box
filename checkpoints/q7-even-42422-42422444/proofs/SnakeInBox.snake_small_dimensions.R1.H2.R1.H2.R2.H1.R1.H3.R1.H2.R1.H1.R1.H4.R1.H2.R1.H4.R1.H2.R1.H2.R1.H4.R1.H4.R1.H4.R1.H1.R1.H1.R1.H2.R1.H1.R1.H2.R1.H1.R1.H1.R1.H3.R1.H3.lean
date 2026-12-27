import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s23293 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 119861129461846) (lf 155653) (lf 155653)) (node (lf 130303739076749) (lf 1071984264730181654) (lf 130303739076749) (lf 130303739076749)) (lf 6241820741) (lf 3211529)) (node (node (lf 1433745) (lf 8043735289215570313288) (lf 1433745) (lf 1433745)) (node (lf 4362575917) (lf 1071978768916791344) (lf 4362575917) (lf 4362575917)) (lf 15101305051) (lf 3162439)) (node (node (lf 1270031589472165906) (lf 8560009900915381501960) (lf 1270031589472165906) (lf 1270031589472165906)) (lf 125908377247941) (lf 128108474425509) (lf 3539327)) (node (node (lf 864779649745649808) (lf 7674638245168773726220) (lf 864779649745649808) (lf 864779649745649808)) (lf 130306155323595) (lf 202317119488048) (lf 126458199326806))) (node (node (node (lf 1409359877) (lf 8043681230626878980140) (lf 1409359877) (lf 1409359877)) (node (lf 16040468655) (lf 101165807747104) (lf 16040468655) (lf 16040468655)) (lf 135804653068439) (lf 3227925)) (node (node (lf 5436219409) (lf 9150539935839179931724) (lf 5436219409) (lf 5436219409)) (node (lf 35738356162593) (lf 936856480001867844) (lf 35738356162593) (lf 35738356162593)) (lf 123710025195735) (lf 3178841)) (node (node (lf 51129505521677) (lf 882806691161735176) (lf 51129505521677) (lf 51129505521677)) (lf 1646665) (lf 135805726957799) (lf 1835104)) (node (node (lf 1017906985415508131) (lf 693635711173345300) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 8707854107422429315212) (lf 8121147479) (lf 8486276978811053899804))) (node (node (node (lf 13221798021) (lf 9150449851752004452406) (lf 13221798021) (lf 13221798021)) (node (lf 105564995944592) (lf 8560054952304818077732) (lf 105564995944592) (lf 105564995944592)) (lf 8120967241) (lf 3244321)) (node (node (lf 10134659219) (lf 8412697199984778100822) (lf 10134659219) (lf 10134659219)) (lf 1153027620231053472) (lf 6510321697) (lf 3342697)) (node (node (lf 2214846487) (lf 1071967771115995144) (lf 2214846487) (lf 2214846487)) (lf 57729259970569) (lf 8121032805) (lf 116560447045686)) (node (node (lf 127005338427555) (lf 130851816390676) (lf 127005338427555) (lf 127005338427555)) (lf 53331750395977) (lf 141303956300009) (lf 125355869110316))) (node (node (node (lf 9887797121271134814221) (lf 8412634137495366893632) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 855785096552431766) (lf 1071971071664193574) (lf 855785096552431766) (lf 855785096552431766)) (lf 122610245001371) (lf 3522861)) (node (node (lf 14295408773) (lf 1071933686255026184) (lf 14295408773) (lf 14295408773)) (lf 55531042086981) (lf 827491) (lf 3473785)) (node (node (lf 12819095703) (lf 8191020978444014092300) (lf 12819095703) (lf 12819095703)) (lf 12175256455500821782594) (lf 24294015018) (lf 123158724870216)) (node (node (lf 33538393350187) (lf 828753600967917590) (lf 33538393350187) (lf 33538393350187)) (lf 1008921229322158224) (lf 25636552766) (lf 117661166649416)))) (node (node (node (node (lf 548883) (lf 126458467762266) (lf 548883) (lf 548883)) (node (lf 1062944631225090188) (lf 7674566195271317061658) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 121510330671253) (lf 3326217)) (node (node (lf 1695919) (lf 9150539933640156676168) (lf 1695919) (lf 1695919)) (node (lf 4362592311) (lf 936856486981271620) (lf 4362592311) (lf 4362592311)) (lf 15101305045) (lf 3293511)) (node (node (lf 10537361555) (lf 8560027915313891016712) (lf 10537361555) (lf 10537361555)) (lf 8412670172896167502018) (lf 130307766132901) (lf 116558702215196)) (node (node (lf 1008911880453079184) (lf 1044912086343794700) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 112713566560397) (lf 974931) (lf 136354072559706))) (node (node (node (lf 2483134469) (lf 8265060173910305767468) (lf 2483134469) (lf 2483134469)) (node (lf 12819226791) (lf 8191237162221244547104) (lf 12819226791) (lf 12819226791)) (lf 135254360342678) (lf 3277079)) (node (node (lf 14026940557) (lf 9150593979034708475980) (lf 14026940557) (lf 14026940557)) (node (lf 1441187618913386528) (lf 1071984267817189444) (lf 1441187618913386528) (lf 1441187618913386528)) (lf 122610245099727) (lf 3359067)) (node (node (lf 86322065875085) (lf 130854232850440) (lf 86322065875085) (lf 86322065875085)) (lf 40136939708425) (lf 135805726941351) (lf 100067101294636)) (node (node (lf 1315106069256880132) (lf 720657308937617428) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 5436465223) (lf 974903) (lf 7822320292945868685340))) (node (node (node (lf 145140366835721) (lf 8265060179407863906358) (lf 145140366835721) (lf 145140366835721)) (node (lf 12349374612) (lf 1071984265669705764) (lf 12349374612) (lf 12349374612)) (lf 1549304248956272712) (lf 3211559)) (node (node (lf 14161207443) (lf 666609718516678668) (lf 14161207443) (lf 14161207443)) (lf 5033730115) (lf 141302345490641) (lf 3457387)) (node (node (lf 4228112411) (lf 5682263784414951669772) (lf 4228112411) (lf 4228112411)) (lf 7047028745) (lf 13282196222757368004680) (lf 125356540198966)) (node (node (lf 126455515504802) (lf 1071984264595963924) (lf 126455515504802) (lf 126455515504802)) (lf 101553310987325458780586000) (lf 140754200477928) (lf 123157516910646))) (node (node (node (lf 112711552966797) (lf 8486457142587358347328) (lf 112711552966797) (lf 112711552966797)) (node (lf 1107989974220062870) (lf 882798990151155754) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 990912328639266970) (lf 3309873)) (node (node (lf 1252047977422446610) (lf 666607516339306504) (lf 1252047977422446610) (lf 1252047977422446610)) (lf 97926681115941660810297348) (lf 15369789603) (lf 3391869)) (node (node (lf 53330676293661) (lf 7674521151578461880332) (lf 53330676293661) (lf 53330676293661)) (lf 113263389532354) (lf 15906480301) (lf 123158993305676)) (node (node (lf 33538393350181) (lf 7674638250666331865110) (lf 33538393350181) (lf 33538393350181)) (lf 6107619411) (lf 17249018049) (lf 136352864600136)))) (node (node (node (node (lf 1335429) (lf 126459138850916) (lf 1335429) (lf 1335429)) (node (lf 3288719399) (lf 8560172040397571784730) (lf 3288719399) (lf 3288719399)) (lf 990909030104334484) (lf 3260685)) (node (node (lf 2214731789) (lf 9150548940839411433544) (lf 2214731789) (lf 2214731789)) (node (lf 12953575599) (lf 15973417030) (lf 12953575599) (lf 12953575599)) (lf 14832803997) (lf 3342667)) (node (node (lf 14698111123) (lf 1071947979906400264) (lf 14698111123) (lf 14698111123)) (lf 8412670172895966150788) (lf 1062977070778040484) (lf 1409068)) (node (node (lf 2885984291) (lf 1071984264059093004) (lf 2885984291) (lf 2885984291)) (lf 114912724033677) (lf 1859795) (lf 105563585773596))) (node (node (node (lf 10000343173) (lf 8486457131592242069548) (lf 10000343173) (lf 10000343173)) (node (lf 4362477613) (lf 1044923081460072480) (lf 4362477613) (lf 4362477613)) (lf 5839167561) (lf 3195163)) (node (node (lf 11879587985) (lf 8412679184486756958292) (lf 11879587985) (lf 11879587985)) (node (lf 106115691323553) (lf 130855843004486) (lf 106115691323553) (lf 106115691323553)) (lf 1008928926708973726) (lf 3318163)) (node (node (lf 121506572181645) (lf 7674728314962298044424) (lf 121506572181645) (lf 121506572181645)) (lf 7047028807) (lf 1108013067185963174) (lf 117659287601196)) (node (node (lf 11611185285) (lf 765693305211404308) (lf 11611185285) (lf 11611185285)) (lf 6375989319) (lf 16712130775) (lf 9150503880653881835548))) (node (node (node (lf 13422895236) (lf 8412679167994082541622) (lf 13422895236) (lf 13422895236)) (node (lf 34638307581975) (lf 882806693175001126) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3326247)) (node (node (lf 1243008891726479364) (lf 5460866824533992112136) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 15235326147) (lf 1153045214564942032) (lf 3441009)) (node (node (lf 6375858207) (lf 6272559594774731063308) (lf 6375858207) (lf 6375858207)) (lf 128107132035209) (lf 136904835899593) (lf 117660629778496)) (node (node (lf 1400875) (lf 693636810684973078) (lf 1400875) (lf 1400875)) (lf 123709085556937) (lf 140754200363192) (lf 116561118134336))) (node (node (node (lf 918828892453707908) (lf 8265123235300205346880) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 16711688377) (lf 130854233178160) (lf 16711688377) (lf 16711688377)) (lf 6241869901) (lf 3408193)) (node (node (lf 118209782145171) (lf 6493929528659879837704) (lf 118209782145171) (lf 118209782145171)) (lf 125907840311491) (lf 1876069) (lf 3506557)) (node (node (lf 10625756967207516225552) (lf 7010483400919983849484) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1679437) (lf 131407076245678) (lf 119860995244116)) (node (node (lf 11068316684945203691532) (lf 1044936278686892054) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 14295916691) (lf 3195139) (lf 125358016593996)))) (node (node (node (node (lf 1597603) (lf 9150404810258172526636) (lf 1597603) (lf 1597603)) (node (lf 4228243495) (lf 8191093047033168429088) (lf 4228243495) (lf 4228243495)) (lf 6376054807) (lf 3260687)) (node (node (lf 3288473609) (lf 9150611991234194735176) (lf 3288473609) (lf 3288473609)) (node (lf 12819292335) (lf 130857454469224) (lf 12819292335) (lf 12819292335)) (lf 53332690034775) (lf 3244369)) (node (node (lf 18143888236557) (lf 1071950178929688584) (lf 18143888236557) (lf 18143888236557)) (lf 12027736546106405347394) (lf 1892455) (lf 1671244)) (node (node (lf 15235063971) (lf 675621312663830548) (lf 15235063971) (lf 15235063971)) (lf 8707854109071898132676) (lf 958549) (lf 123155772080156))) (node (node (node (lf 11074117765) (lf 8265123224305089069100) (lf 11074117765) (lf 11074117765)) (node (lf 864788446912544912) (lf 1071971071261540384) (lf 864788446912544912) (lf 864788446912544912)) (lf 8120885321) (lf 3391773)) (node (node (lf 1204243) (lf 8412724220483030745172) (lf 1204243) (lf 1204243)) (lf 141300197695665) (lf 1843297) (lf 3424613)) (node (node (lf 990878240020267148) (lf 936823494653034504) (lf 990878240020267148) (lf 990878240020267148)) (lf 57729796874309) (lf 7047274597) (lf 136350985551916)) (node (node (lf 1026915284114751620) (lf 936849887495585812) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14966972619) (lf 16577650871) (lf 109962706092076))) (node (node (node (lf 42334217805837) (lf 7822320312737077985344) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 999900283486847014) (lf 101717107859607) (lf 101717107859607)) (lf 12765561280206010400794) (lf 3309867)) (node (node (lf 14295408787) (lf 6272523563778688778248) (lf 14295408787) (lf 14295408787)) (lf 1613893) (lf 1153045214564843680) (lf 3375481)) (node (node (lf 14966595743) (lf 7231790286609372577804) (lf 14966595743) (lf 14966595743)) (lf 127556839309448) (lf 136355080093896) (lf 112163608428616)) (node (node (lf 11745452195) (lf 7674566193072293806102) (lf 11745452195) (lf 11745452195)) (lf 1008921229322191048) (lf 2105565) (lf 126456722931776))) (node (node (node (lf 647199) (lf 7822338331533634011208) (lf 647199) (lf 647199)) (node (lf 1556634) (lf 936845484885590064) (lf 1556634) (lf 1556634)) (lf 6510321693) (lf 3547567)) (node (node (lf 117659959222418) (lf 5903651732698609958920) (lf 117659959222418) (lf 117659959222418)) (lf 112713432342661) (lf 13134604253569890156580) (lf 3408255)) (node (node (lf 123708011454623) (lf 8560027917512914272268) (lf 123708011454623) (lf 123708011454623)) (lf 44535388872717) (lf 7047094321) (lf 136353669906516)) (node (node (lf 95119232770189) (lf 1044917583901933590) (lf 95119232770189) (lf 95119232770189)) (lf 14698569923) (lf 3350935) (lf 123159530176596))))) (node (node (node (node (node (lf 286725) (lf 125358687682646) (lf 286725) (lf 286725)) (node (lf 792728653582860428) (lf 828750302701420570) (lf 792728653582860428) (lf 792728653582860428)) (lf 5704818709) (lf 3227913)) (node (node (lf 1695889) (lf 8265096218100487585864) (lf 1695889) (lf 1695889)) (node (lf 4362575901) (lf 1071984266475012144) (lf 4362575901) (lf 4362575901)) (lf 14832853205) (lf 3211591)) (node (node (lf 10404368998033204142098) (lf 6272631650169745866760) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 117111747289221) (lf 130307497681093) (lf 1277980)) (node (node (lf 1008894837821505680) (lf 8560081960708442816524) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 114912724082829) (lf 974965) (lf 136353804124246))) (node (node (node (lf 2483101701) (lf 8265042159511796252716) (lf 2483101701) (lf 2483101701)) (node (lf 11745452199) (lf 1044936279357980704) (lf 11745452199) (lf 11745452199)) (lf 135254830145746) (lf 3162391)) (node (node (lf 9731940489) (lf 8043744298613848326220) (lf 9731940489) (lf 9731940489)) (node (lf 1441187619047702576) (lf 1044942872669372484) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 123710025195727) (lf 3227993)) (node (node (lf 85837127663780156267462668) (lf 101164197134344) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 44535120453701) (lf 131407277777063) (lf 1867876)) (node (node (lf 1351717) (lf 7674539170375017906196) (lf 1351717) (lf 1351717)) (lf 8707854109071898083468) (lf 8121147447) (lf 7379562406379015110684))) (node (node (node (lf 145136608681988) (lf 7822320307239519846454) (lf 145136608681988) (lf 145136608681988)) (node (lf 12416491669) (lf 8560081973902582349860) (lf 12416491669) (lf 12416491669)) (lf 1549291054145634376) (lf 3277089)) (node (node (lf 10403094675) (lf 8412724223781565628506) (lf 10403094675) (lf 10403094675)) (lf 1153027619828400288) (lf 53332555735073) (lf 3359083)) (node (node (lf 4228128799) (lf 8560226073697495678984) (lf 4228128799) (lf 4228128799)) (lf 7047094345) (lf 7047258185) (lf 117659958689846)) (node (node (lf 127005875298467) (lf 7674755343157132083220) (lf 127005875298467) (lf 127005875298467)) (lf 5436448841) (lf 141303956299961) (lf 126455380754476))) (node (node (node (lf 95118293082253) (lf 7896161332227578953792) (lf 95118293082253) (lf 95118293082253)) (node (lf 1107989974287311014) (lf 1071984265803923494) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 999920078253867210) (lf 3178801)) (node (node (lf 954848892909928580) (lf 5534689829625983565832) (lf 954848892909928580) (lf 954848892909928580)) (lf 97926681115943860034904130) (lf 843875) (lf 3187075)) (node (node (lf 14966579351) (lf 8559955859918876213260) (lf 14966579351) (lf 14966579351)) (lf 120410416455883) (lf 199018181902378) (lf 125357748158536)) (node (node (lf 26941055131661) (lf 765694404723032086) (lf 26941055131661) (lf 26941055131661)) (lf 1008921229187940496) (lf 210014640521278) (lf 123158724870216)))) (node (node (node (node (lf 548899) (lf 136354072559706) (lf 548899) (lf 548899)) (node (lf 1062946280693858444) (lf 8191075029336124031002) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 120960574963908) (lf 3178765)) (node (node (lf 113261375897744) (lf 8043744296414825070664) (lf 113261375897744) (lf 113261375897744)) (node (lf 4228309039) (lf 1044942878038360132) (lf 4228309039) (lf 4228309039)) (lf 15101305037) (lf 3342663)) (node (node (lf 120407060603027) (lf 1071946880394756104) (lf 120407060603027) (lf 120407060603027)) (lf 7822338331541218279556) (lf 128108474179749) (lf 117658213859356)) (node (node (lf 1008911880453062800) (lf 130851279519756) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 130305886871693) (lf 811091) (lf 126458870415456))) (node (node (node (lf 4630618117) (lf 8412634126500250615852) (lf 4630618117) (lf 4630618117)) (node (lf 16040452263) (lf 8560172043696106668064) (lf 16040452263) (lf 16040452263)) (lf 135254830145686) (lf 3293463)) (node (node (lf 10805715081) (lf 9150611993433217990732) (lf 10805715081) (lf 10805715081)) (node (lf 106115691389105) (lf 1044946171204288582) (lf 106115691389105) (lf 106115691389105)) (lf 122610245099679) (lf 3391835)) (node (node (lf 121506572230805) (lf 7231979435594699227144) (lf 121506572230805) (lf 121506572230805)) (lf 5436416071) (lf 1108016365787996386) (lf 109962706092076)) (node (node (lf 11611185315) (lf 7674566191972782178324) (lf 11611185315) (lf 11611185315)) (lf 6376005711) (lf 7986798679) (lf 9150485866255372320796))) (node (node (node (lf 9664798852) (lf 8265096208204882935862) (lf 9664798852) (lf 9664798852)) (node (lf 1343636) (lf 828755801064947750) (lf 1343636) (lf 1343636)) (lf 1549304248956256328) (lf 3227943)) (node (node (lf 14161240211) (lf 936836691275677728) (lf 14161240211) (lf 14161240211)) (lf 5033746499) (lf 123710025113761) (lf 3285391)) (node (node (lf 6375596059) (lf 5903624713299868942348) (lf 6375596059) (lf 6375596059)) (lf 128107132035269) (lf 136904835916005) (lf 136351656640566)) (node (node (lf 126456052375714) (lf 5903651740395191353366) (lf 126456052375714) (lf 126456052375714)) (lf 114912858317001) (lf 1153058410315186360) (lf 125356540198966))) (node (node (node (lf 774704907479523460) (lf 8043744292016778559552) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12953526455) (lf 936842186350706730) (lf 12953526455) (lf 12953526455)) (lf 1810525) (lf 3277119)) (node (node (lf 1252047979033059346) (lf 1071938084301602824) (lf 1252047979033059346) (lf 1252047979033059346)) (lf 117111478853827) (lf 15504007363) (lf 3416479)) (node (node (lf 10625612834976808796176) (lf 7010456379322219577356) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 119860593524939) (lf 130307430383788) (lf 125358016593996)) (node (node (lf 26941055082509) (lf 8191147084731138834454) (lf 26941055082509) (lf 26941055082509)) (lf 14430150867) (lf 17248821441) (lf 116561923440716)))) (node (node (node (node (lf 1597573) (lf 136354743648356) (lf 1597573) (lf 1597573)) (node (lf 4228259887) (lf 1044919782925189146) (lf 4228259887) (lf 4228259887)) (lf 120960574849172) (lf 3162383)) (node (node (lf 3288473613) (lf 8265123239698251857992) (lf 3288473613) (lf 3288473613)) (node (lf 12953575583) (lf 1044949475108126800) (lf 12953575583) (lf 12953575583)) (lf 14832738461) (lf 3457357)) (node (node (lf 981871590655615122) (lf 6494019600652427411464) (lf 981871590655615122) (lf 981871590655615122)) (lf 8412670172896167501956) (lf 1044961022799544484) (lf 1490998)) (node (node (lf 2886000675) (lf 5682272796012252938260) (lf 2886000675) (lf 2886000675)) (lf 121510062301325) (lf 16510632146) (lf 109961632350236))) (node (node (node (lf 11074084997) (lf 9150539918246993887276) (lf 11074084997) (lf 11074084997)) (node (lf 11215908654132681342992) (lf 130852621697056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8120885333) (lf 3244315)) (node (node (lf 14027071633) (lf 8265123246295321624660) (lf 14027071633) (lf 14027071633)) (node (lf 141300197744817) (lf 130857453813830) (lf 141300197744817) (lf 141300197744817)) (lf 1008928926708908190) (lf 3514795)) (node (node (lf 720662262378037388) (lf 8560172030501967134728) (lf 720662262378037388) (lf 720662262378037388)) (lf 4899528713) (lf 1108016365787996326) (lf 119858310889516)) (node (node (lf 15369347237) (lf 1071950179734994964) (lf 15369347237) (lf 15369347237)) (lf 14027448523) (lf 16712130743) (lf 9150539909450900865052))) (node (node (node (lf 13422952585) (lf 8265123229802647207990) (lf 13422952585) (lf 13422952585)) (node (lf 105015777091751) (lf 101166210400294) (lf 105015777091751) (lf 105015777091751)) (lf 12765570287955625001034) (lf 3162411)) (node (node (lf 1243039678521843716) (lf 5682227753418909384712) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 14161633475) (lf 1013431976714698912) (lf 3457393)) (node (node (lf 10805829787) (lf 6493920523659648335884) (lf 10805829787) (lf 10805829787)) (lf 127557309112516) (lf 136355080093924) (lf 119859653066816)) (node (node (lf 1342097980676988962) (lf 7674539171474529533974) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 114912724066449) (lf 761917) (lf 119859653066816))) (node (node (node (lf 385041) (lf 8412697187890150195264) (lf 385041) (lf 385041)) (node (lf 136352328261814) (lf 855780690921766960) (lf 136352328261814) (lf 136352328261814)) (lf 6241869853) (lf 3440961)) (node (node (lf 118209782210711) (lf 675614715594063880) (lf 118209782210711) (lf 118209782210711)) (lf 125908377182403) (lf 57731139018789) (lf 3539325)) (node (node (lf 10625756967207516209168) (lf 720652910891106316) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 44535388921925) (lf 16040706222) (lf 123159530176596)) (node (node (lf 11068316686594672459788) (lf 130854232965142) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 14698602707) (lf 3227907) (lf 126457528238156)))) (node (node (node (node (lf 106663500726404) (lf 7379562415175108132908) (lf 106663500726404) (lf 106663500726404)) (node (lf 11879702699) (lf 828753601639006240) (lf 11879702699) (lf 11879702699)) (lf 5839052823) (lf 3293455)) (node (node (lf 5435957257) (lf 9150620998433449492552) (lf 5435957257) (lf 5435957257)) (node (lf 12819292319) (lf 882809985267433534) (lf 12819292319) (lf 12819292319)) (lf 6510338139) (lf 3342673)) (node (node (lf 15944730714125) (lf 792708305905909768) (lf 15944730714125) (lf 15944730714125)) (lf 12027736550504451858498) (lf 57731273252903) (lf 1736788)) (node (node (lf 11476983971) (lf 7674521155976508391444) (lf 11476983971) (lf 11476983971)) (lf 8117504253868195217548) (lf 2023543) (lf 126454307012636))) (node (node (node (lf 13221601413) (lf 8412697176895033917484) (lf 13221601413) (lf 13221601413)) (node (lf 105564995961004) (lf 8560289137286418513952) (lf 105564995961004) (lf 105564995961004)) (lf 6510256201) (lf 3473693)) (node (node (lf 1543675923) (lf 9150593983432754987092) (lf 1543675923) (lf 1543675923)) (lf 141300197695649) (lf 6510338129) (lf 3457381)) (node (node (lf 990879889489035404) (lf 1044909887320539144) (lf 990879889489035404) (lf 990879889489035404)) (lf 44535120437257) (lf 66527500755045) (lf 105565330604086)) (node (node (lf 1324087980348203042) (lf 8560172037099036901396) (lf 1324087980348203042) (lf 1324087980348203042)) (lf 16040714443) (lf 1117028512710705334) (lf 116559775957036))) (node (node (node (lf 9887652997286160605188) (lf 8043681241621995257920) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 135802102669479) (lf 1044936279760633894) (lf 135802102669479) (lf 135802102669479)) (lf 12765570287405265141786) (lf 3391789)) (node (node (lf 10537312389) (lf 6493884492663606050824) (lf 10537312389) (lf 10537312389)) (lf 46734412161093) (lf 1153045214430625952) (lf 3408249)) (node (node (lf 10671579287) (lf 666609715362562060) (lf 10671579287) (lf 10671579287)) (lf 127557309112456) (lf 136355080077512) (lf 116561655005256)) (node (node (lf 95669055742114) (lf 8191075027137100775446) (lf 95669055742114) (lf 95669055742114)) (lf 8265082710607389065360) (lf 1941725) (lf 136352327729216))) (node (node (node (lf 647215) (lf 8265060189303468556360) (lf 647215) (lf 647215)) (node (lf 12752076954) (lf 999895880608301104) (lf 12752076954) (lf 12752076954)) (lf 6241820749) (lf 3178821)) (node (node (lf 117659959279767) (lf 693629114103578632) (lf 117659959279767) (lf 117659959279767)) (lf 125908377215173) (lf 13134604255219358924836) (lf 3441023)) (node (node (lf 106113677893777) (lf 828753600296828940) (lf 106113677893777) (lf 106113677893777)) (lf 12249052440094493409292) (lf 24696914000) (lf 119861129461846)) (node (node (lf 130303739125925) (lf 8560199059796312801302) (lf 130303739125925) (lf 130303739125925)) (lf 14698569875) (lf 3482023) (lf 125358553464916))))) (node (node (node (node (node (lf 548869) (lf 126458199326806) (lf 548869) (lf 548869)) (node (lf 1062946280693907620) (lf 7010483408616565243930) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 102762974726246480931749908) (lf 3260681)) (node (node (lf 1433759) (lf 8412670170690432434248) (lf 1433759) (lf 1433759)) (node (lf 4094009373) (lf 1044939579503476798) (lf 4094009373) (lf 4094009373)) (lf 14832853197) (lf 3227975)) (node (node (lf 1270064574955216914) (lf 6493992579054663139336) (lf 1270064574955216914) (lf 1270064574955216914)) (lf 125907840311429) (lf 125909316706469) (lf 100066027552796)) (node (node (lf 1008911880453079196) (lf 1044936278015803404) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 121509793849541) (lf 958547) (lf 123159932829786))) (node (node (node (lf 4630585349) (lf 9150485875051465343020) (lf 4630585349) (lf 4630585349)) (node (lf 12819226795) (lf 7674701306558673305632) (lf 12819226795) (lf 12819226795)) (lf 122060220809366) (lf 3211543)) (node (node (lf 10805715085) (lf 8265105227498765598796) (lf 10805715085) (lf 10805715085)) (node (lf 1441187619047702560) (lf 1071967775142527044) (lf 1441187619047702560) (lf 1441187619047702560)) (lf 123710025162959) (lf 3277145)) (node (node (lf 88521223397525) (lf 936849886690279432) (lf 88521223397525) (lf 88521223397525)) (lf 4899528773) (lf 135805324288167) (lf 1884262)) (node (node (lf 1315075282931302404) (lf 8191048004439824875540) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1695823) (lf 974951) (lf 8486367050803601473564))) (node (node (node (lf 1188989885118226436) (lf 8412616117599299239990) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1507492) (lf 882795691616272420) (lf 1507492) (lf 1507492)) (lf 1549304248956272724) (lf 3195173)) (node (node (lf 14161191059) (lf 9150593986731289870426) (lf 14161191059) (lf 14161191059)) (lf 1597507) (lf 6510223393) (lf 3391851)) (node (node (lf 6375612447) (lf 1071984263790657544) (lf 6375612447) (lf 6375612447)) (lf 5436416009) (lf 66527500738633) (lf 119858981978166)) (node (node (lf 127005875364007) (lf 8560226080294565445652) (lf 127005875364007) (lf 127005875364007)) (lf 6510223437) (lf 136905775456441) (lf 136350985551916))) (node (node (node (lf 112710479126669) (lf 8043735284817523802176) (lf 112710479126669) (lf 112710479126669)) (node (lf 1107989974287310998) (lf 8560081977201117233194) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 999920078253867162) (lf 3211569)) (node (node (lf 1237015) (lf 5682263782215928414216) (lf 1237015) (lf 1237015)) (lf 97926090784102505085681668) (lf 15504023779) (lf 3219847)) (node (node (lf 14966841503) (lf 1071938084570038284) (lf 14966841503) (lf 14966841503)) (lf 120410282221763) (lf 15906676941) (lf 126457259802696)) (node (node (lf 33538124898341) (lf 792716002487304214) (lf 33538124898341) (lf 33538124898341)) (lf 1728595) (lf 25636356158) (lf 125357748158536)))) (node (node (node (node (lf 1161964990027153412) (lf 125359358771296) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1433647) (lf 828753601236353050) (lf 1433647) (lf 1433647)) (lf 120960574963860) (lf 3195149)) (node (node (lf 1187857) (lf 8265105225299742343240) (lf 1187857) (lf 1187857)) (node (lf 11732417495893667069982) (lf 114361557975110) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 15101304989) (lf 3162443)) (node (node (lf 14698127515) (lf 828753600028393480) (lf 14698127515) (lf 14698127515)) (lf 8412634141899923931268) (lf 130307497435301) (lf 123155772080156)) (node (node (lf 1335331) (lf 8560226075896518934540) (lf 1335331) (lf 1335331)) (lf 121510062301381) (lf 2023651) (lf 136354475212896))) (node (node (node (lf 4630683653) (lf 8043735273822407524396) (lf 4630683653) (lf 4630683653)) (node (lf 16040583343) (lf 909815090625691680) (lf 16040583343) (lf 16040583343)) (lf 1108007568553951382) (lf 3326231)) (node (node (lf 11879456905) (lf 8043744303011894837332) (lf 11879456905) (lf 11879456905)) (node (lf 106115691389089) (lf 130855440302150) (lf 106115691389089) (lf 106115691389089)) (lf 1008928926708973774) (lf 3473755)) (node (node (lf 88521223348365) (lf 855758700689211400) (lf 88521223348365) (lf 88521223348365)) (lf 57729796874311) (lf 9076870068535266394278) (lf 112161729380396)) (node (node (lf 125905692565667) (lf 8560009907512451268628) (lf 125905692565667) (lf 125905692565667)) (lf 5302214727) (lf 7986667575) (lf 8043699236229295472668))) (node (node (node (lf 109960827576452) (lf 8043744286519220420662) (lf 109960827576452) (lf 109960827576452)) (node (lf 12349374612) (lf 828759099599880230) (lf 12349374612) (lf 12349374612)) (lf 1794139) (lf 3260711)) (node (node (lf 945840594210685075) (lf 101166881873968) (lf 945840594210685075) (lf 945840594210685075)) (lf 13624713411) (lf 123709890896033) (lf 3375473)) (node (node (lf 4228112407) (lf 6051198665889813790732) (lf 4228112407) (lf 4228112407)) (lf 114912455598217) (lf 128108608659657) (lf 109964048269376)) (node (node (lf 126456052433063) (lf 6493947550754970746902) (lf 126456052433063) (lf 126456052433063)) (lf 123709085573325) (lf 140754200477880) (lf 109964048269376))) (node (node (node (lf 918820095555379332) (lf 8265105220901695832128) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16711622839) (lf 8560226092389193351210) (lf 16711622839) (lf 16711622839)) (lf 6510321755) (lf 3309887)) (node (node (lf 1252047979033116695) (lf 5682272789415183171592) (lf 1252047979033116695) (lf 1252047979033116695)) (lf 125907571876035) (lf 15504007331) (lf 3441021)) (node (node (lf 10625756950164884652048) (lf 693631313126834188) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 119860459299010) (lf 16040902862) (lf 136353133035596)) (node (node (lf 11068316686594672508964) (lf 1071953478404145174) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 14698586323) (lf 141303889002688) (lf 119860458373196)))) (node (node (node (node (lf 1335443) (lf 136354877866086) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 8560226083593100328986) (lf 3154468903) (lf 3154468903)) (lf 1761367) (lf 3211535)) (node (node (lf 5435957261) (lf 9150566955237920948296) (lf 5435957261) (lf 5435957261)) (node (lf 106115691372719) (lf 130855843856464) (lf 106115691372719) (lf 106115691372719)) (lf 8265136760400524181660) (lf 3178833)) (node (node (lf 1286173) (lf 765686708141637640) (lf 1286173) (lf 1286173)) (lf 56630687899719) (lf 1062975421309026468) (lf 1572928)) (node (node (lf 11208532131) (lf 5903633724897170210836) (lf 11208532131) (lf 11208532131)) (lf 130306155323533) (lf 991349) (lf 112160655638556))) (node (node (node (lf 13221568645) (lf 8043744281021662281772) (lf 13221568645) (lf 13221568645)) (node (lf 106114751783085) (lf 7674755349754201849888) (lf 106114751783085) (lf 106114751783085)) (lf 6510272585) (lf 3277083)) (node (node (lf 14027202705) (lf 8412697198885266473044) (lf 14027202705) (lf 14027202705)) (node (lf 141300197744801) (lf 1071984268219842634) (lf 141300197744801) (lf 141300197744801)) (lf 1008928926440472734) (lf 3375461)) (node (node (lf 990879889489084564) (lf 1071964472581062664) (lf 990879889489084564) (lf 990879889489084564)) (lf 57729259986953) (lf 1108016365720846502) (lf 123156845821996)) (node (node (lf 125905692565637) (lf 792714902975676436) (lf 125905692565637) (lf 125905692565637)) (lf 14966989007) (lf 16577781975) (lf 8265123215508996046876))) (node (node (node (lf 109960827576452) (lf 9150566945342316298294) (lf 109960827576452) (lf 109960827576452)) (node (lf 105015777091735) (lf 909828290939273254) (lf 105015777091735) (lf 105015777091735)) (lf 12765570287955625000986) (lf 3195179)) (node (node (lf 10537312403) (lf 5903588682303826657288) (lf 10537312403) (lf 10537312403)) (lf 15235375299) (lf 1153045214564941984) (lf 3482023)) (node (node (lf 10805829783) (lf 828743704692031500) (lf 10805829783) (lf 10805829783)) (lf 114362699776136) (lf 128108541542600) (lf 123158187999296)) (node (node (lf 11745468587) (lf 6493974572352735019030) (lf 11745468587) (lf 11745468587)) (lf 123709085556881) (lf 208914994659388) (lf 123158187999296))) (node (node (node (lf 647185) (lf 8486484164185122619456) (lf 647185) (lf 647185)) (node (lf 12819194011) (lf 882802288686039088) (lf 12819194011) (lf 12819194011)) (lf 6510321749) (lf 3473729)) (node (node (lf 100066162565266) (lf 8559964864919107715080) (lf 100066162565266) (lf 100066162565266)) (lf 117111747322053) (lf 13134604255219359170628) (lf 3359103)) (node (node (lf 106113677910173) (lf 7674566187574735667212) (lf 106113677910173) (lf 106113677910173)) (lf 44535388921869) (lf 131407076245678) (lf 125358553464916)) (node (node (lf 97318390292645) (lf 7674701301061115166742) (lf 97318390292645) (lf 97318390292645)) (lf 14430134467) (lf 3252619) (lf 136353133035596)))) (node (node (node (node (lf 1089541) (lf 8486367059599694495788) (lf 1089541) (lf 1089541)) (node (lf 11879702695) (lf 792721500045443104) (lf 11879702695) (lf 11879702695)) (lf 52232641372183) (lf 3326223)) (node (node (lf 3288604689) (lf 8043735291414593568844) (lf 3288604689) (lf 3288604689)) (node (lf 864796144030826654) (lf 936853181466984510) (lf 864796144030826654) (lf 864796144030826654)) (lf 6510338135) (lf 3391829)) (node (node (lf 18143888187405) (lf 7453277314084833198088) (lf 18143888187405) (lf 18143888187405)) (lf 12027736550504854519879) (lf 13208400238713586335814) (lf 1753174)) (node (node (lf 15235080355) (lf 8191029990041315360788) (lf 15235080355) (lf 15235080355)) (lf 8707800064226900869260) (lf 991351) (lf 136349911810076))) (node (node (node (lf 11074183301) (lf 9150566939844758159404) (lf 11074183301) (lf 11074183301)) (node (lf 97318457409680) (lf 1071984265401270304) (lf 97318457409680) (lf 97318457409680)) (lf 8120967253) (lf 3178785)) (node (node (lf 1812111379) (lf 9150611997831264501844) (lf 1812111379) (lf 1812111379)) (lf 1153027620231119024) (lf 6510338081) (lf 3506533)) (node (node (lf 1302559) (lf 130851011084296) (lf 1302559) (lf 1302559)) (lf 7047028805) (lf 8121032807) (lf 109963377180726)) (node (node (lf 1324114368627269666) (lf 909808493555925012) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 16040845519) (lf 2039929) (lf 119858310889516))) (node (node (node (lf 9887797112474236461060) (lf 8265042170506912530496) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015642742935) (lf 130854233096230) (lf 105015642742935) (lf 105015642742935)) (lf 122610379350171) (lf 3440941)) (node (node (lf 117108525670533) (lf 7453115184498247565320) (lf 117108525670533) (lf 117108525670533)) (lf 55530505183301) (lf 1859683) (lf 3424633)) (node (node (lf 12819095707) (lf 7453151215494289850380) (lf 12819095707) (lf 12819095707)) (lf 1663051) (lf 24294211658) (lf 117661166649416)) (node (node (lf 1417261) (lf 8560009908611962896406) (lf 1417261) (lf 1417261)) (lf 941365585509941392) (lf 17181802716) (lf 112163608428616))) (node (node (node (lf 1216014783430770704) (lf 8486421118188385828936) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1392794) (lf 8560226095687728234544) (lf 1392794) (lf 1392794)) (lf 6241820701) (lf 3195205)) (node (node (lf 963870386419851410) (lf 1071941382836535304) (lf 963870386419851410) (lf 963870386419851410)) (lf 117111478853765) (lf 130307766132963) (lf 3473791)) (node (node (lf 123705863938193) (lf 8560054939110678544396) (lf 123705863938193) (lf 123705863938193)) (lf 114912724082885) (lf 24696913968) (lf 123159664394326)) (node (node (lf 97318390243469) (lf 8560226081394077073430) (lf 97318390243469) (lf 97318390243469)) (lf 8043744303020015894674) (lf 3383707) (lf 126458065109076))))) (node (node (node (node (node (lf 286739) (lf 123159932829786) (lf 286739) (lf 286739)) (node (lf 1062946280693907596) (lf 720660607472500762) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 117112149942421) (lf 3293449)) (node (node (lf 1695903) (lf 8486457146985404858440) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 107764488126532) (lf 1564735) (lf 1564735)) (lf 14832853149) (lf 3260743)) (node (node (lf 10671595675) (lf 738665110377365512) (lf 10671595675) (lf 10671595675)) (lf 125908377182341) (lf 130307766132933) (lf 109961632350236)) (node (node (lf 8265006124671624773776) (lf 909804095509413900) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 130305886871749) (lf 974947) (lf 125358956118106))) (node (node (node (lf 1409392645) (lf 7822338316140471222316) (lf 1409392645) (lf 1409392645)) (node (lf 16040452267) (lf 8191210140623480274976) (lf 16040452267) (lf 16040452267)) (lf 1108007568553951382) (lf 3227927)) (node (node (lf 11879456909) (lf 8265123241897275113548) (lf 11879456909) (lf 11879456909)) (node (lf 11806208975238779502624) (lf 8560226106682844512324) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 123710025162911) (lf 3342681)) (node (node (lf 88521223397517) (lf 1044936277747367944) (lf 88521223397517) (lf 88521223397517)) (lf 57729259987013) (lf 131407143526567) (lf 2031736)) (node (node (lf 10773348923200854310916) (lf 7010483405318030360596) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 5436465227) (lf 974935) (lf 7527172387765978988572))) (node (node (node (lf 1188989885118226436) (lf 9150485880549023481910) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 1507476) (lf 1044925280483328036) (lf 1507476) (lf 1507476)) (lf 1549304248285167688) (lf 3162407)) (node (node (lf 10403111059) (lf 9150621013826612281444) (lf 10403111059) (lf 10403111059)) (lf 4765294659) (lf 123710025212113) (lf 3441003)) (node (node (lf 2080595991) (lf 5534689831825006821388) (lf 2080595991) (lf 2080595991)) (lf 57729796874249) (lf 8121032777) (lf 123157516910646)) (node (node (lf 100067236438178) (lf 1071971070456234004) (lf 100067236438178) (lf 100067236438178)) (lf 6510223433) (lf 141303956185273) (lf 109963377180726))) (node (node (node (lf 112710479093893) (lf 8265096213702441074752) (lf 112710479093893) (lf 112710479093893)) (node (lf 1107986675685179542) (lf 1044936280029069354) (lf 1107986675685179542) (lf 1107986675685179542)) (lf 999920078253801626) (lf 3244337)) (node (node (lf 1252030385236402194) (lf 5903624711100845686792) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 97926681079912863791333380) (lf 15369789635) (lf 3375485)) (node (node (lf 1318945) (lf 6493929530858903093260) (lf 1318945) (lf 1318945)) (lf 981897982156300482) (lf 15906676909) (lf 136352864600136)) (node (node (lf 24741897609229) (lf 7453277321781414592534) (lf 24741897609229) (lf 24741897609229)) (lf 6107603027) (lf 17249018081) (lf 126457259802696)))) (node (node (node (node (lf 1204357) (lf 136354475212896) (lf 1204357) (lf 1204357)) (node (lf 3288719403) (lf 1044936278955327514) (lf 3288719403) (lf 3288719403)) (lf 117112082825364) (lf 3244301)) (node (node (lf 1140957193) (lf 8412679177889687191624) (lf 1140957193) (lf 1140957193)) (node (lf 12953575607) (lf 127555697705030) (lf 12953575607) (lf 12953575607)) (lf 14832804045) (lf 3195211)) (node (node (lf 10671579283) (lf 7453232278088559411208) (lf 10671579283) (lf 10671579283)) (lf 8412670170696942895236) (lf 1062977070778040516) (lf 136349911810076)) (node (node (lf 2617548835) (lf 1071971069919363084) (lf 2617548835) (lf 2617548835)) (lf 130306155323589) (lf 2023635) (lf 94568469331996))) (node (node (node (lf 9463472261) (lf 8265096202707324796972) (lf 9463472261) (lf 9463472261)) (node (lf 1450033) (lf 936836688792567840) (lf 1450033) (lf 1450033)) (lf 6510272597) (lf 3162395)) (node (node (lf 14026940553) (lf 8265105231896812109908) (lf 14026940553) (lf 14026940553)) (node (lf 141300197744825) (lf 1044949469739221062) (lf 141300197744825) (lf 141300197744825)) (lf 8265145767599913156766) (lf 3490139)) (node (node (lf 121506840682645) (lf 882780298453483528) (lf 121506840682645) (lf 121506840682645)) (lf 44535120453641) (lf 1071984270166999206) (lf 116559775957036)) (node (node (lf 15369281699) (lf 828753600833699860) (lf 15369281699) (lf 15369281699)) (lf 6375989323) (lf 16712130791) (lf 8265060165114212745244))) (node (node (node (lf 109960827576452) (lf 8265105215404137693238) (lf 109960827576452) (lf 109960827576452)) (node (lf 1499191) (lf 855785095410728998) (lf 1499191) (lf 1499191)) (lf 52233044189259) (lf 3309863)) (node (node (lf 1220629) (lf 999910175803162698) (lf 1220629) (lf 1220629)) (lf 14161584323) (lf 141302345375905) (lf 3408241)) (node (node (lf 6375596055) (lf 6124985642184786214924) (lf 6375596055) (lf 6375596055)) (lf 128106595131529) (lf 136904835915977) (lf 116561118134336)) (node (node (lf 1035927981531652258) (lf 7010456384819777716246) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 123709085573321) (lf 136905708339384) (lf 112163071557696))) (node (node (node (lf 918828891648401540) (lf 8412679173491640680512) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 136902151184567) (lf 1044936280431722544) (lf 136902151184567) (lf 136902151184567)) (lf 6241869909) (lf 3350935)) (node (node (lf 10256777044239291965458) (lf 6051207670890045292552) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 117111747289283) (lf 1035953273856082082) (lf 3473789)) (node (node (lf 87046201075363972919820304) (lf 7674539165976971395084) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 119860593516738) (lf 16040902830) (lf 117661971955796)) (node (node (lf 11068316686594672508940) (lf 936849887629803542) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 14295916739) (lf 3187075) (lf 123158993305676)))) (node (node (node (node (lf 1597587) (lf 8264961094718503436332) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 1071984264998617114) (lf 4228243499) (lf 4228243499)) (lf 6376054855) (lf 3244303)) (node (node (lf 2214731785) (lf 8486529204579442917448) (lf 2214731785) (lf 2214731785)) (node (lf 106115691372703) (lf 1044957171689521246) (lf 106115691372703) (lf 106115691372703)) (lf 1826911) (lf 3211601)) (node (node (lf 18143888236565) (lf 7453250292487068925960) (lf 18143888236565) (lf 18143888236565)) (lf 12027664488512367419458) (lf 1062977070777794724) (lf 1638472)) (node (node (lf 11476967587) (lf 6493929535256949604372) (lf 11476967587) (lf 11476967587)) (lf 130305886822541) (lf 958565) (lf 116558702215196))) (node (node (node (lf 10000375941) (lf 8265105209906579554348) (lf 10000375941) (lf 10000375941)) (node (lf 106114751766673) (lf 8560226086891635212320) (lf 106114751766673) (lf 106114751766673)) (lf 8120967255) (lf 3326235)) (node (node (lf 7674638256168252833928) (lf 9150566961834990714964) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106115288670369) (lf 1071984268622495824) (lf 106115288670369) (lf 106115288670369)) (lf 1004422578034032798) (lf 3391845)) (node (node (lf 990879889489084556) (lf 909801896486158344) (lf 990879889489084556) (lf 990879889489084556)) (lf 5436416069) (lf 1908841) (lf 125355869110316)) (node (node (lf 15369281669) (lf 1071953478269927444) (lf 15369281669) (lf 15369281669)) (lf 16040730831) (lf 16577781943) (lf 105564659515436))) (node (node (node (lf 1155085) (lf 8486529194683838267446) (lf 1155085) (lf 1155085)) (node (lf 135802505339063) (lf 936849888703545382) (lf 135802505339063) (lf 135802505339063)) (lf 12765570287955624935450) (lf 3244331)) (node (node (lf 117108525670547) (lf 6051162634893771505672) (lf 117108525670547) (lf 117108525670547)) (lf 1017928978064244931) (lf 9445746397716005126304) (lf 3252619)) (node (node (lf 12819112095) (lf 7010429357724455305228) (lf 12819112095) (lf 12819112095)) (lf 1044949476249731208) (lf 1117020816129425608) (lf 136352327729216)) (node (node (lf 11611234467) (lf 7010483406417541988374) (lf 11611234467) (lf 11611234467)) (lf 123709085524113) (lf 2105581) (lf 125357211287616))) (node (node (node (lf 385055) (lf 9150566950839874437184) (lf 385055) (lf 385055)) (node (lf 1556650) (lf 8560172052492199690288) (lf 1556650) (lf 1556650)) (lf 6510321741) (lf 3522881)) (node (node (lf 117658348609682) (lf 1071939183813246984) (lf 117658348609682) (lf 117658348609682)) (lf 125907840344261) (lf 13134604255219359170596) (lf 3383707)) (node (node (lf 123705863954589) (lf 7453223273088327909388) (lf 123705863954589) (lf 123705863954589)) (lf 42336231399437) (lf 131407076245678) (lf 126458065109076)) (node (node (lf 130304007577771) (lf 8560145016600784257046) (lf 130304007577771) (lf 130304007577771)) (lf 14430134419) (lf 3318163) (lf 119860995244116)))) (node (node (node (node (lf 872488965) (lf 9150449846254446313516) (lf 872488965) (lf 872488965)) (node (lf 12819243183) (lf 1071953479075233824) (lf 12819243183) (lf 12819243183)) (lf 122609976631447) (lf 3195157)) (node (node (lf 5436088337) (lf 8265096220299510841420) (lf 5436088337) (lf 5436088337)) (node (lf 1581121) (lf 8191291221909447508030) (lf 1581121) (lf 1581121)) (lf 6376087639) (lf 3490133)) (node (node (lf 33537319477261) (lf 1071953477464621064) (lf 33537319477261) (lf 33537319477261)) (lf 12027736550504854511682) (lf 128108608643239) (lf 1785946)) (node (node (lf 15235113123) (lf 7010456383720266088468) (lf 15235113123) (lf 15235113123)) (lf 8707854109071898132620) (lf 8121147495) (lf 7379472334386467536924))) (node (node (node (lf 13221666949) (lf 7896071254737473241142) (lf 13221666949) (lf 13221666949)) (node (lf 105564995960976) (lf 828753601907441700) (lf 105564995960976) (lf 105564995960976)) (lf 8120868937) (lf 3211553)) (node (node (lf 1812127763) (lf 8265123247394833252438) (lf 1812127763) (lf 1812127763)) (lf 1153027620231119008) (lf 53332689952801) (lf 3457383)) (node (node (lf 2214846491) (lf 7674755336560062316552) (lf 2214846491) (lf 2214846491)) (lf 4899512329) (lf 7047274569) (lf 112162400469046)) (node (node (lf 1324114369164197927) (lf 936830091722801172) (lf 1324114369164197927) (lf 1324114369164197927)) (lf 1712209) (lf 1693419988264583272) (lf 123156845821996))) (node (node (node (lf 9887797121270329483268) (lf 8265060184905422045248) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135801968320663) (lf 1071967773129261094) (lf 135801968320663) (lf 135801968320663)) (lf 122610245066907) (lf 3457325)) (node (node (lf 14295474325) (lf 8559919828922833928200) (lf 14295474325) (lf 14295474325)) (lf 55531042054213) (lf 6913040483) (lf 3449251)) (node (node (lf 14966579355) (lf 7674512144379207122956) (lf 14966579355) (lf 14966579355)) (lf 6107537483) (lf 24294211626) (lf 119860189937736)) (node (node (lf 26941055131685) (lf 738672806958759958) (lf 26941055131685) (lf 26941055131685)) (lf 1008921229322190992) (lf 25636552798) (lf 116561655005256))) (node (node (node (lf 1302673) (lf 9150503904843137646664) (lf 1302673) (lf 1302673)) (node (lf 12752076954) (lf 1071971072335282224) (lf 12752076954) (lf 12752076954)) (lf 6241755165) (lf 3227973)) (node (node (lf 1269787) (lf 8191075019440519381000) (lf 1269787) (lf 1269787)) (lf 125907571875973) (lf 128108474425541) (lf 3506559)) (node (node (lf 123708011454621) (lf 792710504929165324) (lf 123708011454621) (lf 123708011454621)) (lf 121510062301387) (lf 24696717360) (lf 125358687682646)) (node (node (lf 130304007577765) (lf 1071971070590451734) (lf 130304007577765) (lf 130304007577765)) (lf 1744981) (lf 3178761) (lf 136353669906516))))))
set_option maxRecDepth 524288 in
private def p23293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b9433e46458dca19122eac6f30ba91bbe37885d48dd31ba42ea46e78dce1752376c6ef0ba917ce37685d4801b17cc0064ba9812e2ea25b0c0bf16c1306609f8c18983b16c42e64aed81662bb2578c0af15e12ea65d48042983705545ae4c19817a045c0804b7f81322dfa60bc395099130562f58ace9827055407a4c118b621722607c213013a0a84119497783c6077c4bb4bed82aa2fb2606c0810ae92bee2658afa9817077c0d24c0982b212da603c4b3096a0fcc23446b181660f72336c6b10cd930162ec82bc9807127441a46918cde1a42317c6e30c5d300604981eb0052016a5ffc0bb01cd2ff600b831097f7057c5f84bf982aa096407a4bf78162087411e4bf5832a06e25c1c2270aed186629f83e280fb186403e402f805e2e0a5f9c03315e92c5e0198b168c1f0034307805a97e302d45ddc3b50115183e5dd860e8bf317e402f4bed97da03d25f7c0f717db003c57a4055806a01525f5c221047d2fa61dd8bca97cf1a042ff4be58bee2f0a5f1c6310d052f865d08170958f16545634b4f842a2d3a5efc0b50d092db6341868f8dca1a3a342c21b0115185e03e8b6d01d1184e03e86130c2e1b8c36b85ff0d0a2f7618b8005008d2f6e10e808a97b30cec1e44bd7970a05c25eac08317a7022411e4bd1877a2f2a362c6c50dd62f3e37c85de979b0ed425b4bcb845615ca003c251000d2f261288b80978f020c11f4bc5803e017a2fac099075a17d25e1c3a705962f061978318977f089c2b94bbd8c06011a30ec61d00f92eee36b85f2977301fc042823c976f180c34c45f5866a17d25dac2f10a292ece309807c96a32d440de4bb1810e02142b946678c06199a5b9c09700912d6e01180428c9f025c10880068c57148c2bb40078c561ac432781bb000e000c5ad462b8c0e18ac5b9466b8d9619aa5d7c07f010a08fa30ac6270c6517c6006807d0c2a17c25d6c0c1048d196635886588cff1b5c33f4bab81822d4a345c66f0d1517e62fc807c97532e140b54b63832a2d8a5d3c08f00b601145d2c6030c1d2e8e23683e9093211525cac59517292e863138640973f00c457a4b9d816208fa32ac0a703fa19525cdc5bf0baa1b6c37586e8973301fc5b84b97843a2d1a5cac59d0b7d2e4e37c86ab8dd61aaa36ec6df0db9186e30d807c8d3b1bac34e4b9182fe0b025b3c2c3014a2d9a5c7c3b70ae52e1e0198b86971b0ef42b94b8b876e022a5c4c22d0ae52e1e02580830ae52d4e0b08b528ca71b8c329464b8dae192a5c2c6410c071b5c3014b838146012a5c0c07d16da03ba026c03100992dfe01080428c1b1b9430646f58dea178a56bc595167a1bd62ea8ad70de92da656286b48cab00e403546478dca19522fcc6130dc6182a2fbc68b00fa17e430e45ef8c8e193c2f785f70bfe1a245b44b7d8c2e01f22fac07d0c26185c2f785f50bfe1a145b4cb69008d2dee36b868496f3064c0de4b77825a06025bac2cb083a0c7a5b9c0430002039a578c03315e12dc6018804a96df0ecc0454b6b96d601f2313c6d70c4d2db631386d70c2d2dae30c862901cd19a62fb866896d3001418c4b67825a2d2a311c6e30c452d960118097169b010c03e8b4d0bfd2d8e1148253038d18d636586348c7b1a0431e4b61828e039a5afc6e30c8d18c637286308d031b8c34046158dca18525aec0c101e92d6e07380430c3f188c37185fe81a305ac068863f0dca187a5acc5f70c9d2d5e37c8b558dd61b125a9c25501e92d46327807d0bee186a5a7c1930375198e119807d0cc62d363718612969700dc0354b4984522d1e0ca81c6968b08a4369c195039117ee2fd86d295c700d45714ac78b3a2b1a5a1c2f51683123c205419d833a164a59fc54f0b9117f636c85fd0dea2cf62ce85e2967716cc13685cc96732c1400d4b37832e00e40dc4b3187d62cc259ac5a90bc52cce1f584911663037c2064b2f890a1772354c6f70d512cb6249806502fa04da595c19f044e076a594c22303b52c9e247856506020e62592c5e70b910f8e2ef857b0dea1bdc36643d987b2020c1f14b238a1e176c2054b21801e005c1854b1f832e09f258ec27904fa2c6e0cb8b19844a076a58bc0ad00952c562f385d096270d0c4a1833112712c4603f808309652c3e041808703050d0e1a1832b12750136055804c961b001400083a90656106c18b80e916171a1c314c6cb0c512c262cb84fb160f175435c86df0dd92c160cc859296070ee41b74b01877a022a57fc48b073d2bf62c68591084d2bee1da8159095d2be62f485d095ef16bc2e74af58156012a579c0c101c5062e24583a2830b062c03f818495e30d440274aef8ad21772576c4cb15d70ed41f04ae98ab615542d7859295c30d3c02744cd81620adc11f442b8856163c21244c9899e13342ee44c78992131c2ee44b1859a2b82256c4b1010e12b2573c15909962b961da84b295c702bc1a6804c95c30df41d9836695bf175415186e90dd619c256ec1b7035e006a56dc4930bb92b66238835f08a617543548ad78dee1b9a56ac5950b7e13dc569c6db0d6f1bac35b41ed83da197e2ea865f0daa1bba568c569159f122c2ee4acd88e20d7c22c4acb88da1152564c3cf07ae022a563c5bf0bc21b64562c6f70de92b0e0658112958316442c785310a5608ac0e34abf87de0fc400d4abd8462160255dc19b0446073a55cc23103d9) (q (ReplayFast.packedGroup 6 0x81a691c2ed05fe006a5fec00f17f9246614489189a4300ec0384d1f857a08bc2be46d18d721b422e5c5af0bd2172a68ec54d0a1d346e1e1857a975304fc5d44d1987a2136a68bcac50bc1345606784049a27124c1cf49a78ace269a688c5db040d343e2da84289a1b122464f4d0b89c213da684c23d058126564c9894702322652683c6ed0bf615ea680c6ed0d7613d2672c6c30abd31f61d68c7c934f06cc10449718dda17ec2bf496b92d633944d3811b12e125ae4b58a0499d7126c22a499f803e01145d28bc492df047408b896e92d7267c08e896a99cb045c08c8956997f088c0cd81c898e70d0427987e4974f087436947fb8ff61fac16e87de96ff1acc37c89b09663067c2c94ad38b26067c13e461b841e186a535c0bf0c2d26de10c815116f926ce0c781a4936316942f0498182ae022a4bbc0b102b2022a4a0c21b047924fe00b8ce3157e038a49bcad30b7d246614082a4922f0fcc64a490f891a2cc227cc4e109f123de0208c3091d70dd41b989588043008413948dd850208c456f460f8afa17ec3704021997e16c40ab8189030216f425c841504fa0494093810d0212304c14e8089043e08b4214842b07ea132c1b78ce50c1e247c20a8981136e008446e8333068a29e246ec4491a020112307c1570312132c14e822d043e08a410680890972060408a860f130216f446e88eb1382262c558802103c60d145d348eb86661124680804891c331cc18b48dd8b7a238453589b1068a2372470c5bd13660ccc46ecd0316fd183e46e88f71232238449e891111d6024c01381e30596064c05d860e91bb245c49f897711ba24dc487832b128233aa682cb9308a9340e2248d018d4e182267fc0b3014a257a67ec3a9065e31cc18e4cfb803e0dd402e4cf988a20d82080c147017e040267bcba500b533d6112808a99e708a40e34cf1817602fc4a44cef8176046c0a381010c2a03a2676c1e319d7064c0e94ce98082006a673c19103ce074a672cbf30495338e2758ce18b6e164a31dc15b018e03f21bdc47f050a01641bd863b0245337e2af8cdd850e074413b4cdb8d5e1bfc35686c30aba09062c385de84770904040823a99b30a3c13b4cd7892601a409d4cd58586334e61e84da99a3137c27b4ccf8bd21772666c4890d25332e244840a99930fcc2324cc785ea104a662c40b198716442874cc187da2d0a65fc157197b089414e4cbb87da102a363c4f506271ae436343098612004c18945818dda17ec2c04cb9815201ba65bc03b07120b341854cb58b9216342884cb38bce1772658c48307da1032657c10d04f9116e24f845a995b06cc1254cab86021042654c5b90859329e2dc8264994b0fac2074ca385f6104a650c5910a22143c02082cf0615327e1f5840c993b0c0428a4c9b8bd605fc15f4c99850e09e264bc487192b04342324b2385f62c8a649c4e90035115e24d845699230bdc1d14c8f89d2139c00d4c8d8d821b9a645c3ed08c5322606f824a990f065c0ed46938bd6177231dc6930c7532162428468990700ec0364c8186d60dbc166818a98ff183434149818136023c04c898098fb0b2c19a8c74977705640598bba98f7009c0488c7b0c171b5c311860a98f7047402d428d84260a84146466d84260a8430d866d051931e6246813a98ef00941948c75863231ce5f380448ae308841db857098e3031c6094c6f89520fcc2314c6d8ad20e82635c45f1585136604180810ae5134e26c85d909a530ce02d8c3302d931a60568ae1806a2b82633c15b01e931961f984810942118a4a0c65716f60c7428c894098c708f404483dc98c3059425a4c5f816a08f262ec68b062d316e10f82ab18a531665d9830a98af0fac2054c5585721772629c0b5047d31461d5868c989f007c0214c4d89960622625c01f06760de4624c045188f2e9402e4c4582c603d211cc2210471310e110823c973b0ac410f8b9c9883123c2ee4c3f8526022a61ec21f02ca2fc2580c165160130ee1f58b42987313141e44c37858e0c5a61ac41501ed30ce306863e98632ecc1874ba9803e04645d44c2f877a15d2580c22d160130b61a284c500922e140b64c2b86f20172614c34f00a1309e247840c984b02bc0254393898a05b2098c0a902620e4c036466f80320c322a4c34500910ba60de86490ca219f4345866f05d20c6c2198548984710740774941928215d6116857492ef0ea449b48dd83c625dc5f988dc982f01b460b818696bb05845ae4c218cee175260fc62316c12ffe301804897cb02a41c8806e97b302cc0c14bc18baa19dc1524bb385a20b3c2c94b75807208041cb806e96cb010c30f8b60962708b414e4ab981660f6a37bc6f101ed1bce32b864b169d1bc62dc82628dd70eb45f246e982822d92372c09b17b11b8e1d78b748dbf14dc58946d782822ffa36ac14101d1193e0a0864e8d970ea45e04343868a0d0a27cc59709f110162cc84048b7f16542df46c985022ae227dc59709f513d62cb84f489ef165c27b46b98dbe1ae2359c6eb0dd1196e375865a8c731bac31c400d8dae0032351c6d70d45188636b86208d1b1b8c5d946798dc61a3233bc6790ced198633c86608d5f1acc357469f8d661a7a361c6d50d911afe36a86be8d271b5434946bb8daa1aea360c6f70d8519be33786c08d4f19bc353469b8cde1a6a352c6cb0d49190e36586428cfb) (ReplayFast.packedGroup 6 0x39b62d98d3b84ee09e45948107021234ea364c5a70bc119ce144885308b6213a32ec55d0b0e1782153c2310cba19cc36481f303a2015c13b813b050e059c15348c189362302735c12904f539a642a828910ed399e2db84ed0b2539965948276963309f458c82789cc70a1c13d4e6185b2104272fc1d7041139762088e5b85b213e272cc5b50b25395e14c82769cab11fc3cc4e5389060fb4020803d08212cf659e80ff1931349e6938b57136139462d985929bf737ec0ed4e4f83aa3492726c29d04ed24de49b8cda9c97349c5ab8e009bf713a46fd4e4980820c3a723c2810ddd3916237847b08ea229a6a3c5b91a8d38f607f827a9aaf02b46ab426f99b20a3c2d9826f1c79390e24e85de9927145c2888305192539062db82669c7f0fcc6964e3d9652098a71dc28704ed20c671d88309a8b0b4c6a24e3b8dda1b0c693465f851e09e20f8c65f03e11ece3d9847f114138e60b48bc09c6f0a2442542a585120a9271ac3b309a138ce054806c89df0b542774e31877e1342717c5b50a5538b61a9803506b538ae089827c89ef138458384f69a7f138469f4e2985a6032c00d4e1f80fe387a6e8cdd10855389e1d983e09c4b16bc29a4e2386de0ecc1d14e21810e0a7270fc1130106005c1b748c1893a230270ec0ff026d0f4e1e9808a9c370a1c2f14e1987ea006a70bc5a91c2b0a242f046bd8d3e1af26f9c19f032e144237dcdf30df5384e2c8858d0845384617b8d1c9c1f056c06381129c1b02cc1f04e0b8a8215f2704cd4706dd381e26f85391a0136362a58d8c9c0b2d54701c6cf0af538062d285de915b126c24e88ac9bff006c36fc3f70b250d0e36f83429bfb0fdc0788ca89bf7065c28a4df985ee14526fbc6c30dfa17826fac305036a14526f9c6dd172937c60a9808a9bdf1acc36d8b9486270c4c27b4c8d991a15826f6c21b047d34c62a18d309bd710ec217875c9bd310dc3b74de782a6061a5dec09b177930ce0488c32985b026c6164bdd81362f726f2c09702d933f604d8cfc8dd7026c3754dc1877e370202fc02900bd355e10e8d569ae70cd46b94d838666360a6a5c14b1a9526ce01189b298570254615445b87d2116a22bc46d08ad312e04a8c4a9baf121c6eb4d69874e35a22b7c15f0add378e0af8da29b2f009c6cb4a6b892629aa6f0c2210999377e0aa80f69bbb14e46684b3585122cd2589c1651625245e243891698cf031c6334bc5811e2f126edc5e7183931ae0af8c6a826300dc0984dd99baa37640374c9586d60da41698c949bb3004400981db01120da26ebc10d08cd3756040808303b600641b44dd3844e022a0f7c65f03dd37466968c1a9b9f08740e64dcd832a072a6e5c0990bdd008615680209b930b1c18d4c7587762e0a2f7cc750bdd371e1de8165096537163848707087e1c3a6e1c489081936de2a18db6918f150c29f8547118d37061978aa29b7f16dc272852a9b7b1fa46bac53d0fcd1b7e6ba86de9b7709f40fa8b1c868735d41a189429aeb0ccc6ba4db98fca36de2a388129b6b0b8416f87dc9b6714e42a18541113536c644c853d112d33de00f8cf69b5f00c45794dad832e06e26d5c4ed003535a6164837306c12ca60cd8b2899ef023c67b804296ef05540528b768adf0ee46b4456d8ada02242b74da9843a072230ac615020906a60c781bb0352192632286488be302fc0a385f09b4f124c09d4da5889a12ba6d1c461022519660a0809d0c2d186e0e986590c3536862b28ada9b3f0a1c2fe4d9d829e10740744d9b84620a041544aa395460cec1a08aae95472a841a38aa29b3312141cf4d97823a024402e4d9586ee01726c9c5090ab536462da85309ae70cb46b94d8f84a2193a02fc1eb00bd3636272850e9b17063c0dd4d89851226c2543cd8912460cfc5434d8986660c944904d878132084434686170bfe00040214d8586620cf44974d83867e0d245514b79842a2de22fec5fd1729199632286649b0324ec19289329aff19a41194d7d828205c26bdc1e303d6240a6bcc1e7122535de08682789aeb0d141a48aae9ae70c9c4984d7189ca1442503c5910b1a10a2299c55b0ab2139428a40078432001a297c5330b1a14ba4b6c48f193d046e4b68a07023625ca4b6c11d022e25b26b7c62301cd32ae1f5848f195535b62ce85de9ad7105425a4d6988c212ca535c56900d20e8a47cc2cb06c1239e0a38a6a91ab120c2ee48d391a6239c468811911c9234e46988d5023623e2469c11d022e234a63ac00b000631d26b3c025008a0b9e173867d0c0131fe63f805c9acb159c2ee4c77858e31da6b1c289166a35861518d5f8cee1c026aec38d0bb9356e0d982449ab313942984d57809600440e34bdd8c0a1a1c1978bdc851b050c14645ef8bde06f26aac2c7064a0c5a5dec3c9177a1a626a9c087010606226a8c0831819353e1c48d4d859a0d9a6a5c451020935260a380bf01dd351e1fa8d4585aa164a6a1c14d01dd31be242836318dd35061dd82d506d134fe37686c30ab934f636186ac9a7703dc1344d3987d634de2dc85929a6b00c40284d3387de0c32698c2df19b7138427a44d7891a135a216c3f308591b1624d8cdb0b161624362855c99b7126c66d8d289a5f176c09b8135006e01ba68ec4e51a3934b62dc84228d8f1384363855c9a5703641254d2988da126c2294d2789c61572692c56900d2))) (q (ReplayFast.packedGroup 6 0x22760868c85192e0d8c73784b48717121c0868279197a39bc0ab8467071604da441c47508da22d2151c231157a19d415148818a861f7a43ac3bf0735217e37684e119c9212624980df198d20ee439828110750f4e1e583d2906b34f42ae482787ce166456586af0dde10bc39882810ea11af620286bd19b520865d9830c90132c6413e80151011203e06a812b163209f4404c01907fa2cc2400c59709ed1ab613886ac87833aec3ad42258782043458e8245044a368441085c704f20abc2f647d19d7a1d82112c3c11d16043458e824504fa2c6413c84870fa208942f685dd0ffa39bc7588cbd03123ab404184b48ffb121c2338c951bb237540438e7e844b09e413e8225163a09141368827053a154403f81571a5e3a823e8c487021a0a4c15782ad0bba34bc0418dd5180e375a33ac5fb0ce91ef61fa8adc8edb08c43e843c18e421ef41e0876d1d1620042b28e1105ee124c24d843d0d8a0d741cc83bf10921ff23dece8b0eda1ef4400c43d0fed1ef6745876d087a20223b6c76d100e1db41e087bd05ee1594440880a8f7b1db43de880a8fdb08c414089708f7b0f0474588b30fee15443de85e9182210bc40047bd8f7a0f143f647bd8b321ef47598551101e15fc36786cd0b0e2d543598ac5093a20d41408e75182221d42eb8e8110bd203e11887d28edb0f043b6888300ce203c2b282f70aa2143c273889e91071db44078e8b0ff20f042a885d10fde166464688718f7e0a043ea476d87821db42b282f70926126c362835d0b0e0e641d083bf005e15ec29b83588edb21c4362835f0ed921c643883c10aa21742438c3c110e20bdc6d085650bda22062a88e730a1e145c08484e715b921f62d8887b84da173a438c6c506be1c6242fc5af0b260fdc650485d87ea164a42dc3b306d50f0674583c11047208c21e84410fbd20b6094824a90473a743fc43c18782203c7458e949043159475081091d663a04287851105e22b72356cb1d048916065aa8ac51ce90f0642f83c10bd209c41228247163a142409585dc8783217c75983c1092636842b285c70b8209141238501035e142c58e81290b2638a41d043c190be152c2b68e8b0782220c1e0885f1d1622cc29b85990d5a224c41c8871114e0a041e185808d5b0f042cc86ad0fde0f047458eb310be152c2b68ad906be0b6c75a836d06162a92356c85d10f6208c1408c8c8783217c1ec8e8b0476152c2b686ad10122194440889d105a0f0453f48099cee1faa356ce8b10be14dc2a588b3104e03fc2cc86ad0876208442d828110111ab621d86ac90d309b412346ad8d5a33aa413c279163a37ec122826d104d1ab635686af0d861bfc73a8e7710f9217e42f806710d20bc444fc5651be609f40848add1925217e75b85d11d1622cc75f889f1052229c42f8eb90b320f9c1408e45114a1b9c07f849f1d831aa422a4ebf9d163adc75f88791d723aea75fceb91bd53ade2e88e8b06e23ae475b877315b23af44494ad98b320f9c56c8ebd88621df256cc85d111a208c24f828115b13ade73b8eb69d733acc7458e4502123a0475a8eb89d7710d43b74eb986162b742894eb587ea3ad275bce8b0ee210ec3af4eb58b623a042c94eb381b63a660db824a906b21ac14088348ba317a413885d0905b08c44164e459d322c6458e801100320c2c289486980ce1594740850e9063094c13b4827997a01fc0ab8d2e901320244348831104e0d7c4164cbd84fa32f413c480988ea1b9c36086ef0d5e3914675880890d31b9c36086b30d9e39144348d8d846215f266fc2ff0a25220e1ec823b105e227c4418cdf078629fa66fc2310fa932862a584e51b1a14446508d230cbb065429845878d9e1b345aa8ac50bbe17942c38cde8ac31b3c3668b55158a158466e865c9d6339bc09b8d2f010609f46ec8c069d5f16a42ef4bcf8d662f3a756c3f30b7239e2755c3b906d137ee13e8279044a37ea754c2310c1d38be2728e2e9d4f13942894e4596fe138c66f48b39c8a22ca752c231055104d61f38aca80df04d409c80a500dd37ee6fd81db1d47004400c830a916722cc23b846d113922ce44f847111653a8674c8b1d0a213a7e2728ce099d70f9c6754e9d887e1d82033c4930aca004c03383051c453a0627484e71d013a6e60d84249d3313a458c48c588ea11bc4624e978f1a3a563b3843b0ef13a4e1298e648b0308c42c04df39be63a02748c1a103b2022a747c46d116d3a3632f828f020e03dc1304e8b9d0e0c1c17980df049606bc740445786be115a73ece7d04f23a260ab81349d0f037c742c49108253a0e21b84410eb93a0600d8a9f82122c62513c76108721df2512ca25153e13145134a25897a12ec5124e7f831204da73ec135027202940c44e239c460e82595c2771656164a73dc2cd06d139e627485929cef0d7c3624e7589c6337c4d84e3d8b120a1c2af8acb1ac3074471e486d8a96173a424c59d0a7a0f8a339c49d10d511666b085e084f721241af827b0ce616a422c886c9093217c70b88489ce72c7428b4c8d86be11c464686ed0dce07443618ac504ee0a1c32e460f8c1e2e52738c1c30a6139be0b282789cc7385c1448d6088af11b437386a90dda1b0c24d84571a5203fc2c585890ac61bd40e88e6288b3127c2ef427b90a6158432e855d03a20a1c2c5827b01fe1162339c5610cba07441438e3d0ce5) (q (ReplayFast.packedGroup 6 0x4d609a8726851f0fd4671426f99b20a3c1358b2904de16e474645859d5e2d5c2af44f78b2e2b7a0f4c54103cb165c0f286b30dce13dc36786c10afa077c55e41e583d21b3c35b8b551a16079455e4583841e186a22dc4330ef90ff6139824687cb09cc1224313876a12ba13dcd170d9907ce1368588826b07cc09a8241844a20320f9c24103e60c4c09a845710e21e142cb8c8d0fdd09be7328262848307cc189813508ae21c439a88071666124c137826d048a068c13d824084df09bc237886710960f4e1188e6284df165c3ea88dd05121f22120c5970faa160c69f41f383e609042f4822504e21ab4123812b0ad617720f9c4930626090413785e9026a09c43568245048e03fc0d180df024a0b0c15f822f050e0f4c2e981f304f711bc3b941f3907207cc13d43d38f0a0f4c42785a90bc21be435b8d0b0a6e2be21e9c5a707d2127c68285e2854f005454f41f389c21be437e86b70cb62d542fd84f903e61574380857e84f71b2445f42418626165c09a82a7048212443aa873504f616cc136880f048d09061538313026a09041e980df01fe091c125826d03461f541f288391052205c41b835f093e116c5c98b3487cb201c2c282810b2e391c37686af0d7613e416c841107ca2b3422a849f114909ee45982810dce1b045628e470d5e237413d8676854f04d424982a704830c4c09a875507fa177c12080ff107220bc40b88371c2e0f9c237849f1a090ff611285b31cda09b414d8809048a091c084803d07f9090609a83130eaa177c08385e504ee074433982410cee11bc71b46778512214a120c78508de22bc24f82408ce70a04330c59710bd17962568287053a08b410f85e50f0a11bc457849f110d17962cb88dc8bbf0c4c13c880915b209f22c2c7ef08e2201a153c0df0496068c42487bf0eaa0a0415386b91a16150c3f143d389220f4a189c10d113a0434356831288cf1ae46ee4313890e043418983d381be39f2189c7fd026a227c0f7c7d10ff104d60f78457026a07bc13785e9044a09c43568245048e04340838129024a068c06f812b05860afc2ee822f043e0a1c1e9831288af17a41388c1c826b07bc13785e9044a09c4356824701fe043406f8125057e0a1c3c388c110a2178c37c86ab026a2e8c45843d383de17a411282710d5a091412381a30256049409485dd0ad617a4161822f057e0a1c24d86c506ba17942c3857f0df20efc35b8e5b07350c4e2b584e107a617942c386f90afe1adc5aa83bf06250f4e270849d115a213421d85a9111617841e986f90d6e2d54189c4f90aba0b641ae839a84832af45ab85e483df089423381ef04820c4c2c2878716661dac22b85990ee9161641d8585050239dc41545859cee2182189c22508ce07bc12084ad0bbe1e1c460876b062616141af8e4b1a52233c357836d05a60b5437f85931ca22cd42d78856862709040f78467044a0c4c2efc8611cee21ca2c4c0df048d130e1408c2112310ff607b8bf504cd09060f7846704821c7c26182810bbd0c4e0f7846707fa11b418984c38d8a0d7c3964313862616221fec73307fa11dc53f84c311450ff653f87d2862703fc330827884831d4c362835f0f9d07be0f7822507fa119c59988830fae1e1c3ba824105021cda120c49b0b321acc18986f90481177e23685970d661b9c37c86a90d82126c27085e51c7a177a330c28711b907be1fe87151666119c38f871108da165c24982810d661b9c33886a91d4a059c33081ef19d5198624d846d0b2e0a0435986f9166a1d04362826d0b0617560d182448627126c23686b30dce1be435486c10bca33ac2af82871ac107a6270857d03c207a41898abc8b070d7411882810b2e175433081f300ae1bb435d84f905b221d43f641ef81fe09f409b81d100ae07ba1fec673044a119c1fe80ff1182209c3c3846d0cee16242c18585154a2b2a413c8c110de2c1c439470180ae0b641ae88748ce70ff407f84670ce619de5408733160e1cc2339c59707fa03fc23386730b1211b43bd8a7f0987169c11882810b0e177c2bf8701098619dc752458985021b9c35486b30df229fc2c487d385021acc37c883f0ef519ce339846d0fa519ce3398597104e1acc37386f90d52218c2c4cacb0b12177a431c86b107f169c2ef48278ce6124c3a98b07107e09b4413824701be218a41fc673107e3abc37c86b70d562d546758acb157a1d3c1f281e501be3972583c5a717462a9635786ff0bbd21462d385a910a12a0624d8c0294ff126c24e877a8ce7126c339488784622a021fec3fd092639f413c8b1900222c7411288870b6632f403f815701be091409b85c30b8a012c2ee8395072e29fc1a18aa4910f124c73e846701be20221fec27904fa0ff44438ad9850e07442cd8ad39bee2af21fec467092639f458c8019002a037c1fe4abd89c2157a53fcb9906a9119e3fe810d08ce22762d883f3110f2b4c58c4467821a227413c828704fa2ca458c8011163a0fb42c8858f14fe121c122826d197a0e2c028807f010e39bc56d83e108ce171c298835d0686221a552c885085e223a443cdeb1a4e221a53fc89f0ffb043413e8b1d0ffa0914737826d197925c65838cda83df0a0411881ee913f043444f8b1d116b09b4122489f913e121c08682791cfa2c7465e824500fe39bc0ab85c716e2119c09b838906b1227e243838b0bb9) (ReplayFast.packedGroup 6 0xf060348d12873329fc3c2849f0ef90e2e6f583c085f3123465942a9818a164a153c493192109be2498c6c80c7018c09b41e58df635b20e0c291187d067e246869282ef1d3c3a684310ea10196032826f00ca05dc09a848d0bd605fc26a84db092e04d40bf83d50bd615046cf82c1128209da0bbc135091a01942f5817f09aa05dc40484db0eea125c1e883cd07aa0efc3398457054e079407f87f707ce11bc22a85870d5e15ec37f85430ff905de09a848d0bd605fc26a877509b60f3438084b680cb01940bb8135091a037c20982d90a82167449b4177826a01941cc81c1091a243c06f81f3048e092c6e1841303462c742c7859105b20c0c2ad81071a763a4c27c8051053214c435a8241158a1b041a18e75113501960e0813500ca05dc0cf41e98b3a165c49b84011bdd067e2a0859d09c2123421b83d1172a2b5449b8ac70db6068c16c828716aa205c1254177833e05dc2a086c509ee08c42008cdb0d6e1b3c705419f8a823aa40bb886503d2113c3b68e0a80cb070409a82f90e7204d417c83d3099e1ffc3ab8177026a0be42cb819f02ce01941df857f08de1fb2032c2810b7205dc09a82f90b2e12343e9880b09a6019424b8775094a0e2c07f82a6833f08c41408597055219c4359846f101505de09a810d02ee09e45968b1d079a0a6c0cf824487a704d417c87ff026a0f440bb82f90b2e1f6c140880b08de237437382870d820d8e39a827682ef043413c817705320d8a17cc5e7167507060e085bd07fa0f4c0e082f9086f1cbc21f872a87a704d40e0843710120be422c843f07a5116641c874f0e661dc217cc135038212341e882f909a634643ba85d708b232f2362c6c50ea511661e885410b3a138456a893703460b641258129031510de09a882d07a210dc22c84d7887e1dba22cc75d086f10cc21c883887030e042ee4177826a39bc0bb84d2873333041cc438b87ce11bc3b542a784f233d413e41c1854e1f441c584d703821ffc21b881f103220344124437854e1f441c584d7038209cc15387d10716135c0e087ff026a10dc404848d048a091c58e81b9025203fc00c8459061e125c71185d709a9135e09a82a70fa20e2c417824704e604d40bb882f049632f43c3827703a2068c2f385b10b9214dc261cd0b0d6a1b0455e438b8986133c09a882d079a123465985e70716135c26a8107096d133e41b87788987130c3dd873108621caa261c135105a13241c584cf02ce12342cb87cf07a610c43a1877b0ea211bc26143d38e7a0f4c3a647cf8e821d3c44087ce907321641e98842906f1d9c21887828fa30a9c09a83d1105a0be40e084d30ffe125c3ba8cbd01fe202422c881f107a11bc1f387d088b3165c22c846f07ce115435786ff1c8e3abc420445988b221da17cc13507a220b4404848d02ee20bc65e824704961e1c093883704ee02240ec82730b6238240dc82f9073520b609a848d1072136c26985d70eea32f408684b701120ee441b882d15fd20e609a848d02ee20bc65e824b021a049c41b8089096e13442eb8c81073d20de14e8c8704ed19ce09a848d0bd617740bf84db09aa0e3c1ca8775081604dc1f683eb0ce520ce2148c4508451d561ad8e2d00950e6624682f507a22d0c20983ef0eaa175c1d18399025a2c0c2694755891a136c268812d16060e6a2b1c1d10ac519ce24685d70eaa19ca417c1771057049465e4829871e136a2b1c35d0ac5209e040807f0539135e09a848d197a39bc0bb84d68ce71234339812509a9205e4078abd06ba0744735839a901f13842ae42a7826a0a9c2f383fd81be0ff2153c0df04962c740868107054e04d4487848d0bba15ac6e184130ce60fbc18184b7003602240cb8e4c8ce7104c1c784d089ef0a04339823103a238ec27b44d789ae04da2f2c2e10bc9135e24685dd072a135a406cd3116d2385a404c4a1122d1ff675788468fef1f8c1df83d1112a34c42a187c98d6e380a0f2c833116e1f8c1df83d11112150c3e481e48fc717ac3eac17f091a136a3e9c4d309b612942eb8e0915fd1f4607f88190b520a2470b8ad30df20744355827708aa1e1c24b84d28aff22541188d310da215fa22cc2811cd221542d4845887a70a041e947338a8608c40f2844f0af9067e13c8b1904fa094c0cf8e90838304d46ed85e70b6217242468cb3054e1ccc26a84db0aaa12943ba83d5072a03d46d3842901b6090c2c883f500363a440e082408f9f0a0411882891ac60a8c24b8e308f93113c2bd478782fa049401082468eeb041c737476b9d821b9a2b0c49709a911661188458889f161c22785608e6f16bc39b4755896e0f3426d47378bce2cfa39ac1d115791cce2f38d188e5b020c25b4701821a09e4148829306c5186e1448b7e86c704d40868b2d01160d8c2518dd68bcb0b7c43f443781b60ff2120c3d5079a022a112c491081904d62f282410c3604d42f28225166610dc3bf46fd8b6a164c366c4eb1b551b26733801a8bcb179439046c588de07a2354c49f0d511aee020830d0d5b00640dc46a98db61b643558ac5167a115233bc4750fed17962f2861b826a10f438d45e5844a037c248824b163a043409a861b0936196c1f585e48cb710dc38e461b993e10dc3bd45e58346104416c804109f206e435a8197160a2b1413b859b1c35178e14e822d045214ba137c2a704dd177e1fa84eb1cb1)))) (q (q (ReplayFast.packedGroup 6 0x27921a4c38f076a00fc1ee863101220d2413a88ed020223bc19989de86931834428830d0a0e13641a4805b003e242a428c05704060bcc2b5484f803e016a1a4c34912120ccc523434986620d246bd891a8c8f02fc0744621823e112c06980df0e0d112e14f84b9023e02440b986410c0605bc0b385eb0912136c513832105f60d2c56684b9053e05cc32086a307fe12e419086210e461504225462191ea2b6449d4445817e040a0b7c4890bd6059c06984d502de03041358c4482df17ac15f85eb091213540b1816e805300a46008d7900b505be2f5848909b61354161821f17e104861dc84611a99034e048811f0242009c1ff84b9053e05cc320862101a5048651380570fa6343408f85eb088a238c00f812102de04fc0a286470e6626920b7c5eb0122289c08f80570fa61114471801f053e12e4427816e82430a7c47481670bd6241c0908993027e2142474c14110a1238e686816711e6241c47188e8888b059c02b87d30bd604840b38091144e047c2f5829f091212e4222813f02de18fc31888fb09aa241c080899891f7047c5138d0d00ae1f4c47d833311c7238c20d870a91f723ec483cd0d0912058c20683f101ed23ee0b385eb11e7122426a48e58336148c0e4444591e6239208fc1670bd6045408c811d11f6047c222812111e70ccc4d04647828a05044ce4445823e059c5138115023204742f588e50243122456f411f93a2289c08a811911f60c8455281670bd60a7c24484b907fe00fc26a83b5132a177414882c3071e2eac47680c304ea378c4f1811f11e60cc447a8507061a2ecc2e2855a823f125c143811f0242024414f8d7d0c8218fc5bd86a30c8e111448e891b075a0b2c20d831f123e14646174445888a106c48a820f19ce090c483444595ae11124f1cbab15ca007c04883331afa010c0b889e513c6181c03b81e31afd2b9600f80910c82180c02148fd85a20c32476cbab012212e4476814102e219043018c4f076a15cc47e46678cce08ca56fc4d518d610324e8c1670bd6122426a85eb02ce122455288fb06420ed44ca82c0939f050c4e748ed91da0ccc4e849958bba0e3c58348fb954a046451381670bd60a7c24484b907fe265426a83b501b22b7c15f82c104d602d45728c45012223ec47689cf159a050c5eb4ae582be2a7a56fcaa5199a0e3c24485eb02ce13541da8ae515be2c1c58182c2960f02d41ee4b0384e21d9a572c4890bd6059c26a8aa5076a0f5c0e04adf8bd6059c26a8287092e047c0908ad691f7024447d4ad98836110a47dcd7d0c82180c3518acd0886106c47d4ad385960eb418c4acd803e01124cac9951b852b2e03f808707b926560b38091144e343408e8119022a015c2f5829f091212e41f884d518d6239400f80450c0a190c6be8171132a04f407b4abd88361d72553c3b31cf52a960b385eb0912136a542c00f15092a7e3428276950b005c1864a8182822f840734a2782ce17ac2448a2694ff063c0de4a2795c6136a4a0c5e709b524fe0b18ae48727027c1c942238336088c0e34923968e246601989178102012a399c0c70e6523865fa88cf84d600f412348c180162d4245fc32b187111a616a846908ca144c45bc2cd1d5522c606080f8915f08ac0e648ad82c203ea251c4a31c6a118a454c1c104ee1a1415e48a588ca11a41dc81c104f1228e2f38c10913f16c42e742d58b22119423482d51d5522761dc8366854b0a0c152489b81be32c2443ccd110ee1adc14386cf1a3d21262f082871091198e55f840a85170544145866291030fdc214487793622da46ee487584d6091a439c26b0489198e05083ab0cc521c63a882c1045e183a2aece050ab921be581842290d708446e548678252044a432c3b11aa9218e1d4841b1aa921861d682cb062d217e19f83771891217625e81451bc921660638de2856b0ad42ee4857829e308a201c2c7064a100c172460b8c16365a42ac099008d214e23b86b290a3025c0b5884f970a0112426c329154d212e2c68266909308bc15e484785f63472421c3a917b9042e243810a84df01a413748418ad237d2049c5651939017e049805e8eeb12043ba47d18ace1f4241fc483197520f60608dde9077006449f466d8152305a1cec1430cd90e6e1ce85db073520e619d8025008920de32686050086000c0de423797ba0cbc31486d5001200044704235846e08d4045482f88e217ca416c03f1642038a40fc031009d0c2e01f830a903302cc5c54817844225da406c58f0199202627382f30a1d1ff628b851109ce0c2a3fbc58d04c91fb629485928fa705fc63c47d189d206b428847cf818a04e23dec01b021209e23c3c5b910b9055e092827902ae32f23bac4a119911dc617983ef08211b7e2da86de8edf1dbc45d847711411dbe23a847b11511db608480d502711dae1da84b48217035408581388eaf0fcc69b4753806a01423a8c287158d1cce0ad80f68e6300ac615472f855a09e2396c2cd00351cae16983668e03099c131816101ed1bfe69b84550f791bee03f872c8def08a40e446e7883a239a362c6f704c11b067418a268d5f099c339c0c90b25161e1968347124515fe28884e709d2092c27cc0d5003513de01d8be48353008c0d443db876a0f6a22cc22b039111562dc86de889f288c49389f1150a29bc6c78a5a8803124455f801b01ae10321e9c1b30415) (q (ReplayFast.packedGroup 6 0x14e1a880b500a52e2e1108b8a9943025c0224bf997f2255263ec0af00a52eee04d809f1775302e1918c3697df106c4a34bed83ea317a5f2c09d01322eee4a5801d11a12e8e199895a968f18b4345831c95eb0ec44ad49138a36256a457cbb112c9199e46889570542084c04b8b47129a199c0ee81df12a2066c0ed46e9849e071a0c8c965041e254c0c88ca280e701cc28c88ae80e701cc3748953172e2e8c4a646e9841e19ce1118950867b02b410e81c90096251c01a89590a3200744a58963049e0cf44ad841b16ae2c2c6e44203865e2f9a050c2cb063100764ad801d0142258c5f2895f15c625545f98af5122600440078bf9128e106c101867308b22592339c1c51d4e2eec215880284072bd400880a112c62f944af8ae317e6244c00e82231aae072c753820285d309445a786510d16106c6e4401d92ca253c339895312b602844b18be512be2b8c4ac82c70662146c10880ab00962fcc00e894d1226063c1744673844202ac601823e8143256c4b286e901420ec41d4896112be0d4457640a181562b844ac8c0b129e23945f78d5501421a244a38b5917da093c6c586728dd325546f089528ce72fcc4a6463b8456259210bc94704ba255a0c8c52312c6020c03f8081032223440578c8d034f257c2bc8952832306440d1895b0a46258c28c808d0106008c19a804718fa17fc300895d042e19144a981df034e244c2bc82cd12be0df41b44217816a257c65080b1129602d44af808d010601fc3118681004614644ad832f19fa1b2c5f3841500121814321863b00ee085c4ab89650a4e14a43398947083a039c4b0824f162612d414f84b902e119ce12e867301f918ee374868d128e04fc0a1894912ae097431d4ca3816a257c650895b0162252c05688d1028202d44af808d065e08dc20e811f12c2180c6408957185e2592650c3a912b532761558b1298e3105420e85f08297053c0a58145128e2524638894a992b08a400a8c950b2611542da81ce992b0054114852717c2073a649c68117c22aec4ad85190a460c7419a8962992325545b1894c80ab01544ad4c8d815a022a642c14304261a32640c21716f92f7e108821512a62f7c4a84c7f976633a2624c259128d015661c809f074e31244a988e500aa2df40a1814512ae25844778964989331244b08c6911d62564056809f074e012c00788bf0d322dec4308863082a251c635c16301ed312663488eb013e0e9c25f83c90d322dec20b886080ab2dec430841500aa050409f89470e66252202ac8e5074e027c346869505962dec18c8519013e0e9c45f88eb069e015461fcd5112c92396106820f042225444a788e512c930e61918959006a0c840284c2b8632146c4b14c23815633fc4688c218656008c5f34ba3804631f23e0c2ab12a917c607e8946840725444a689530406077c3e040a19816253c10880ab15c225641638bf315ea014c4a6801d06a2063c4af83a90142218c2f886830d1225243228b59037609444ab8ba3182f09d44a84c0b92ca08ac29181c900222bd2603c35100a5300e15b895497df105420d894702aa2fba5f3c09b008d2f9629b80ab077e2f941a9805297cb00d457a4be384b225525f0c25312a92f764ac8aa786fa2a9a5ebc02112a903ee65f8950804304f45eb894b1826031c07d89490292255c156882700412f5e09f8c6712912e8e0c88c0a973307f427b4b938a9a159c299482390463a5a384c7090e1a10f43874b7f848a091c5b4c03d01c50e161c28c5481e703cc6544b578282106c076499f811e267a5a8ccbf174e08225a1c6170bee2cfe0048316967b09f40ae8276966311d423c8796965b1c8438a81690e052c1e057881e8f3f0a04141879e96070dc43054933865e0c8c4994ae5815a014a56fc3eb1cb12b5e17d8cc319952a9617d8c5695471224651483586be20d422949058902177246dc56915b5236629b8335154505ce28d893c8237046c0b948d791b2241446b81df11b524160f181e71209244e4a684f312b1240e08c816c90a31a2c42846e38dc62f8c6a548d991b2240c0f5891294bf15946494a478aca143a513c3a3073e0b641ae86c693cb27940eb827693cb006c088827893c70bbc1b28c6c93bf0a1423c86b293b70b8466d480f86ba203a4e8c6810d4126965f38860934305fc26a499d8d0219ea4ccc391190520e604a886106ea31fa3c5c09b1071100e21e878a805b00b420149938bc22da4685491f8186378a337c0110cdd24762b381b31ae1246e2b38510922b02ac0c1490b891e0c04205490988aa006a40bc3bd102d241e0af8e6e8e570fcc3954665828e04fc0a589da834b026410781910046077c1198665034923ee04c820f00f9199e3338b5a91eb1204246811291e712443314039807232e2478cd0d091200fc20548ef877a2e22476c5650a2d23a6248841087c714e42d283e29033089c40c48e3843206fa173c02505920ddc173808f008d21460a1809f0c3918fe24784128c43134405984d48897166423e86b286932ad40e6ca5f0a362ab20b9c95b135204644d0416f82de204c29c881482df150429e8810823f008c02240d3839a072412d819c80533334310844b053e12e408f809102e618fc306863102de059c2f5848901a6136c26a83b5144e265416182c10522090c1a48c0110a20404476827513c600a2428c8f10666) (ReplayFast.packedGroup 6 0x18240b886e8829725941de8961031a2eec1d28195033625344a881df0b06052c0a78151042d07864578bdb03c2373a119cc4512c1078605a895f01f72554127825904a6251c07d8956837f008c046804681fb003445784150836251c12e80fc82e3093c07a40538982258c4ad851903c202bc468805312a60edc2918233129e08444a58be5077e23245d18049106e21ac2ff86070c8601e457a8b5f0cd205c44b081bf053e0a841278b1312ad13060f083b7181908ce040862a83c3258c0298953180e2344291894b17ca0edc1df88af1746012430286070c8619a40f0808a82e308cc0b8816b050a13020f0cbe5119208b4113895712a2050c60782a103c205c4260c4c11a0d01f60a1807c8a472f941db85230ae225442ff856f129e08ac3154571803a23445d180488adf00345af8b79169e14641278c13128e0944294c57512ad148e457881880a7258c1db80b5044215c402983dd096a255405a8c5318aa15a411e40538a46253c02988d10a320c841a58959004a25546f08c5b1296255c65082190bfe194c5af8a7f129912d61ee848b07c10c7e00688af1869073e4a38bbb12be22bc3f6895b066a025c4a5808d039e31340c4896108561074564875c839f2f944a980971806252a076c21d101901f6150817080eb02d45c54021915e00841108bf08043252c468895300ea01e403e894f063e255c1508021049e03b425c8a8102e20004320860312b60ccc65040ed849e01e41d288af096a12cc0e78415089a33c44a4861501d9008646880210ccd0c7e4a588d100fa253c0108529063e073e2b781ce863f22bc678831f129114a646880e5074a22bc1208ac9185e14a44ad8333075a106c3ae895d0e5610a203ec07500f201ec457864f1b1e093c4ab8b13053e01f46788949063e12e40b88c2f0c86146441b431f80f20e9425a8dc7082a113430a86d480fb003403e81cf92ba0eb44ad407d8ade1f4c6f14021845608b44a78d8f12ad003645780170042251c4ad807d129200341d283b1075a0ea44b2896112ba257c230836715ce15bc4a5824107a208ac110822d129e254c4ab8c7d1b1e2342006c07d129200844a3800d017222bc18f89610dce215c4b283bd0116073c4af8cff17f6252c32c8952839f073c30b894a839f256c0e7894f0656259418f8961102e254c00e88d110d614640108947001a1b9c42b861d0c26053461789568c2f215c18f89610c3a1b9c0108947001a02e40a0861690af1b9c0e7894f0042251c00680b90fda25941168957029a2f223f6cbe518be254a0e7c63b063e258403e8949019600844a3800d01720054457861d0dce25942bb83bd039e022c1278b81029a255c64a81110df51b9e4ad802117dd1876457808d1776022c1da895e8bef18ec0e3431f92ca17dc4a982210fda0c7a2fbcbe5063f00844a3800d029e256c20e80b90c2d03be2fb88c1063d01f603e895317ca03bc4b280ff177e09f203ec96500fa253c0108947028e256c00680b9115e08843f680ef011602d44af83a912aa1b9c5b58961049e094464e895681df25940108947028e256c00683a507760ef41db861d12ba25844af868b059610741958316818f2f0c4ae407d802a01f40638be51b52254a063c0ff00fa215c00a80c701dd215e4ad8021115e0e941d8896512c208ac04580cd07f60fdc37d407d802a01f4114880d97c2071a03ec07d12c609fe291896481df256c0108947028e02e4006841b170101f607f895b0042251c4578537101a08ac3f6807d074a0ea4045895f19fe03bc05a80af129617fc4a9862316c2093c333407d804203fc29b880d04561fb42938947028e256c00680b9002a22bc03e862904fe215c6a48961082a0ef425b83fb19c2071a406c80d0a56164406646e98dd2011a5efc8550dd3000c0dd427f802a1ba2063c24f039500860108965044e031c116827e8043259401085728c6709544aa402180421fb44b240218c66255c5ef895504aa00825efc3a5018e2524006807d0c6a259405c83bd077625846a5895c88cb0dbc1b4848508c91fb6457808d1776022c1db895e8c67031c64c40ef92be02bc468833500910036006896481932f7c077400d801a083405c801501920edc1de83bb12be256c4b0895d0c66073c127832b0fda251c20e885717bf2c2c43047ed802a00341068633039e1b8e063825d04f118ce064895b0776257416583bd12c20edc4af800d00f602e428c852312c60cb418c86830c62352c2bb80cb12910326106800d002a03240e485778a4e1fb2064c017041a02e445780c907f6032c1fb894706de25244ae85770a32256c37184b712c100361068965001a15ca0c7c3fb096d00364a78965077625744ad82cb077a25845ef895f042a254410889530432255c03d80b904ea25242288d4b0c6618dc5bd86911ad225646dd894d031e003401188d118d230e46154bdf92ca22bc1db8bde97db22bc07b433d829a180c5dd8c8112a217fc34080e500121a3410c8213129e254c19e88d117da32fa19ec19b197e088c291833c81f705345dd8ca3195217fc30186810c46039c004895b07521b2c640851901f532a65dd83450089328e0a680050002008c073894d0c5a2e9c3458bed8a321b2c4ad465398b6255c10c8bed12a2064c3298c5f84422592329cbed12a217fc3298c5f03ba074a5f6c21b17d9))) (q (ReplayFast.packedGroup 6 0xcf46b7400d92aa00744688001011a00344a68b5b0c021914001821912ae08444a982ab047607744d9400d800608644ab821112a60aac10a805512a1001e00180010162254c1098957041e25444b28211129e01ec00e88d112b6001c2ff80fd1925001e00680008007000c4ad800b128e000400e83a90762257c67f896500422582001c003129e001c4aa8b630495000e003800b128e00040468075000617fc063894b02821a32001c0470005031e156895480eb001c00589470006051c0a7894912c2011c2ff8b5f12ca2c4c1278b4f182d011e000800b128e05044a5800d808e33fa001c00d12a6002c4a38001011a0074468868d16fa2d346c385ff0c96000c02481bd062a256a006c00b128e0004058894b028202d44af808d003a234434685ff0a91001e000808d003a2344005894712ae05340068007129d0036006801d11a201d4011894d032a17da03ac00b128e255c0a6801d11a200040468b4c801b255c03a894f049e002c4a3814d0002023400e88d10d1a17fc063800d0f162562063c001011a257c67f80b512960e744a9400d8016251c0a6801d0002023434685ff001a0efc06380b712aa096c0b8894d1846256a063c01d01f6234203ac00b128e255c0a68001011a007400388d080ab07d411d400b80aa253c005824f00ea2d7c000863312ae238c28c8c3e8017002c02a894e8017256c03a86810002002c058894b016a257c0c68415011a0074468800d065e0ea4430831d12ca257428c8c7512a208543098145046501d62ff8001001602d44af8047811a00742a488d08017256c4a98055129e08440c68415008e17fc3408b5f034e01d40a881bd00160c6a03ac18d082a011c2ff8681034e254c02a894f042200740008b5f001a257c05b83a9062e002c0dd824f1825011e00688af01ea0074468895300aa253c0c6841500020234006824f0b7201d44b0841f066606fc023894d004a2c1463f895880eb084400e88d100020ec403a8145129633fc195820317be001462e865080eb0004046801d11a203bc0a8895f065e184a02ac00d115e2f8c07a400192b60034457805500f2000202ac14b129e031c4af8151003a234402a821117ca0ccc2f74001800230d40e783ad00ea25720e7c0c712be01540a5894f04222f9407781518a36073a03ac0c712be007446888af16de0ccc063895f00aa052c4a7801d11a2259402982270a3625445bc865116be1a2c2ff831b000a2152000c0c712be01540a5894f042200744688be5128e054428c896500a60cd403a83b112c2106c0008b0112ad000612888e30c9a2d7c31485ff1a86000442a415192ca031c4af80550296253c108801d11a22f94029851b066a17d44ae8c7512a22de45af85ff0091031e02a814b115e05444b280c71ba62542063c14b129e0074468805504220ea45f2832f0bde14644b28151018e14a20f0c45d0225031e0a5894f03260ea400e88d1065e01541088be5001a22bc0638b7d0c26192c20a81e10375031e1d4801d11a20cbc02a814b129e084400688af029a251c06381bb0ca22d7c2ff8855000a03dc20a8c5c818f0534063414b8c76052c4af88af01160edc4b2414b8296258c2bc8054829709fc02a88af0392052c045405580aa254a0d3c01d06662342063c24f17ae251a02ac055018e069c11f8217843e09da0f0c24f04a217c20d3c8af0d09031e02a8965018e2efc4a840c783a22554155827680ab256c04481e1047e0e940d38055003a234410b894f1806252c04b8965077a031c4b08b7b136e1f044ab40c7803a234402983bb018e257a10bcbd30bb601544b1827f16a107860d3895b003a23440f0895f12ca310c5f583bb12ba2f0c34586090406008c4a681ff18aa25520f0c055039f014c4b241a78a3215b44b24055803a234400688af00aa14640e7894f03c22e9c0d3894d0046256c19a8965008e0eec1de85ff12ba2584340886112aa10746248c70839f244c02a41a7803a23440068097039e2fe44a5419d833a072202ac05512c901d619a85ee80ab007446888af00ea08844af808b077625744ad8bc30d1618241a38bbb00a905c60ca8c7e80ab007402488d0803b05c428c81a700aa00744a94055834e05c428c895b12ca01544b1800d115e085c4af83b715c6022c4ac822b044e08b419382c7129e25444ab8b790ca20ba43458947186a0c6a10bc0550af2258a0b8c05512c605c44ad805512c60a344a7851b12ca0034457801d12a615e44af83b715c6022c4ac8227045a0c9c4a8895716f21944174868b128e30d46e4401d92b6259402a8963003a252c45780750442085c4af808b12ba2eec1d4832d077a0b2c4b08319097e2dec34c83c911d600d601a804a851b259422c80110096069e02a896302e302b405781a680ab256c02a895311ca0a344af8bbb003a252c0b88947063f0ea40a0832b08362d0a02ac965051a257c00e894b115e085c02a417182e2257c146c35118f905c6457817112a60a3400e894b00ab01544ae428d92ca085e1dd8221191906360068bec82e3256c0b88959006a30a20b8c2c706460ea44aa801d1296003445780f701ea2d4c20a824f12ae0c5c343866b051905464ad894f04222eec1d2896507760ef44ae896105960cac0a88b7d16f6105c18b4151801a22bc0a2814f1296251c00e831f11a22184344868b16b2) (q (ReplayFast.packedGroup 6 0x2e1a050c033032a21ac58b88af0642072c0758837048e373428c8195038e08345a483a917e609644ee89fb13ee214405048af832a00cc1668be91176088c0e38089115e2fd41b48389070e081a457c2cd115d22ee0ca803310d721ac44948af85ee0da241bc9f904b22a3a075c923106e2b8c0758bf3146d03ae0ca803301d6224e48b81c881d70c8428c88af01d618b4345889281d7093c41b81cb17e626b405d841b01d522be41b8bf31461222e20d8b46906f20dc44589190da62e1c4354893875222ea445c195038e0834115831f156520de5718195106e071c1158ab6906f2b8c0e589c5049e2c5c017898d18f60774594883683972b8c44588af01ca224c0e58aaf0836030c50a80c50066012c0178081131a1b4c08c8d0f01aa1c2a0e5c893018602e444588af0282248c127832101ce189c32081cb14261314328802f1311072e05c8141049e039c316868b013e06541d481cb0a3222ea449c9230066224c02548bb88360c72449c1950102224c63f48af924622bc060825f02e122be12189f0912716dc369488b973e00cc0ca89230096020436985b718fe03142bb8a3c90d736fc435488588360322435c03317ea0774127886b13922fcc1238a3d005e09644c88c7b1401096612c892290d7090c54c486789b60564268483588e2138c41a486588ee39520a4c149028e05040a68a048293219409f814913ad21964e789ca90af16545cd43bb87760da2371c22306da1b8c42ac11107f603323d9c4190c8d0f8603f808707c113062608a8a8f5311fc23d87a88f631ecc23e847b0f611d2e3a0874b08661d0a427c3ed07f6038a41bca6d131a078c53e48339616191a40cc20f16f9203e3608766901b1b245b688608127242c2c880928ff72d5440747f18b2e25c2079c4a701e51fb632086270c8d1f260478c4e8ef32b9c3bc45f986ea17e23e0c3eb199517e61d385f88c4318840c084d48ef30fac212456182ce15823bbc4791c711dce06686cc8eb72b144d846e9947215e450f4651827e1942010c0b300411b9e1088cec88070094201431f813e0c7a368c5a71c850cb619689328947120425142a78aca0a9a032c4f100c91b261d688f88c3b17ac30e46a98752302a348c1f9166d1a260198bf4847302d411c4673811e2b32335c41710c919a62418c8a84ff04b413f428d824a0a32333c3eb11e1135e054899885470a04151439d813a0e72267c4d7099d1966445849d1125194e01e8b388ca302444814647828e191a0e5c1cb0392093c1068b6a8c9f078c42741e182ba33d2095c15f018604ac0f042b385661772113c227190d0cde19b833306560c9449843378c9e0cfc19b89388c9f2a841a2892e8c9b1224322c5e709a118ee46d8134871b0e3462a42a58922315a0b4c169054918de2728d5917a214aa319c5eb091a335464d462b8b2a37ba30ec48d134100861db8020854b2cd46af82a48c2f18841ee84d0890f12142b2836505e20e82037c487021a01ba30ac5970b3222122bdc7c919b509ee13d857a89af0e2c21c84d687171d6c219875c83df0e2c0f746079ba2134a2fbce9b09a917d621480c1106517c60868b18833b09941338229033917be111827704fa08a40ae829c8b07141c2aa457584e209122b8c3eb193e102c01f830d002e0b44211842902c634e407a456f892e380211bc3a9046d15260a0816c8983116c26087f08a53004400a80e28a47005400c8ea314be0c3a260c7fb08b60b6c3f244bf81b60354366445d807e30c222dcdb50ff50e8e1d1848506de0e6a22cc3b1097a105c18b89d10885100e19f885d170a32821d7c3af19f10f060628e18874b1294215435d970615d413b433d99c61b2218ccc8f036601ea18ac0c302250ba601b8e32851b030c0a9811284ff0294036c03700d909461fd83f915b908fe11f85390a7e1f9211fc7e70a862042001c8c7000508ce00a800f03710146019805084430f142bd421989ca153466f4215919e21ca101c1b101b6092a0f8c245194e06c4078801a83bf070c22a8c7e839f09ac15e82bf17ee098a0dfc4030eed002e005898312f2077c4be41bb8bae0af20c5c3d10315069e0c8878d0ef210bc3c14191831a116c3b9418d887a37a20a8c0850391052e0a98182820715a41ee40fd8a72137c2bd86d109e903ee1f5890a81df035465640ed850a016423f81f0818f0bd431f407b8ace145203bc58d0b1e2c8a03ac3e90d5101ce16c835d04dd01ae0708e53049501564f1856900a6006c0d58e5e80a706c4070824a8093231474788ba808f02a403540438ad20f02010c22d130100760618866801b0eac04a837508a2040c31b86350d2218441b0800500b9002e0058a6503ce290a005c1eb03c62902003c09f18a1000e6d98db080030084127800d129e002c4a380030002001c5cb894d032219ca003c021049e00344a7801d11a2001c001807b000202344a980b7041e25944a8895b00a62aec039851912ba31dc5ee40218016251c00e88d1000e000c000808d0042254c05b820f042625944a8895712b6014c19a804904ea17fc60f8948804300344a780030016251c000802112ae010c4a88191129a065407640438042255c006894f0016251c00e88d10002023413a894916ca008c6484021800202d44af800d129e002c4a3801d11a2000c03d8077011a328c4b280430bfe) (ReplayFast.packedGroup 6 0x1bce379827890f31504391486b894238fa428c0d9003521363998268906f009c19e481b8182099a357c6af0e011cd6068873487830f0472c43f587ea1bf23d4c0c301c51b5e36b87a910f11cd63f285e1972a1b6456286db16aa167439a8277050e178237ac1c104ed05960868d770aee059465e45619782158437a45f787d612242fb8d0c8fef120434946598cb2126c24f888c8f9f01a424981368f4f17b456d46338bd62e4225ac087096918760bf86330c391e8e2cb8d008f3f010455f478787d61bf2208c41104960fc41f781b10356006a3b9c0df19123a146e180411a651c3e2c8853482bb0574744470b8a52092a384c113062a08cc12546f38e660992373c79f0f460a1440d46e395de019236bc47d08f61e9a363c25511591a262b48cce8ceb15a4034820882470d7c363405980b2048a332c1a3019e092a313c5590a21179644485e511310b5624182d48aef080c2bb461f9b3619d46c645f983ae124c03485f9059e0b4c63645f98f7a006c13a87ce8aef32bc64b81d7004d14961778b4089f31bcc373446581b613e222ac0b11bd9114e06080f687f714e444343f9858e0b921cec56518290e061b9845286ff0abc2ee436f8b4e264a196c59d08fe215a12dcb250b1e370a12cc4a10859081e03485690415077e30f8646839705140b6418f8b5e17320c6c48909a105ee26f853909e9018e0bd8062829f165c70341498292250c4268aae82933704196893a8283154417d85c90bae176466241338b921634289411b9cf237fa08bc2a9080e194a075ca2b1422045c4dd40e7946e263463d89c481a303442a08db881a336dc3f440cd80a200060ca800104b5032e244841281772afc20840018066012c057800106a62fcc019819506a214942a7851f1246012c03f8083005e164c55f80bb01931e1c48440bb896e134c0d340a186fe0e02017c593004f0fec1fc801a801b16443b9400180660d3c57180a1162e248c02580810da616dc0b88027000203041548527048602ec4f74001848e0d3c05080330096020436980d10002009c49185b7162e05c4041807f005e2fcc5718b63019a0324065800d01ce063c2bb40e7819a36fc0c68bf517fa07ec57f8d99095d032e1a780330096020436980d1124616dc58b8bb3010600bc5f48259031900365b180b9017615dc065814900190326019834f0142012c04086d301a200040138195162e2afc2bb80bb8af227b2013c9230066012c04086d30b6e0d3c0508b1702e202e45d985190106093c0178bf315c60c84072802701ce00040648527048e2d8c0c6825901761ba40a08579039503261a780330096020436983210142248c2db80e7000205c405c824f005e2fcc295859308aa2fa41f880cb07f603ac37d811b03be032208dc0e5028219940a78a0a81932b8c019804b0df6134c1a78af7005e04cc28c83210e12032408d40eb86420d3c05089230066012c04086d30b6e05c401380e708aa164c06583fb15c600cc0258b6317e600bc4b5813301d5072e0648a7281d71bec2698a250f31039e07289230066012c04086d30b6e1464127802f162e2fcc5718171176602e415480c3018a13942938a0717ea090c06a80d90fee2ff42b4865f01ce2a441d48a9481cf039c20d831d0d0e18a45ab8d491405039e1b8808d010603ac2328c6109722a341e486990c4e28840a080e681d72bfc5588b2d01d5009e07280331246012c04086d30b6e0a1c132824300660d3c050804b0102020c36989230b6e0a1c5d981cb04b205c405c80e5019a1464046824f005e2c5c5f98ae306420004103802707f61bec269836f073215e453d40278a32093c74f8bf503ba009c1b7c14d0191009e0138973073a25fa013c14d06de28744d48a2d0426009c2fc436f873a31ec4da4259965227941b74207869e00cc02580810da600040e589230b6e2ecc0b8814d049e00bc5f983a903be2fa43718a3313162c0c4e041df874e0ea44de8987145a04741c98ba10dad072e491803300960a1c04086d3069e2c5c01780e5170e06362db8dbf0a5609940b88bf50b22090c688840d040e15a45fe40eb8af22872064c88b01cd00362bc89cd0af227ac4cb89d512ce279c08b800c817b0a241418bc081770ea41d38aac800303ac571832100662fcc58b8923009600bc127808d0266000406880bd0176052406486d712de189c320816b019a1c2c0e5841b054229e2066c5b7140e077a064ca09145e25d420d8cee81770c84075800100662b8c5f98b17005e034405e80bb0266012c04689230b6e093c5b18af702e203342c883f107ee14ac5f480c9141228bc51a8147110903260a086d70c4e19044b7870f031a05b205ec9d313d225a44ec813f017a0a844fa8b6313dd00065f9802f0266248c1278ae3032a00cc4d189ab00020464064899b04b226e2064c13f137e039405f841b01921c2c4e18d0f07ee1cb2075cae306420344075899b137e106c5f989231356093c5ab862d0d1621844e18be9138d096e0198892839727d420d8a9c81d703ac571803317e6248c02582470102096c3698171019615dc51c41c78f8a08c43ed40eb81d61a2401989230096020436981c71b7d03ae49180d1038e093c0ee8ae313fe31ec017898e81a3096412340a195c603ac05089fd15c6096454940bd822e02f4048802701a1028605081c78456))))) (q (q (q (ReplayFast.packedGroup 6 0x1fec42448c39b06360245cc5eb056e26541da84d490af12242ad85070d2519762c8858f0cb90d0605a8c6286770cbc55b4029920200a446f433986820cec1a3833912410cee493833b15150cd619a88568f1b1e3421a8782849b34d4028824c9163159462047af871e310239dc2710bd22cec2ba85cd15f222c42c785af0e7615b43d782471a6a1554285890b11070f6419b4857924e2a4c1978a8e8feb13ac27687b590a2091a3a2c1ef0bd6133c59d8271116217342d782470ada34d43a287af93e62af454847458e8a24a23d6c7f506be202a3a5c8ef171e134a3a2c33315211d0e1228247007a2bca05dc2fb0a9a1e944238ea70bb6090c05d47419522297428d8a988e7f2c3c7064341952624941a08a888e7709c42f485cd0b5e163c57c84891996160c2ee4729991e34e234ec47708e211fc3da451d89c6380420b851c8b4711cc23887ae817706bc05d44058d6e1a7427a858b0809044624087750942044426a8c13085514f63ba84a10a79120e2418aa48b4322e4441846f118510f63de8949003510e60eb83fd84fa2cf418a432d85522b7446c42a78356092a0f4c5650a6623b2093c22b0b461cec19681e90e92049c3828865050618aa093c741087e1cf421e85bd0e960ff4315846f08f61d1439f877509420f44153812709a50ff639d82810efe1ca20f4c5a3065a1d0439d822b07fa1c1414181e887fb168c19687410e7608ac2ce84e1126e16fc0f48ad505b20b8436d828103461cfc5aa85630e510cb62d1873b04561eb421c80fb0e7e0ff43828283065910e63d685a30e7608ac3a185a108721cf417d883f0e8a0ff4382828311e11eb62d1873b04561d241fe87050506167449b885705b211cc3d6495789122a922d1c5a304561c542df86d9158a38521fec5bd07f925560d982fb00a5254e2728ade92a301444a7cd35049525360d783e488ab081c22a8674929716f41f249498212057465e49479692088c13b404394d61cb402148e5806e1ea2194cb070652249a404c5671d6615fa3d6c83f0e891e463c887ac80a734ac02983188fa3159c40487d111c9148e04785228e6b16f439a46e389261b8a327c08f0c9d22fe04f88be846f025c11b48d98552297a079c0f311b101de2a880768553139c154485f83822a7a2b8c5b10ae1015624280548a4700ac42f40118022148a04ec09d1909001e0a28006917f0ea445f45638cea158c137432395162a3c1918a92916322c4123474f886e0a043a7843f0e99250e2c7870e876f0edc1ee482180a6208249dc5931766101c185493987d6343433380d90df9248e1f986fc9213068c1218e6109f523e65618cbc91e311cc42b48b9910622e2424c6cf0df221242be48e9845618aa43cc40b08260fbc428479786b230941a9452d8f2e0a143dd422b90f214b411548e391c61c6a29ecc67085508ae29e88f10a6e2424115872488230bd4208481d81be322447481b711f11d560868cbc845738bc11584d90ea914b647882fb0a5a06bc0db8abf0a6e0bec2078b2309ce21423d2c1b704311d1e0eb81a0887b1d1c21e87408f2311b43d7422b9c5e248c1158b8e85fb0bf401e8412853b09dc59e829c8eff09cc6ad453b8a761dfa3c7caa706b118de31b879105021e3a3d0c81d0f420a043d2481d85060a1440e493382222c62498c465048d21963a0847d0e091e5643287ef08f21e52497c245125e091a464c08503b62322497c23316d1197632e8ac091930a4c13b47eb8fd611f446449238b6a35623dbc7b716621fe23cdc79b08fe1fca48cc4a10bed23e60d78abe8ee3124406f8771191210341f88adc91d715a462048d9894e17da2c3c8d91ae624bc19c8938866b161c49283351519233e5e684d49127159459747d58faa13dc3e947b788fa11d43cc4637850a0a0c3db438b818231aa154c2f1148d072665f81c8840b0aa407141918aca233a000c8790a6e06440008489040a070c56b8aa305f6175c1ac8b9f09b60f5c5b8420590f2000474f83ef07e22b744494001840a000443c81910bae176c29b85b711d623e431b84d0800321e40c8838b000224221c5c8790a6e35c427286ff0a8e0e2a000c5b70a6e00046df8d59079e2f2a48bc2bf19a61352489cb550abd128e63284a306d1242638d84330e3923c62a387168fd71fac23f8796919311ec3ca4191832208121e9c56707a506fe29e81be8a5b14dc10ec5130496139c46442058a7a1c920e4c1c9043a08120e1c5471ae9064643c85370b6e1394484819105f6144c0e1887911e224240c8853705f60d5a0c8c87911e224240008190838700cc02580cd09b214b2000c4e50b6e14dc6ac81c30002348c31b8dfc80030004289490992121b02449c4e50b6e14dc75383071ce2224a484c87909ca16f469c882291d716dc475490389ca0c1c44948eb9b7e23ac6ac48f191e221e247cc3b71b7d23c62db85371b7e35641db88eb838a15ca472c851195903ce1f580f28ffb145c3fe803f195922ee45d847508ee1faa45dc8bb0ff1238e21e872091a32b7427386fe919f14dc28b82f114bd23262748850918f020c0438186918b0bac20048c18032004c0dc48bb88ea11ec3f748af87da164a449cabf19c100060008356911b0a6414d808a9077004c41d488b8e6609e2444c255175a03da443c59109d62144206488588721c72428c0e110a1) (q (ReplayFast.packedGroup 6 0xa41218271004203ac157ccab03cb0e7441140eb84e203ac16085eb022200a412181e481d702dc0888029048609c401082af056630545688767046603442458d0d09b613541c78395094e128408980ea856700a4088824304e20796010896d104504460148327036606bc0db80b703ca0084088817904e2034c42b890b0a1a0acc1d2cd831b0a230a193c029048600840f28d0d061202dc138843700420444135862718ce1cba05bc029055a06bc0db80b70041044601483a50366008413881b7035e034c2128857004207942f582c1074a00a40db81af0366034c2128271048609ac5658b1b1a1a04442b682b304fa044c5908d83064d10960108029074a06dc0d780b781a602da1d2c27103ca17ac16080d1050e0e92075cdc501d60cfc46941e584e207944114349835e034e27280d283cb0d2401482710a7a2c3c55c81e5084a06cc42b40718d7601c20f2c02900420fac12185b512a6079229ec0210052090c29e82c10bb2327a29ec029084a14f428682af11aa06ea29ec0290042090c6524425869200a41218271004210940018ca505b20f6465883430e6a226444a812310fd109601083eb0052090c2da81e481e70ab40db81af0a0203ca1a4c2710692208a1d2cac70e4d0d2601482ad0a0209c40108adf0ab10ab6138855a83cb103c2c9804111f903ce2ac80d38dbe0fd400d40b784e21562038c55707b210da014c071016e0e7412580b701e601c42f5827104d600840148c1b140e144c313882d031a24e424b83431b7a07943f44029804201c405b80f304d614f42f5827105822eac50383a50a26246c6a6882d1a420fac2fb893911de034c15680290e650ab613881c30f5a0d2440a402980520ccc555871906be1c7a0d2ca7514d2069452240f3849601c4010826b016e03cc38582710ab220b45c9853d0e8903ce01086930f8102de125807104e217ac05b8ad1182a09ac01080f30dfa0ab460d876907e6128421246fd891603442ad85eb0582135426d84a7094a0f541ca8cf500160c3a079cc15091617ac1358021123203cc3e08315071e1cbc26d443782921d9a05bc24b04e202dc21b462795da10aa21bc7670e4e10fc38d40b784e2156c06880710bd609ac010829f123234ac2fb84890cce1f043c3873b016e135c57680290ece0ccc445430f886e1ce2038c27100e20c3c0498822860b15940f482f1060a006c12580c1140e1b7c31345f58b2216342fa824a861f09c4114c79f0ecd087600b830e80e3092c1388823045201c45878ab904fe09c401083eb1a5603843ea8c8f07a6203c10e86fd0a0e215e1a182b2843b0084138821c901f102c2ed85148fab0384695802104e21e1c05b479f8e4e1104390422984e200842eb821d87b2208c1f58d2b01c21bf42ac80b7191e144205bc5590ff501c6138882304e200841f58d2b01c202dc03882e90dfa15643e887fa816f0384695802107d60b045d582710dfa15640698229140e087420482f307b2214405b81a104ea22940dd42b39b7a1cca114c3d90ff5034e11480d28043008415982710c3a091c06f81ee8567008444288570f3e203c0108243056605fc2f58cd70fa9215e0108c89099d1e7e407802110ae19be3d583090cde037c644879f0819221630e82b290af1dc426748258a26119612584e909ce1192407c0211d0e133a3d5c49109260c223b4c2c1051a09e23a2cb1911920c5239dc28d062a2b2c26d402180421c5a399c7dd0f721fa43c9847f050a18aa349c27110ad198e3ac83c50ec1008601082710671172e1f788510495093607086628043093401040ed8e6a209444c887f0f56165c07642618e660982197c3c707861da2010c02104890bbe197890c80431d1439d85cb00421d14177873b0082122435d82470372101c0cc8ae9162a1a4c1c787fb86861d9a39dc74505de17ac010824701b21cec66583ef15ba332c2c785eb0b9a12243498d93048e03846d687fb0ad60f541e686f48ff717ac068869302921cd43fd88908f1b15b40a48dbd15311cee32a8b6685df0bbc15945cb835e0dbe17987b48043008412242ef8e761d120ddc7210e3239dc38f40218e8a0bbc01081b30346155458a8003199a07fc0dd828706de0ce6442872685df00840d985550ba20ace3c6880e80430acc0d881ab03661d1419c82ef0bae15a40dd82c3150a2afc19e88f10b96063c2ad852f004208b45c6818c8b970acc19c82ef036615a40dd828703460f640c7855b01a20d0c1b742ef8e8a33340d581b30e8a063c2ad82ef031e0d0c40743398e8a0ce42ed81b10356198a19cc745199a0acc0d881ab0e8a172c0d9818f0ab603440d881ab03462afc2058c05050e0ce41b745cb8e8a0f642478662856706cc3a281ff126e33342e5824703fe07d420482b304ed0bbe1ec82ef0f69172e3a285cb12791e36360878c927b20fc06884ad07322a5a49bc1b30ab6063e2f4818e85af163c16b47678e6a1d9a488ca9315160de44c2417382e62442445ca3114262ea44c4432f94a60cbc52b46c78d8e222a49ac71d0e3624a62178720924b063c2aa4921807e0c3a485c4c917b124060fc827c83cf28fc4bd81e714951ab6356830e91e32e5c5a482bc91bf005c00980e29093092c58c803f0f51161e19683d886df1f841b787e4864f251449a8327127905262c381488ff722642b5839b0b4e) (ReplayFast.packedGroup 6 0x165410c81e9172a1fac36d874f0d65086604985bd0ab20044424409380b221cc0498219044216dc2728ea70a9a22bc28a85d70bb6254c06986c08443024c02c887304562e5436d86d916aa2b14110862b05b739d43d042219cea1e6a10cc059060e0bec1158d2b0e5216f4049832e8177156428940598b7a092c05d894b00421c2c0768b190f52086402c82db073a281c0d34059929602ec385822b172a1b6456286e10bf61b6c010824b16321ea410c82b101fe237c06787eb0c562d5431c852d08660d041f9830f00b2088473a87f2868339d4402430f8bd6128a05dc245049616f411583e51a5603840108c8f05f602ec28a85d70bb62a942dd88af049a0ff40ec8751061e09e219dc7a5040a092a197c3390e650ca63df84750f750c9e5cf835a85b7159416d851085730ae43934323878a1c6202cc7950f7e1e643f7828500b10c3e18a828d00fe3422182c2830eed0b7640a853f0fd10b6e6fc855885af2c640ed8ac2858709f459e8708858306ac0d8802e857f25542ac87d0857b153448e42518b22094428a42bb9592136a15cc65b0e410ade23385f285672a3c545832906450a5e2448297031905e60bc85e4856314a414942af865e198a069c0870df6034c0e742ad85e62142043c617010e1882155c03701c509861308278849b0364070801b1766093214bc6fb039d0a4e58c831503b702140ed8b3c84d7319c65e816104f106fe0df85be847b241c0958cbc845306042694215990e0a720f2c3331565073e433818109b507360e68a9b066624aa0e6c33f064a24b20e0ce27074106960448e20833f13ac16b852a832b2e3c1ab401380260064017836a82f305e445e82db05be22aa0bcc2dd05be22820a4c5e70b99044623c88a681db319c5ae827880e304b41d04029820e0a4c13c402192a20084014861d00e102de12281ab1261008603885eb0052008405b887301da16e456881b302222dfc3a18880822320843e040ed80e217ac01480ed057a008405b85b9042a21d4439811104ce06540a486f709ca2b7c1024149816e21cc01085b9005201c408888e104cd044601088730b7208543a183eb0f8234e45828505037103b601080b70b7221cc03885eb005203b415881790222073c3e08ad103662082076c0b700e217ac0148021057e0a5c07681118b72085443a8873040a1d0c1338ba709ca2bf449784a5046903b624487c101da20a42ee40b780e217ac01480211bb605240d28ad10366156c06881c105861d9c05b81111232067a0e0c02900e205240d281b103ea07fc666824701c6030c13e41a58052091c0148071038217ac16180b70292008401e81cd073a06bc1a481e5105a189c0d241e586de1f020e6cddb0ab624bc48c87790ff507060e08029048d07060a480710052008401e81c1043e0ac411e80b5039a24bc1ce8349105a06920e6c5eb0912245a0e0cbd500e217ac01482bf016205e445441a59bb615643c6419f8ef20d0a0a4c029048904de2ad80d102230c2426040ed891203b2038c029004203ac038882281e72acc19d894480e300a4123802900e203cc2ac80d9065a08a2079c0210fea2b7a038c029004201c4075c5e9183901c64118029048e00a41228071036608a2038c029048a036407080210f0e15641ec807115ba0bcc3c640b79836091a014c029004202dc07585eb15a203cc5ea85eb02fe124c26d84d5016a129c42f40f3816e00a407586330bd605fc24984db07aa0f340e040b7805202dc15b82b901d61234076c4db09aa02d4069c3b507b902de01480b701a603ac24685eb033e3594283850d0a06092c1358021121e3a8c3198cf3164217ac246817f04e2036c1e0872d18ca15b407980ed0bd6136c65c8b1904ea002a075c02904e203ac01040f3845620543d681cc81d72ccc41140d3816e00a407580f3091a17ac6b2824b01a61f8a079c029016e207407940eb805202dc40e827101aa036c1218c8f063214542ed88230fc600a4319817f01b609c4121829f197204dc13a80ea81db21c43e240eb8e2e0c3c46b833f0666069205bc0290cde02da069c24300721f4a05bc2710ab60e941388766805300a413880b701a603b408880eb164e0792075c029016e034c07680eb04e21fea088c387070903b61c7838c81a702dc075802905720084088832d05520e7444988ed148e0fdc32a858d140e21bc1cd893f1c2502de0758271004202dc15580ed036e06bc0d980d310ad03b615580ed016e03ac138826b004205242b3824b105a254c42b42ab81da02dc075802904d6008415685db029206cc1a041498bea1442076c0eb01da052438b40f384e2208a076c02104d603ac05b80ed03660d0401440ed8bea144a05bc029055602dc07686bb03ea09da076c029016e068c07582ab04e203cc0a4827703a207d407640b7849603ac01482ab057209c401081110612102405b85dd00060ab41a1827703ee1cca156c8b907b104460758271086e03ce01482ab04d6008413b82790436319c5fd842a81d709c401080f304960ab4138802101d61c2c18282ad004209c401482b901d620b415b85590a662e4c2ed834109b6208a075c9530ab102de69580e10f0d00a60888029048609c401082af04e203ac15d80b7022200a4121802112da1d9c1598c1515a20b040a480410d590b061c783a485671cfc1a140eb8222))) (q (ReplayFast.packedGroup 6 0xba029cd3504861554010827300de20fc029858f164a0e940c28659095a00be596802e80df34d42aa83a50c2a1b9c3c987df0f8e1f343f3847d0c35014e0108d35199620fc205848f02220f6419b86e7060500be5148a1911fe31cc51d40118022014c3b8802f004209cc125850d00dd03666a98e0c80df0be40f7401180a61dc4017802104e6090c01f806f039215fc2eb85db0022034e09a85f103b62c6409288cf128101be01f85c50b8e368462c405380a632b4029802f004209cc03780d3035e14340f785e7072a241459081db02262c62069c053049501be3a983011962092c285825b07b20d0c32c822080a700bc01082730486014c2b380d300de06dc65a406f807e01ba069c7d10812171c6b24053805e090c010827300a6034c2f385c70b0e03640f740d381a620b42b28d5c81a70efc010803f05b20c0406c840708120f6464785dd010e034c49d8583092e11a42cd80ff026618643924133819e1ee43c9837b0fb9014e0108243005e09cc02985d70bce171c2e18511176613a442881ee80a700fc121802104e6014c4168565196a01be2e284ff0409014e010823b0ea610242ee8583068615b40298185165a0d22029c64d039e125c040829d03a21f1c3f384e30b0900be017881d00a60084139813300de06dc65680211b420f6401c848d02761ac4044821480df008440e827300de06de2f381ee80df06dc65680211b4204d40378215091a136c2688089181100be09981b7035e014401082730e2e0cdc1d285c50b8e14042848593005e177447c807f096904ce1258053804209cc121813300a6037c6d080d5104a036c2328537063214542ed821b15961d5456583d9179a20ac26a421b9a6a0cdc1bf81ee80a7008413982430266086c02983d907c215942ee8485062a32f2099c5d70b8e145a029c21b048634d40108273066e04cc02981ee826704cc29b80210709086e121802104e6179c09985c5047a0e5415882e90ace0f4c104821b18a50ac62f3813300420e342f382b1072b159456742b195960ac42408905010e13f42c9845f19790e3624488b1107e034a11ec02104e6090c2f381331a6a0e3419b83950ace35945688905047a0ff426981d504fe13341e94395804209cc29b8021056212041bfc94102cf059c1bf438d907e0a5a1c2cb2d06fd0a8e38882a30e2908863b2875d0ebe08843ac437f8f9a187c3dc43038ec60c0c3b2433b8b1e0cea1b7c3bd0a690dae52983b114b10d5e0008ac68127091c01e81af01261bfa1a4c6e914790d0638882310e2905462d9824702a206bc12242d3997e1bdc13b40938b22139c2dc80930035039e07389fc84cb121434441498b660522131c53f1a3505be0b78553038e08ec0e242498fb60a0c3ce41c58ada2a0a0cfc59710a50216042824702a206ac1224195832a1fe42378806832b11b433b40738af601cc2ae40cd8b66227c1228247097e02dc2c986af05a60b3c0e280cd032a067a042c34104c609241198701168a1b4c132808501ed0d06122824701b603545fa870084c714a40a8c1510dee206c380415184ca098c0a88452838307041ec42e18e320b8438d426984d23374261433b8b221aba181c75d0ec208662cb821881bb0504200830301ba104a197cc27061a103a10cc5ab093a2f3a088c69d022106fe38184730e3d04460df821902210c3e4ce83f8860f07fc07642db8b6e2dfc3a180c51c82147c2c942678b7209140d5824711be1d0c0f88b4504cd0afe1168534857b231447942bb8926037c20842ad8456178214dc01707e909a6668875b0d6908861f48834837f1a743c8416182c206fa10cc46d0b4507260d9880880a706cc029414187de149203bc077028106fe44488ac833b13b4443418b8ee21dca0c0c3eb1ba103b611585e101d903c606a824a81db00a439140bb89b21c3a049c0f1033901661a584d0805316f4014805919122024232807b0126008443982bd195a0d2c2ce87e3037e1b6456281a71ada125c076842a812700a402c85bd024e3acc122846500f603bc4048c89012615342db833d18b217e433a409380f615640f487471a4501660148567045616f402c805300f6356c2c884dd0b1a092c049887301da2e5436c8ac5017606041ce81a70316109a0c0cb950db22b1407685bd0302069c24a842d0317125c6b64181972a1b6c5aa87f707fa07442af40bb98aa0dfc10588e504f1024e2de802900b201ec27480530efe159c27281c90a2e14cc6ad858d0b2208ac5ca86d9158a024c0d38d6d092e34b2049c093050e0a6414d85fd1592125c269818101560d52049c27904d21b1c4358e0e80b300a411580590042255417f8093049501662de80290456092c01f894b00b2024e3d4875104f1016615f82ad080e399a014c059045611940c5851300521534010809280530164232818b0a2a176c2eb81350b7a02ec0ec802902fe1f8c15d83d7079e0a4442f863283b308ac049418b8456062c02c824b01aa252c01080291a4604d424685eb02fe1f8c15d83d7079e076437a418b90e6024e3888ea90e2901660c584e500b216dc049833b00b2062c2de84e501263a7c38582d70eae133a0f4ccbf1061062e049805910e608ac2ca81e9049614a44248b190f5200dc5ca86db0db22d54562818b05b61aca0c5c7eb0f6e15940c541e980b221cc2de80930456) (q (ReplayFast.packedGroup 6 0x5d20cdc115023228340618da2832b378c506418f933e017c0ee81e302eb28fc1138a4a813b295452985ff0d0229740598a1b016a29341d6886115a6027420b8519149e30bc52c410788a62782039cb4919c62d12034c4e100d2289c1df807281df05946bb8577050e125c08340498f6e01240ee813480c70cf4277404980c603bc3db88bb0652066c0858049055a1682031c46b0652042c45d87b701de04343e7806302ea069c63782351c9e022a0bbc56d1531042e0858328821f09c40c7410b917603bc132819481df1edc077810b021e05dc3b788b31aee0a1c2fe84970aed05de077810b0ad21e9c3db410f8f6e08ac3b785690f4d042e09a87b6820f00042fe40ef865206543db88bb02ca01a408585b3116a09b40d58c7f016e0d94137408582c61daa03dc5b304da3074042406791b6019c0d9867480cf03bc0e68cd70f9e030c033810f05e235141374067839a335c3e780c3020e019c647807b05e2075c00d4107839a04343e740ef839a335c3e780c3020e23642e080ee820f073466b87cf0186043c15485c100d2121c0d6819b020e05dc2f641ad8b1a21040e68cd70f9e030c0cd86751a4a06b4021821718a507360cd81b308a9066e0e480ef0aa20082077c0690ace06cc65680ef03920f4c33a84650a2a036c17b82f10042156400d8089129a066c5df894319c1042646e8cdd03d903c6084876d120203c20dbc1b30ff906d6230889c834b323c52341a1823226120cec22b158d06662d7886c82fb15946478bb50f7905de0ea81d700ce09040214171966607cc00685888143123463284a1014213420b4c1b30051000e3f480030fc2169c2df83570db61b8436c8b550d7e2b140b4851d0fc105a61438363112d0576136800c827716dc4818c58827308ac307410f836a06b400d40f781ee1d5c07a4103804209ca070c2111b1503765d9865281a710a421583f31621021e21d871a80df165c3f888010dda0b640d186c30ac5019620f8421160900e601c8201098d014e1d383730dc901063118681083a0ec459f8d9c802310bc38e400d804209cc0088087001a13942a5805304950036043802104e6003400880651912034c2d7806f008203740dc8bf5033214c2069c4910b5e171c2ee8c89044a067474383ef07e2010406e830d02e236b41c78397027604e431d82770c9a05f415f836f1be10196043802104e6003400885af01a623dc03285c90bb2251c29884ed09d61644010843d0406076c2f18b2b0a5d019601082730b8e14dc0698087001a07bc028802105f2038419b83bf00ca0a1c0d2882707ba1b8c40185a704f50196010805104ee07340fd856b00ca1f2c14487d681c30be4246802101c20a1c0d2882702ba1d5425b84d10c2e0efc0818065108a223c2d6827a81c3068c13b81d10341032e0ff823a80a716bc32e8592801b021c0108273002216bc069800d0b921764029865d0819014e0108273002216bc029800d81a600841398011010e171c00680cb196205a4658854b00a216bc070804117660c344758dad0585038631f8882819707bc006c02104e6171c008854b01a6021c0068cb11b86032c1f7848900821774186838f052d003601082730b8e00442a5853701a6014404386c7001a2304724810f050e069441380e10916073c1df82a2821f230472480210a6e01440d1827703a218dc0d081cd02ee06dc1448864801b251c2a585af004206c410a821b034a209c5c483dd0a6a073c366800d0902043c25b8228843700840d88c310a6e01440d1827703a207ec2ee846b04360686261876281c31c5c1ee833681a7092c043c08701be008413980110b5e014c01082730022021c12185c701a600842f740d38e2e037c2a581ef01be16bc22e8d35091a0cdc07083cd11b6068406940e18b5e34d406f845d01c20cda0d0c4ed03422efc71240e18b5e12fc2c9853501760eda043c02104e600442d780870b921764070819d115e14c411183fc81c3004401082730b5e014a043c02104e6004412180870b5e34ac07086cd0b2622bc01083fd11f2088c5d88942810f07bc01082730022171c38b854b0b5e117429b8d350042021c10a8337077e05dc15182890e25021e22e85371a6a008410e83bf159632f406188f5010e0ed41ee8827039a05dc144874908b615ea10ecd35066d02260448bc682d3008432c87610e0e1cf40b4874c843707340bb81b705120a0c38241b782ee0a244008748805f06fc2b04011802200841398555005e06dc3a9821d0082090c06e88c10d5a086c3d5821f0b1e0cba06ec04103561eac33780dd11b6170c618421d805e00440db87530aaa00841398717043a092a10fc3430b9213dc2f380d9027508763d580df08ba0c242e185dd071e0d0a0dbc0110aaa06dc02883a5002206dc10dc02103461f943e387cd0fce0a2443b41b78e2e253c2aa83a4805f004438b81b7005d08562f38ad083cb003c10e41b78aaa1d4c11f856d03ca2512099c277043e0a72088c70308fa1c6a017c011005e092c028855501ff0e9438b406f881e104c2c785d90b91014e0db85c8805f0044010827300a600bc0db8d350aaa0e940f7861500422b4436b87930f8e1f343f382830c3500be0088053004209cc41f802f0bb2170c21c824c805f20fc0298d350486155401082730b9223ac2c78ccb030a12b41ec83370cb2) (ReplayFast.packedGroup 6 0xa9457082eb121a210c31486a50886131425d8a1b14b209fc0ac812512f628340b5864714aa27841b682d501ed05d603880ab14a630ec20a832114ae0ffc003806d12f6057c528834f121a210c3528443098a12ec50d8a5902b2060a0afc6a900560de41874131882e106c52c838b13c102ae038835b00e202ac1a940d996e22432042c00716e101c60038071010a29440af8a55059203641ed8a5914a60ffc192841708b21f840c08a1a81b302140af8a55026220fc06c41318642294416483ff082a315c098897b00560ddc172867b0d022184529415f80e204f600380ea81b312b406c412198d62962042c071000e0214075c3b307bd0216042834d121a0c84038800714a60ffc52a80eb14b20ed41ef40eb8596105c22c816b143602fe13f897a810b0f64038ca5306e20ffc0388a1b010a29445a0883f064a0b1c1f5845901d629641e584af027a057c0b18a0d13c202fc20d80e90c4a18b433e86a705c60ab4223408580e2286c1ff839106fa25ec52a82cb02422b8c486833302d6116420a808514b105ae199810682430df452a807114360dc41ff800713c204841988a5b06662b84486412188360b2c22c8861101a2964343844d076a12cc314815f01f3191c506407180e21ebc07c4107934a19ca07cca51168220fc1f58afb051a20f452c8a0d13c21064419866a81d7294c19287e10836105c4f08a5902c60c4a038c3ff00e2286c0758ae305ea0df44868a5514a6001c19982cb08b22bac52c40eb94a22d0441f858f0b220fac062833b01f227840758107121a00c41a881a514b6173c529853108361e0408ec53b0f05041e190837107fe009465085ff0c02188c33e82e500121b5420c84ad14b103ae5838a53150e2af2038c0711876330457d80d987322962038c48f00e20df452a8aed080e118c52c828d141a11443c2875f088210d43c4877b01d60362038c5d71c1a0ecc0388b0e81672e7c50d40af80422dda055c007006902a616782d11a6d02965ce86f0813b10546a38a551072294a041ca530846194c0908371116d01f61d58a5d102e296201dc11d0075018620d823680a724343c585ff0d021aa4529402d8752294a003ca5d00a625ec016890d014a286c0598b73013a295c029897b014a286c26280a7149a001c04686050c8623bc03e8a4e80a7018404180070102014c50d8977149a00b448680b302d6267a051c3a714a90186003809d14ae0dc41ba837914aa22dc5284053805a243400f80070166027452b84c51942180430286090c1a190c34d8651141a014c52880a306e20dd403040a38166027452b808d00fe365c02e83c9135e0e9c0544053805a243400f80b31942182434d86010c1a027452b84c5000e01fc1bc873100a6365c057403b833626ba016ca53014625ec003809d14ae00b4528803b06e20dd445b8a548077027452b83a90156286c051897b000e02cc03f88bf0d321a5c5bd868f0c1a365c4d7803b000a0c5c20a841b020d00ee051897b0156286c6cb89af011a01fc02e803b022a046608c844d062a2832016c0ab1436028c4bd80b3013a295c0468379005622fc34c869716f619fc306886307f200b402e89e107fe26bc08a8dae8243293451f81db174a017a056ca0d00c3048452a403b811a01fc6cb805d0d9202ba009c41510c1001e04e8a5714b212ec52c8a53007625ec0038a1b0156004c0ba8a54802702ac486801f013a295c1d580b3177a027452b808306e20de40304007813a295c1d580b3011a020c00980070d2a0f241b8837506f22954030ce7b14a1004e52e809d14ae0eac0d3890d015a2934109820f149e292c00986970d1e18340308a5505960dd41d781ce80c3027452b808d0102073402f8a3f190e077413a81ad00c107361b883790399004e059809d14ae023404183c90af20dc41ba8a5b002629520d3ca5d013a295c1d580b3011a069c34c83c906e20dd41bc8a55039b294416683ba834f007c0598603194100ee5298a59034e297452a80a3121a027452b8a590166073401d8a50839f09d450641cd875600941b98bbc807729540528a1b028a029c52680a3121a027452b803b1496083c0e686ea807700ec52a80a7149a028c486809d14ae073c0ed81f91b5a142c2bc8a5a83b724346108a3e839f027452b85ff0d0207345e141a7813a295c1d580b3011a069c2ff86090d021a6c0e783c9058a0dc41dd8a5c834f029450d8145014e293404e8a57075602cc0468083034e0f242bc837114b629740098a4b1032076c5bd81ce802735041dd8c750a42004a0edc0a51436028c48680b303ab001465041cf813a295c52e80a3121a1b2c0e6c5191aa1069e34c8b7b0146243404e8a57010629740d38369058a1b2c28c835c834f028c486809d14ae0e240d341ad823228320d3c78b14a105d6486801f013a295c1d580b306ea2ef20b5c1dd03d6078c51f8c87149502ce04e8a570656294a057c9af0153066c52a409d815202bc4bd890d0f9202bc486809d0666294a04eca5d0166286c04e8145028629644778a4e813b181432186010c1a17fc31780af121a02cc50d80a912f602d4526808d013a26bc08e816b0c9e0a845258a4f04ea3064506409d8c0218342ff868114ba02bc48680a912f6007c0598a1b016a2934046807f013a294c38b878f069629443358a590336016c600864f03ba)))) (q (q (ReplayFast.packedGroup 6 0xdc44cf8d6703ba13c411981b91bc62c7a026ca3f07be0dc44cf805f03ba079c5268bb90d0900c6003803116e224340168a5114aa0b2400480050642294c1d6804d12f619cc1bb81070bfe105420b867914b20d841da81631b49013652a80050012294c1d6802d14a2001c0188b71121a0094190804d022a04b40948a1b141a025c6508403027e17fc52c868d076a058c106808a809b00dc0268af3006329540168a5100120014190800713c200c41a88a53121a106c0128053020e21844bd86870d1601b4314860906e2191c650880d141a286c2268153003900c652a802d14a200141908a5b00c200dc018803d12f6243451f84f305cd01864f080e913c229540168a51000a0c8452988610d061a1c30686290c8e28340308115024a04a450d897b005602446ca4061800a0c8452988610d0e18a43238a0d009a1ea2029c02d14a200940028321022a148c4bd812d0252286c50681df194100b6004800506420d344868a53005a278420d805314aa041c430897b0d0e135c314812901f1014e4868a5313c2106c06b813c805b0024003802d06fa03aa016c007009a0014004802d1436294c1a6890d06422954030815b00ca0454094805312f6296408383b51ad501960ad84d712f6041c20a84170ed62962030c04d018200fc0718007009a0014004802d1436283409f8a5314aa0eb41a6890d012e0c8408a805314b20ed40b1808b041a35ac3094053882e02ac42e402d807e05545798c1b024a197c0c4400994ae014c528803f025e296400484c5143600b40608c1b107a16e412280651766006a016c9e114ae00242628a1b025e29640298a51000a0c84529841b005a0d3c4868061108611343148647141a118452a880d020e0dc405f402d800a295c00484c5064e286a004c12f14b2014c5288a5700e203744f0802d001103760608c1b107a16e4122841f01b9002600480e98836294a004c071025e29640298a5114ae0014190800714a600240a68147149e28340618125051a379c0958de3089a091415a8a5516ea2034056c37512f5002652b800506422c3400485ff015a2f9c48640ad973e01c60038b7100e100263408623062e0024074407194ae286c0298a51007e0014190890d015a01c40a5897a80e3027c003806d06e20e2452a83a700e20f22056c90d14ae286c0978a5900a629440028321022a01740ac897a80bb027c00f86730c021814306864300ba33ec32883710159056608a890d14ae04a4506813f0726190c5298843028b1054098412f94ae001c0af811516e224340978a1b028a30b2097c007009a05644f080c102be295c25d849700a6294401f8125025e306c0aa883d141a332412280a911a21b140c4878506220ad4228838714a9056620c80e514ae12ec24b815882bf295c25d849700a6294401f804d15e6278420c815988561df20a5c04d0f5206b4386407197fe1a62029ca57000e052c52c84bb0756014c50d8b71121a1e2c2018609022a1a6c04186e480a7001c038814b14b2295c02989e1083202945294053800e05545b880528297052c50d8b9f000e052c50d815914ae014e48680530305052e52b84c50e4102be5ff890c814b20cc3544083800e0dc41bc806d12f5014e08a812d00a501c650681250295014e625897a809f156c0688a5a800b0134411804d03de013c0028a51000e10545758a5700e2014a027c5bd000e013c60e85d70bb217a40cd841514b200145288007004a0cfc0418a1b014a12ec52b81c107c200dc096866c814b0014528833f0ec1020e25e8d031941013e02681ee800b01340f7841514a6001c027890d066602bc1b880a50c52035c52b83a902be026c50d800516f61a2c34c8609079219cc25d897b14b204b40ac8021030d00161b88a53007e01340038861062e29540028cb7008a25ec30080830c1a283402e8647022a05d657989e082bf0ea419988bf0d322dec30181d5062d035e1c8837d12f605ac52a40af94a60ccc026800706160b3452a816b10c225ec343827f190604a43218a1b022a283442e813f14b20e4c1ed8a56809f00fc003804e815718f443040a58c0a0ccc421867314ae0e444bd409d8ada2972041c1250042379a026c04d14a501c6003881e809b02ac0388a5707fe001c19580d7082a0fac0c080c102ea131425d8a1b14b201340ac80af18361084486897b0306057c00f816b022a294404e8a55014a020a0c0c18101ae10540388a570156001c4f080610337207c4864061908601843148a1b0c8e0a34506418181ae10540388a5706560ea405580070302278421584ab0952022c106831f14360134486809b0c26239c0a68a0d149e04941488de68303035c0388a57000e05d426284bb143629640ac8c1b0952062404582950de105d60388a57065602ac3b040d780e2295c19580ab02621f82055c07114ae0ffc19080d701562944529813102be25ec52980ab14a20c840388a5707fe1aa41aa86870d4a110c26284bb143629640ac812d122902ae06b80ab064201c452b83ff05ea0bac1a7890d14a603dc4bd827f14361314098877c81ef19cc30286090c861a6c07b8417083629644f0883d1436131432888bf141a0dd40da8a5481ef19cc30286a50bfe188c0b5844314aa131425d8a1b14b220f40da80f913c1035e055832100e2295c1ff8007082a30ec529817501ae) (q (ReplayFast.packedGroup 6 0x20411d857303ea07dc046804d049e2b9412b825304aa09d402b802301a200046b888151b7a05cc1a3802a80472b9450b8a49128a28040118b6480bb03cc3f440578ab614cc27f85590176164a029c88d153d01360448baf016a314c3428e568097008426485ed1c1a0f6456d88c6806b00cc13680350a96024c122404582f61adc36786b5158a26c407e8e011b120a2c2be40418df21b42004c551001100ee50781a11445005600a89328073124c2b48068806b09b40cc8150806716cc43d403184620a0414f81dd048a08ec0d188cd021100b601487268057298428d8ab0804b2aa44c883771569004e09381c714e100262d88009001e0fdc44080c10b26092c28287968013228c2d88c110bae00240098a0701a600d42874013913e30442eb8009002600cc025807f04da03d2009c5170a220bfc6474009914616c460885d700120d6417f82f706b60ed41ef80d31a46323c20f8b050a2100261ac82ed1822175c7098add0a210016123800514a5001e071803d048900160098a510012001425c8325000e0ffc244840b018a00944f0841b15b21a843408623008221843238a59032a2952012c005000e1224009840b018a1f041ff8a51058e0c9441e8a1b08b20482003c009004a25ec01b8175005a001c002801314a20c9420d802b0fc20f445b883548057106c072802d000e0024012897b169615a40098a51000a10ac25084a7003a131c50680a514ad0096016801314a20c9400480050972009452b83d10056278420d87e10856128425384cb062a286c0188a0c8057004c52880091b5e00ac4868a55011e0eb463b8519013900b60098a51064a0024003806d12f600b452a8377007227846d7890d0a4619cc0b585ff082a105c33c883d14b21b2450d8163023100e60168a55000e0024036897b00262944192841b020e0362016c007001201b44bd802514ae001425c802b13c2106c016836b0996286c018891f141900c63f686508057009452b801314a20c9400480051b5e243433985ff0d0219ac52c84cb02c6216450d803b005500b6003800900da25ec0128a570026294419280050972106c61b86870d161a9430484490ce603b44868af10456296a012c01314a2001c1d4802501b1004e0048a530026295c26b897b00622954016890d028a05aa016c013005900c60098aa714ad004e5298009000e0cac00986990c0600e452a803112f619cc06c4031871201b2009ca530026013419583a9077e00fc00284b9010a243404d8031008a0f244bd8a5506e219cc18583110c0a0d6c32186a50a1603b42248415082e106c52c89e1036a20f450686511435013600488de808b001425c809b006202b41e4403986562dec0a288608027294c19583a90012001425c80070072005c166814114aa320c4bd809506ea01141e4890d0d32014c5bd801280730ffc529832b009a014c486809b0072026c19583a9000a12e401883c912f60dc407b405387fe294c19583a9000a12e409887e108860d3c58a82fb0d42296c340811d0639013620383ff14a60cac1d483bf000a12e420a84430d421a8c340869910c2295430384a1077222746a7837112f602541e44045868a19cc304869b0c0a190c300860d011e002400284b907920eac1d38a5914ba29546f1818f141a2934328807d143500c600484d714ae001c03680050972026c1a28030807302bc34c40258012001425c80830f162edc372400980722944004897b025a286c0948a0d027e001408a84b9010a2434012809702da1904301833f008900e6004897b025a286c0948a0d027e0454002804d00722b8c486403994a612e404b816d0c82190c3018039147e0ccc08f403989ee0e445cc81f900722934525836b11f50136004897b025a286c0948a0d027e045400284b914ae027c0b686410c06021448682ef16e500c61b8838901460f22004c005022a12e40048a51010a24340188a1b009a295c1a2808f0ce601743028a590c86072a026c04d141a00c450d8085121a001404781150972001c52983330ce61804302860d0c8605b442e814314b2293c1da81e1187a292c3278a4c809b00c402b8005091a3872018c085121a007c0048a51022a00140928a0d0062278460d883d082a1dd40268a5701520bbc02f837106ea0db452a404d896229540b58a528063051c01884cb14b21ecc3128631088a113422884b114a900c60188a57121a17fc1a28672806318bc080402d95c6295a004c009011e0244059890c80130454003800913c200b406c802b941a00ac00284b9067e017c62585230ce60dc452b8a550c0a0ecc32186511436132c60d883d0b721cac211402d822a001c0928a1b14a60c94030837106f20ddc52b8a5516e224342018a5908c2216a004c0e9000a187408a802d0d0e0024529402d822a001425c86290c86191c2a48a0d024a286a004c2c7064a00ac25c88630cd60c6c18b886114ae296428c807914aa132c52e8a1b1866077411c8a4d03c631d45254005800a0024190804d022a014c1b88031070625ec0168a5100c300ac02f80851219017e339808f188d014e004813d006101360188009000e01341c1806c809b001c06c800500120c844bd86730c02183401883b3000e01340168a51000a002452982c7064219cc2ff86810cd600c41d9800707be00f452c80050642023c0168a510062) (ReplayFast.packedGroup 6 0x186439285af0a962c92007c0030912125c24f818d0c2e1c7c1d986688013000c00483eb0f82199c179800f0e4e16c445184ff0235003e00187c105e603ec38c89570e2e343401485470a0a2e5437081170bf616d413187248013002438d800f0e3211ec4748726801f0024393822b000618ac09c819d022208bc14380670c660d02004c71b0b32002400185e70e3611ec088846f0e32028438f40098006228c2a5872500121c5c00783bf07861c642458645092e16945e7400f8006228c29b8d06801b0a0c00740038e42000c38d80110e42003400487170006021a007c4570e29000e00680770e2e1c8421a871d01f61c6423b82af07b200d400184570e261c0c38a8b2d030a0a0c14488cb17810036390800d05721e7c38b8aa50906176c38f88470e4a126c00786f91c01003e00687210e4e16540b487710e06277c388400d91c61c9a003c00b0e3a14e41b884df001a1c8419180fd0aba0b641af8006801b0dc427885e70912228c3e0857100b20b6425081230e3d002e29c84df0016179c006871f107e0b6427a80fd0d6a0efc562856f0319003623883e9093e0f8c70086f90d6e1aac1c0817a80170dc4390832300161c7c24c83e2801720fc16c80fc800f20fc38f400584e21c52001c81d19121624285826d0486003464f85d91821000600082470206092c2ad85590a1614240d981af1d3e094416b80010496156c0d78e99048e040c2ac85010a1606cc29b8247019216dc125805100423a4c58e8135109a0a6429a8b8f0e960cdc0b340018026000406f80d501b6000c00b8923099d000e0098001021a35dc65780db01aa037c0108243163a06ac0b280b7004e013403980228003004c00080210006003c035803d006e001402a83d301da1ec40bc80d104921fc440940058006004c035800507e6133a002c003001e004c0358007020600f400b85b7006e00fc00080211d3e164c2ad80d109ba00140e8800b01a2156c0e387ff10261fa416f8a7680172e5448986da800b09dc0058287033a1f12001c021003a004c4278005002a006c1218021067a15642b680030032230416982a90e821e6c3e180310fb1000e0098005002a038c427833d0ab2093c00d82431a6a0004428865315ba065c2dc802b0006011c19a401b8042005c19e83e4802f0914081824f009d001600280ed0e4d00160ee8013109e113469a8001048606cc0d5855b01a2249c5378099000a1a440fd8985003e005c428801b12421ea43a180b9141e27c40a381050c6a18445e2805b1222012c01d401781a2156c0098017004a010a002c24314de09dc13e8a670186083c00d8073000a064c0e986570c9606f428c81768027004c1218053005a156a029c0130206014c69a805719c6399c74f8851124203fa02bc0130206014c2db82430b22017402b8e710b95017606285911d4e0cb449d40578e2e004c08180530b6e34d422e83a480ab15a410382ab0415014e0098103049e090c027cd3503d2000402780d10ab2008402980550bc2204202ac0210002156402780d100a6167c2df86db0b021b62029c56d02de07140ee8a49128a298c07086491365013e2ac84f1005220543f4856d0a7e2a0c524894514c608440d440438042007609387268027091400981970042010c00e81d10526049c0d9880b0f3a204c12484730cc1010e00e82450026065c0218743018201343da4043848a004c0cb803d0086212c720802301921ed402782f30672000a027c0431c821564122803d0026065c42580c9003a0a4c0d980d10566000a021c01d048a004c0cb803d05a616dc41d885105b60814272852701a22a6200ec2450026065c06f80d512620074021804d848a065c026804f051e23442dc855901a231fc159856d0e821f9a027c16104c10136169825d04be0a3c3794043848a065c01e802305a60a3c267402390960324267401d848a004c0cb803d1262037c08a8d350042055c00e855b01a206e43488927130a077467b401d804217bc135801d048a06cc58d401d8002007414d84ce803b156422781c305b9004e122803d0002008413b8b3d04fa0ff400e80c301be008c2678043053a08b40094043848a000412788d10057156c0688bf514ce29bc4c284f9009d008e12280010366349409b400180422b9411d8baf0002091c12281fd03ea06cc13e81330ab603440268927130a2a4c011802b062a04542c4830918962a2a015c245048e00f40d580c3004b20dc0bb4023848e09f40618245035600f4021800700aa0ff2000c021047602245d78103009a014c05880a7000209dc13e825704aa269c0118243019600946d3802b1c56005c70f83a3073e123c0f2402b836206ac12180271b320b0442a8062804b008411d81dd175e02240818053014e00044d3855b01a202c413b8255049e0134011824301ce2b940d881ab04ae09f404082af18f200ac0128113068620dc12c8002804b005c42a83670ae627244c88a3d14020094305402b950a31fa011c02104762ebc044810300a6029c00089a701a2156c040804d15ca08242b9830700b900060818021047607dc0fa81d70496000413c80c30046156c2998559120600fc09d817d01c5008e00082790206008411d8089009a2ebc02981f703ea092c0618023010215cc57280ed00b9008e29b80d103221f440db4001804202245d7810300a6))) (q (ReplayFast.packedGroup 5 0x1e8c0d1858b1a2a092a007c0050222002c39380010e46000c2cb872500f6186c389400d8a6e2c92005c0010e46000c004c5410c5500160008723055a001438187270012002c0a4872108f21c5c00180010e46165c2a183c71a0d002e3938009000a008438a87130e2e00043918543051216a400585e70e420f1c13d400b80021c5c60e871d086a1c844928b14801309b4389800502ba008438a8703000600043918597051216a418287210912179c48c802e800b0024002800f0e4e09c4136871300021c8c38a87030006165c30d80bd0e4a1cdc5964005801200043918005001a1754005400d80060004391889f162a2bdc38e872104321c92005c00300021c8c2cb854f056e1c92004c70308fe06fc6608718800700043918003000b0ab439340038006001438d80090e061244644858901be0bf413882bd0e2a0a9c14087108013002438c80050e360004391800d05061c7438a810f00161c92004c003000a1c6c24782f51982031c74388790e060a1421c8710800b0004391800504561c9c0048715021e0062004c017000a08ac393853700021c8c14f82830502002438187110e3a124c10180f1006614e42f787250d9a364200bc00500021c8c00b80198a721c9200bc00504561c9c29b8003021e1c5414182810e061c4400b826d0199005e002822b0e4e043c38a82810e220a0c38180030e6e05940dd4005800a0056393800f80020ab4391400580021c8c002871505060a04381871100720ffc00287150502003c39080010e460b84191857a801f1c4400180010e46179c39b821516761c9417080450e2500261408711042a24a2002c10f04e21c940008723048a068c134400380061c5c00085430e45000e00087230e2e008438a82830e06000c0b8871b05be174c00286f9001210c438e800f10d2004e70b8712801f090c6ed843b0e41002600087230e2e008438a82830e06000c0b8871b05be0a0438885d3049622d406781650d7a0f9c38f40058d6e101433284fa8007008438a82810e220a0c38187170ba6000439187270a8a03bc5ca871f0db601d435b871d087e1c6c2488c890b120fac48440018012001400180210e2a0a0c14087030e2212342b381c919660002004c0050006002439381690e220a1414087030e2a05fc2f5822b10e100262a880050ba21c5414182810e0607243884005801e002438e80050e4e000c219871b15460bec66580c507de2b74014400f800a1c9c0b4802103b1001600287190006179c1ca8002800b000c2f380090e3a003c38d8599086211ec38b86b30aa21be458a85c90b661c4c70b8004801f000c1b885a70bce01dc38b83c3001e) (q (ReplayFast.packedGroup 4 0x4391800309c201bc09a400980161c84002804908da0022006c0010e46150439385390e4a043c38a85430e2e14dc0058721000e00140018597001a077415d810b0d661be43688e170e3a21f4389400d801604d4002400b802a001c0008723000a179c3714007800a00043918719001e0034390800b0022037c003825b0316153c39240118006000439185970be61ae438d82e11a62053c38b87370e49003638c800d0e2a003c00180010e46067c37c801104da004a008c00300021c8c2cb871908ee17cc35c800f000a004438e8b330e36276c29b889e8023000c00087230e32067c020400d801e0014006827108ae162449a400b80160012007c0010e46001400185970e4e15045ca86db0dba1adc359882f08d611ec38f871b01be0fb42c489090495002e23d84710e36002644d871e800b001438d800900161c8400784570021003e0058b2d0e2a0004391800502221c0c2cb800f017a1c4a007c00b0e42000439187030006001438d844b0ce22cb438a80090222165c136842f1782366c38e82870e22099c2ef8245035607c2005c0090016003438a400980021c8c002811100060024393400d8bd600043918271021e1c942ba81a307f5002e0008723000a044438d800300161c9c2f3800f0b5e1cdc38b82df001a165c377869f1612) (ReplayFast.packedGroup 0 0xa0024006800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23293 : (runProg 6 (evenMask 217) (s23293,get4 s23293 0) p23293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h28 h44 h63 h64 h76 h84 h90 h93 h94 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u29 := (R u93 Z1447 93)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z3977 u12 12) u20 20) u76 76) u84 84)
  have u67 := (R (R (R (R Z3978 u12 12) u20 20) u76 76) u84 84)
  have u5 := (R (R (R (R Z3979 u12 12) u20 20) u76 76) u84 84)
  have u69 := (R (R (R (R Z3980 u12 12) u20 20) u76 76) u84 84)
  have u53 := (R (R (R (R (R Z4764 u12 12) u20 20) u76 76) u84 84) u117 117)
  have u56 := (R (R (R (R (R Z4765 u12 12) u20 20) u76 76) u84 84) u120 120)
  have u89 := (R u121 (R u93 (R u90 Z1268 90) 93) 121)
  have u54 := (R u62 (R u56 (R u53 Z2774 53) 56) 62)
  have u55 := (R u63 (R u56 (R u53 Z2827 53) 56) 63)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23293 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5157 u20 20) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1121,(R Z7292 u55 55),Z1121,Z1121⟩,(R u44 Z2147 44),Z3352⟩,⟨⟨(R u71 Z321 71),Z5664,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u62 Z1515 62),(R Z7731 u55 55),(R u62 Z1515 62),(R u62 Z1515 62)⟩,(R u126 Z2377 126),Z3642⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z6791,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,Z1755,Z2590,Z3886⟩,⟨⟨(R Z805 u76 76),Z6987,(R Z805 u76 76),(R Z805 u76 76)⟩,Z1953,(R (R u56 (R Z2904 u54 54) 56) u64 64),(R (R Z4871 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5250,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1165 71),(R (R Z7446 u28 28) u99 99),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2234,Z3415⟩,⟨⟨(R u7 Z344 7),Z5715,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1614,(R Z7798 u99 99),Z1614,Z1614⟩,Z2428,Z3725⟩,⟨⟨Z667,(R Z6840 u28 28),Z667,Z667⟩,Z1818,Z2644,(R (R (R (R Z4761 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z859 u89 89),(R Z7061 u99 99),(R Z859 u89 89),(R Z859 u89 89)⟩,Z1975,(R u57 Z3021 57),Z4932⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5441,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7510,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,(R u44 Z2259 44),Z3471⟩,⟨⟨(R u65 Z415 65),Z5790,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1656 u94 94),(R u44 Z2467 44),Z3800⟩,⟨⟨(R u7 Z710 7),(R Z6873 u55 55),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1834,(R u56 Z2677 56),(R (R Z4803 u12 12) u76 76)⟩,⟨⟨Z956,(R (R Z7157 u55 55) u99 99),Z956,Z956⟩,Z2041,Z3102,(R (R Z5067 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z5602,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨(R Z1388 u89 89),(R Z7626 u55 55),(R Z1388 u89 89),(R Z1388 u89 89)⟩,Z2336,Z3534⟩,⟨⟨(R u90 Z486 90),(R Z6730 u55 55),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1729,(R u57 (R u53 Z2512 53) 57),Z3862⟩,⟨⟨(R u71 Z748 71),Z6898,(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1893 u5 5),(R (R (R (R u53 Z2743 53) u54 54) u55 55) u61 61),(R (R Z4842 u12 12) u76 76)⟩,⟨⟨Z1078,(R Z7217 u28 28),Z1078,Z1078⟩,(R Z2081 u120 120),(R (R u63 (R (R Z3233 u55 55) u61 61) 63) u64 64),(R (R Z5129 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5167 u20 20) u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1127 u94 94),Z7302,(R Z1127 u94 94),(R Z1127 u94 94)⟩,Z2180,Z3359⟩,⟨⟨(R u71 Z332 71),Z5670,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u63 Z1560 63),(R Z7743 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u126 Z2386 126),Z3649⟩,⟨⟨(R u93 Z631 93),Z6804,(R u93 Z631 93),(R u93 Z631 93)⟩,Z1759,Z2599,(R (R Z4741 u12 12) u76 76)⟩,⟨⟨(R Z809 u76 76),(R Z7020 u99 99),(R Z809 u76 76),(R Z809 u76 76)⟩,Z1957,(R u57 Z2940 57),(R (R Z4881 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5261,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1172 71),Z7465,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2239 u99 99) u108 108),Z3427⟩,⟨⟨(R u71 Z364 71),Z5736,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z7817 u55 55),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,Z2438,Z3733⟩,⟨⟨Z683,(R (R Z6847 u28 28) u55 55),Z683,Z683⟩,Z1822,Z2657,(R (R Z4769 u12 12) u76 76)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z7075 u99 99),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,(R u7 Z1984 7),(R u63 (R u57 Z3031 57) 63),Z4992⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u20 20),Z5457,(R (R (R Z166 u3 3) u12 12) u20 20),(R (R (R Z166 u3 3) u12 12) u20 20)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R Z7566 u55 55),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,(R u44 (R Z2267 u12 12) 44),Z3500⟩,⟨⟨(R u65 Z428 65),Z6029,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u1 Z1666 1),Z2488,Z3806⟩,⟨⟨(R u7 Z719 7),Z6885,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u44 Z1838 44),(R Z2690 u20 20),(R (R Z4807 u12 12) u76 76)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7172 u55 55),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2052,(R (R Z3118 u108 108) u122 122),(R (R Z5095 u20 20) u84 84)⟩⟩,⟨⟨⟨Z293,Z5612,Z293,Z293⟩,⟨(R Z1393 u89 89),(R Z7660 u99 99),(R Z1393 u89 89),(R Z1393 u89 89)⟩,(R Z2346 u125 125),Z3550⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R Z6741 u99 99),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,Z1736,(R u121 Z2542 121),Z3874⟩,⟨⟨Z774,Z6912,Z774,Z774⟩,(R (R Z1920 u69 69) u117 117),(R u126 Z2818 126),(R (R Z4852 u12 12) u76 76)⟩,⟨⟨Z1087,Z7243,Z1087,Z1087⟩,(R u57 Z2095 57),(R u126 Z3303 126),(R (R Z5136 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5178 u20 20) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z1135 7),Z7375,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2187 u122 122),Z3376⟩,⟨⟨(R u7 Z336 7),Z5678,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1581 93),(R (R (R Z7753 u28 28) u55 55) u99 99),(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u126 Z2393 126),Z3670⟩,⟨⟨(R u93 Z644 93),(R Z6817 u55 55),(R u93 Z644 93),(R u93 Z644 93)⟩,Z1763,(R Z2608 u122 122),(R (R (R (R Z4751 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z817 1),(R Z7036 u55 55),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1963,(R u121 Z2961 121),(R (R Z4908 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5272,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 Z1197 56),(R Z7472 u99 99),(R u56 Z1197 56),(R u56 Z1197 56)⟩,(R u44 Z2244 44),Z3443⟩,⟨⟨(R u71 Z368 71),Z5755,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1640,(R (R Z7826 u55 55) u99 99),Z1640,Z1640⟩,(R Z2450 u127 127),Z3756⟩,⟨⟨Z696,Z6858,Z696,Z696⟩,(R u44 Z1826 44),(R Z2663 u99 99),(R (R Z4775 u12 12) u76 76)⟩,⟨⟨(R u90 Z907 90),(R Z7111 u99 99),(R u90 Z907 90),(R u90 Z907 90)⟩,(R u7 Z1995 7),(R u121 Z3047 121),Z5010⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z5475,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1358,(R Z7589 u28 28),Z1358,Z1358⟩,Z2310,Z3506⟩,⟨⟨(R (R Z461 u12 12) u26 26),Z6713,(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,(R u65 Z1695 65),(R Z2501 u108 108),Z3828⟩,⟨⟨(R u7 Z725 7),Z6889,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1863,Z2706,(R (R Z4829 u12 12) u76 76)⟩,⟨⟨Z1023,(R Z7181 u99 99),Z1023,Z1023⟩,Z2067,(R (R Z3123 u108 108) u122 122),(R (R Z5117 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5625,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u90 Z1433 90),(R (R Z7696 u28 28) u55 55),(R u90 Z1433 90),(R u90 Z1433 90)⟩,(R u62 Z2356 62),Z3615⟩,⟨⟨Z535,Z6753,Z535,Z535⟩,Z1744,Z2560,Z3878⟩,⟨⟨(R Z783 u12 12),Z6937,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1924,(R (R Z2874 u117 117) u120 120),(R (R Z4860 u12 12) u76 76)⟩,⟨⟨(R Z1101 u54 54),(R Z7255 u28 28),(R Z1101 u54 54),(R Z1101 u54 54)⟩,(R u121 Z2119 121),Z3319,(R (R Z5142 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5220,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1146 7),Z7408,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u44 Z2196 44),Z3386⟩,⟨⟨(R u7 Z340 7),Z5696,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1590 93),(R (R Z7768 u28 28) u55 55),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2402,Z3691⟩,⟨⟨Z654,(R Z6828 u55 55),Z654,Z654⟩,(R Z1788 u3 3),Z2613,(R (R (R (R Z4757 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z847 65),(R Z7046 u99 99),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1971,(R u62 (R u57 Z2971 57) 62),(R (R Z4914 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5285,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1229 u84 84),(R Z7482 u55 55),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u44 Z2250 44),Z3452⟩,⟨⟨Z387,Z5768,Z387,Z387⟩,Z1650,Z2454,Z3778⟩,⟨⟨(R Z703 u94 94),(R Z6864 u99 99),(R Z703 u94 94),(R Z703 u94 94)⟩,Z1830,(R u56 Z2667 56),(R (R Z4782 u12 12) u76 76)⟩,⟨⟨(R Z913 u84 84),(R Z7132 u28 28),(R Z913 u84 84),(R Z913 u84 84)⟩,(R u71 Z2018 71),(R u121 Z3060 121),(R (R Z5061 u20 20) u84 84)⟩⟩,⟨⟨⟨Z267,Z5588,Z267,Z267⟩,⟨Z1375,(R Z7594 u28 28),Z1375,Z1375⟩,(R Z2320 u61 61),Z3524⟩,⟨⟨(R u90 Z476 90),Z6719,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1712,(R Z2505 u108 108),Z3858⟩,⟨⟨(R u71 Z740 71),Z6893,(R u71 Z740 71),(R u71 Z740 71)⟩,(R (R Z1868 u99 99) u108 108),(R (R Z2717 u84 84) u120 120),(R (R Z4838 u12 12) u76 76)⟩,⟨⟨(R u93 Z1060 93),Z7197,(R u93 Z1060 93),(R u93 Z1060 93)⟩,(R Z2077 u120 120),(R u126 Z3202 126),(R (R Z5122 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5653,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R Z7713 u99 99),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1496 u89 89) 93) u94 94) u125 125)⟩,(R u62 Z2364 62),Z3620⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z6764,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,Z1751,(R Z2585 u54 54),Z3882⟩,⟨⟨Z794,Z6957,Z794,Z794⟩,Z1937,(R u56 Z2897 56),(R (R Z4866 u12 12) u76 76)⟩,⟨⟨Z1108,(R Z7276 u99 99),Z1108,Z1108⟩,(R u121 Z2126 121),Z3328,(R (R Z5150 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5159 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1123 u94 94),(R Z7297 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u44 Z2151 44),Z3353⟩,⟨⟨(R u71 Z322 71),Z5665,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1516 62),(R Z7732 u55 55),(R u62 Z1516 62),(R u62 Z1516 62)⟩,(R u126 Z2380 126),Z3644⟩,⟨⟨(R Z621 u5 5),Z6794,(R Z621 u5 5),(R Z621 u5 5)⟩,Z1756,Z2592,(R (R (R (R Z4733 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z806 u76 76),Z6990,(R Z806 u76 76),(R Z806 u76 76)⟩,Z1954,(R u57 Z2933 57),(R (R Z4874 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5251,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1167 71),(R Z7451 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R (R Z2236 u99 99) u108 108),Z3422⟩,⟨⟨(R u71 Z361 71),Z5717,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z7801 u99 99),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,Z2429,Z3727⟩,⟨⟨Z677,(R (R Z6841 u28 28) u99 99),Z677,Z677⟩,Z1819,Z2646,(R (R (R (R Z4762 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨Z864,Z7063,Z864,Z864⟩,Z1976,(R u57 Z3022 57),Z4979⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u12 12) u20 20),Z5444,(R (R (R Z162 u3 3) u12 12) u20 20),(R (R (R Z162 u3 3) u12 12) u20 20)⟩,⟨(R u90 Z1328 90),Z7520,(R u90 Z1328 90),(R u90 Z1328 90)⟩,(R u44 (R Z2264 u12 12) 44),Z3472⟩,⟨⟨(R u65 Z418 65),Z5817,(R u65 Z418 65),(R u65 Z418 65)⟩,(R Z1658 u94 94),Z2469,Z3801⟩,⟨⟨(R u7 Z713 7),Z6876,(R u7 Z713 7),(R u7 Z713 7)⟩,(R u44 Z1835 44),(R u56 Z2678 56),(R (R Z4804 u12 12) u76 76)⟩,⟨⟨Z958,Z7158,Z958,Z958⟩,(R u56 Z2042 56),Z3104,(R (R Z5068 u20 20) u84 84)⟩⟩,⟨⟨⟨Z287,Z5608,Z287,Z287⟩,⟨(R Z1389 u89 89),(R Z7632 u55 55),(R Z1389 u89 89),(R Z1389 u89 89)⟩,(R Z2342 u125 125),Z3545⟩,⟨⟨(R Z488 u76 76),Z6731,(R Z488 u76 76),(R Z488 u76 76)⟩,Z1733,(R u57 (R u53 Z2518 53) 57),Z3866⟩,⟨⟨(R u71 Z749 71),Z6899,(R u71 Z749 71),(R u71 Z749 71)⟩,Z1899,(R (R (R u53 Z2744 53) u54 54) u61 61),(R (R Z4843 u12 12) u76 76)⟩,⟨⟨Z1079,(R Z7231 u99 99),Z1079,Z1079⟩,(R Z2082 u120 120),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R Z5131 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5170 u20 20) u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1128 u94 94),Z7304,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2183 u108 108) u122 122),Z3372⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z5672,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u63 Z1571 63),(R Z7746 u28 28),(R u63 Z1571 63),(R u63 Z1571 63)⟩,(R u126 Z2388 126),Z3651⟩,⟨⟨Z632,(R Z6805 u55 55),Z632,Z632⟩,Z1760,Z2602,(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z810 u76 76),(R (R Z7021 u55 55) u99 99),(R Z810 u76 76),(R Z810 u76 76)⟩,Z1960,(R u57 Z2945 57),(R (R Z4884 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5262,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1174 71),Z7466,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2240 u99 99) u108 108),Z3428⟩,⟨⟨(R u71 Z365 71),Z5741,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1637,(R Z7821 u99 99),Z1637,Z1637⟩,Z2440,Z3735⟩,⟨⟨Z685,Z6848,Z685,Z685⟩,(R u44 Z1823 44),(R Z2660 u99 99),(R (R Z4772 u12 12) u76 76)⟩,⟨⟨(R u90 Z895 90),Z7077,(R u90 Z895 90),(R u90 Z895 90)⟩,(R u7 Z1986 7),(R u57 Z3032 57),Z5000⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),Z5466,(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R Z7568 u28 28),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,(R u44 (R Z2268 u12 12) 44),Z3501⟩,⟨⟨(R u65 Z431 65),Z6329,(R u65 Z431 65),(R u65 Z431 65)⟩,(R u1 Z1672 1),Z2489,Z3823⟩,⟨⟨(R u7 Z720 7),Z6886,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1856,Z2694,(R (R Z4811 u12 12) u76 76)⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z7173,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2057,(R Z3119 u122 122),(R (R Z5096 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z294 u69 69),Z5617,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u90 Z1421 90),(R Z7668 u99 99),(R u90 Z1421 90),(R u90 Z1421 90)⟩,Z2348,Z3610⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R Z6747 u55 55),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,Z1740,(R u121 Z2547 121),Z3875⟩,⟨⟨(R Z779 u12 12),Z6923,(R Z779 u12 12),(R Z779 u12 12)⟩,(R (R Z1921 u69 69) u117 117),(R (R Z2821 u117 117) u120 120),(R (R Z4853 u12 12) u76 76)⟩,⟨⟨Z1088,Z7245,Z1088,Z1088⟩,(R u121 Z2112 121),(R u126 Z3306 126),(R (R Z5138 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5181 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1137 7),(R Z7381 u99 99),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2188 u108 108) u122 122),Z3382⟩,⟨⟨(R u7 Z337 7),Z5680,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1582 93),(R Z7761 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R u126 Z2394 126),Z3675⟩,⟨⟨(R Z647 u69 69),Z6818,(R Z647 u69 69),(R Z647 u69 69)⟩,Z1764,(R Z2610 u122 122),(R (R (R (R Z4753 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u1 Z823 1),Z7037,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1965,(R (R (R u121 (R Z2964 u89 89) 121) u122 122) u125 125),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5275,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1203 u20 20),(R (R Z7473 u55 55) u99 99),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u44 Z2245 44),Z3445⟩,⟨⟨(R u71 Z369 71),Z5761,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1641,(R (R Z7832 u55 55) u99 99),Z1641,Z1641⟩,(R Z2451 u127 127),Z3763⟩,⟨⟨(R Z699 u94 94),Z6861,(R Z699 u94 94),(R Z699 u94 94)⟩,(R u44 Z1827 44),(R Z2664 u99 99),(R (R Z4776 u12 12) u76 76)⟩,⟨⟨(R u90 Z908 90),(R Z7117 u55 55),(R u90 Z908 90),(R u90 Z908 90)⟩,(R u71 Z2007 71),(R u121 Z3048 121),Z5019⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z5481,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨Z1372,(R (R Z7590 u28 28) u99 99),Z1372,Z1372⟩,(R Z2316 u61 61),Z3517⟩,⟨⟨(R (R Z466 u12 12) u26 26),Z6715,(R (R Z466 u12 12) u26 26),(R (R Z466 u12 12) u26 26)⟩,(R u65 Z1703 65),(R Z2502 u108 108),Z3829⟩,⟨⟨(R u71 Z733 71),Z6890,(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1865 u99 99) u108 108),(R (R Z2714 u84 84) u120 120),(R (R Z4830 u12 12) u76 76)⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z7183,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,Z2069,(R u62 Z3193 62),(R (R Z5119 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z5626,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7698 u99 99),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u62 Z2358 62),Z3616⟩,⟨⟨Z538,(R Z6757 u99 99),Z538,Z538⟩,Z1746,Z2576,Z3879⟩,⟨⟨(R Z784 u12 12),(R Z6939 u99 99),(R Z784 u12 12),(R Z784 u12 12)⟩,Z1925,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z4861 u12 12) u76 76)⟩,⟨⟨(R Z1102 u54 54),(R (R Z7256 u28 28) u55 55),(R Z1102 u54 54),(R Z1102 u54 54)⟩,(R u121 Z2121 121),Z3321,(R (R Z5143 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5235,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z1158 71),(R Z7413 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u44 Z2198 44),Z3388⟩,⟨⟨(R u7 Z341 7),Z5700,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1591 93),(R Z7769 u99 99),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u63 Z2404 63),Z3696⟩,⟨⟨Z657,(R Z6832 u99 99),Z657,Z657⟩,(R Z1789 u3 3),Z2623,(R (R (R (R Z4758 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z849 65),Z7048,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1972,Z3018,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5286,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7486,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,(R u44 Z2253 44),Z3455⟩,⟨⟨(R u1 Z389 1),Z5772,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1651,(R u44 Z2459 44),Z3780⟩,⟨⟨(R Z704 u94 94),(R Z6867 u99 99),(R Z704 u94 94),(R Z704 u94 94)⟩,Z1831,Z2668,(R (R Z4800 u12 12) u76 76)⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z7150,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,(R u71 Z2019 71),(R Z3069 u127 127),(R (R Z5063 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5590,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1376,(R Z7595 u28 28),Z1376,Z1376⟩,(R Z2321 u61 61),Z3528⟩,⟨⟨(R u90 Z483 90),Z6720,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1723,(R Z2506 u108 108),Z3859⟩,⟨⟨(R u71 Z742 71),(R Z6894 u99 99),(R u71 Z742 71),(R u71 Z742 71)⟩,(R (R Z1869 u99 99) u108 108),(R (R Z2718 u84 84) u120 120),(R (R Z4839 u12 12) u76 76)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7199,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,Z2078,(R u126 Z3207 126),(R (R Z5125 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z5656,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z7715 u99 99),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,(R u62 Z2365 62),Z3632⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z6772 u99 99),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,Z1752,(R Z2586 u54 54),Z3883⟩,⟨⟨Z798,(R Z6961 u28 28),Z798,Z798⟩,(R Z1950 u54 54),(R (R u56 (R (R Z2899 u54 54) u55 55) 56) u64 64),(R (R Z4868 u12 12) u76 76)⟩,⟨⟨Z1109,Z7281,Z1109,Z1109⟩,(R u121 Z2128 121),Z3335,(R (R Z5151 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z5160 u20 20) u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1124 u94 94),Z7298,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2161,Z3355⟩,⟨⟨(R u71 Z330 71),Z5666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1520 62),(R Z7739 u28 28),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u126 Z2382 126),Z3645⟩,⟨⟨(R (R Z625 u5 5) u29 29),Z6795,(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,Z1757,Z2596,(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R Z807 u76 76),(R Z6999 u28 28),(R Z807 u76 76),(R Z807 u76 76)⟩,Z1955,(R u57 Z2936 57),(R (R Z4876 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5256,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1169 71),Z7456,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2237 u99 99) u108 108),Z3424⟩,⟨⟨(R u71 Z362 71),Z5718,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z7807 u55 55),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,Z2432,Z3729⟩,⟨⟨Z679,(R Z6843 u28 28),Z679,Z679⟩,(R u44 Z1820 44),Z2648,(R (R (R (R Z4763 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z885 u20 20) u26 26),Z7065,(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,Z1977,(R u63 (R u57 Z3029 57) 63),Z4986⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z5448,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z7539 u99 99),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,(R u44 (R Z2265 u12 12) 44),Z3489⟩,⟨⟨(R u65 Z422 65),Z5821,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1659,(R u44 Z2472 44),Z3803⟩,⟨⟨(R u7 Z714 7),(R Z6883 u55 55),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u44 Z1836 44),Z2680,(R (R Z4805 u12 12) u76 76)⟩,⟨⟨Z961,Z7165,Z961,Z961⟩,(R u56 Z2044 56),Z3106,(R (R Z5071 u20 20) u84 84)⟩⟩,⟨⟨⟨Z288,Z5609,Z288,Z288⟩,⟨(R Z1390 u89 89),Z7641,(R Z1390 u89 89),(R Z1390 u89 89)⟩,(R Z2344 u125 125),Z3546⟩,⟨⟨Z493,Z6732,Z493,Z493⟩,Z1734,(R u121 Z2535 121),Z3868⟩,⟨⟨(R u71 Z751 71),(R Z6900 u55 55),(R u71 Z751 71),(R u71 Z751 71)⟩,Z1902,(R u126 Z2815 126),(R (R Z4844 u12 12) u76 76)⟩,⟨⟨Z1081,(R Z7241 u99 99),Z1081,Z1081⟩,Z2083,(R (R u63 (R (R Z3235 u55 55) u61 61) 63) u64 64),(R (R Z5132 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5172 u20 20) u84 84),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1129,(R Z7322 u28 28),Z1129,Z1129⟩,(R (R Z2185 u108 108) u122 122),Z3373⟩,⟨⟨Z334,Z5673,Z334,Z334⟩,⟨(R Z1574 u29 29),(R (R Z7749 u28 28) u99 99),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u126 Z2390 126),Z3661⟩,⟨⟨(R u93 Z635 93),(R Z6808 u28 28),(R u93 Z635 93),(R u93 Z635 93)⟩,Z1761,Z2605,(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z811,Z7029,Z811,Z811⟩,Z1961,(R u121 Z2955 121),(R (R Z4887 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5269,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1175 71),(R Z7468 u99 99),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R Z2241 u99 99),Z3430⟩,⟨⟨(R u71 Z366 71),Z5753,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1638,(R (R Z7822 u55 55) u99 99),Z1638,Z1638⟩,(R Z2448 u127 127),Z3738⟩,⟨⟨Z689,(R Z6849 u99 99),Z689,Z689⟩,Z1824,Z2661,(R (R Z4773 u12 12) u76 76)⟩,⟨⟨Z897,Z7080,Z897,Z897⟩,(R u7 Z1990 7),(R u57 Z3034 57),Z5004⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),Z5473,(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z7578 u28 28),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,Z2295,Z3503⟩,⟨⟨(R Z436 u89 89),(R Z6493 u28 28),(R Z436 u89 89),(R Z436 u89 89)⟩,(R u65 Z1692 65),Z2495,Z3826⟩,⟨⟨(R u7 Z722 7),Z6887,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1857,Z2695,(R (R Z4826 u12 12) u76 76)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z7177,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2058,(R (R Z3120 u108 108) u122 122),(R (R Z5115 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z295 u69 69),Z5618,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u90 Z1424 90),Z7680,(R u90 Z1424 90),(R u90 Z1424 90)⟩,(R u62 Z2351 62),Z3611⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z6748,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,Z1741,(R u121 Z2548 121),Z3876⟩,⟨⟨(R Z780 u12 12),(R Z6925 u99 99),(R Z780 u12 12),(R Z780 u12 12)⟩,(R (R Z1922 u69 69) u117 117),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4857 u12 12) u76 76)⟩,⟨⟨(R Z1098 u54 54),(R Z7247 u55 55),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R u121 Z2115 121),(R (R Z3315 u120 120) u127 127),(R (R Z5140 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5185 u20 20) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),Z7390,(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2189,Z3384⟩,⟨⟨(R u7 Z338 7),Z5685,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1584,(R (R Z7762 u28 28) u55 55),Z1584,Z1584⟩,Z2396,Z3689⟩,⟨⟨Z652,(R Z6822 u99 99),Z652,Z652⟩,Z1773,(R Z2611 u122 122),(R (R (R (R Z4755 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z840 65),Z7038,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1966,(R u62 (R u57 Z2966 57) 62),(R (R Z4910 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5277,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1210,Z7474,Z1210,Z1210⟩,(R u44 Z2247 44),Z3446⟩,⟨⟨(R u71 Z370 71),Z5762,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1642,(R Z7842 u55 55),Z1642,Z1642⟩,(R Z2452 u127 127),Z3775⟩,⟨⟨(R Z701 u94 94),(R Z6862 u55 55),(R Z701 u94 94),(R Z701 u94 94)⟩,Z1828,(R Z2665 u99 99),(R (R Z4777 u12 12) u76 76)⟩,⟨⟨Z909,(R Z7121 u99 99),Z909,Z909⟩,(R u71 Z2012 71),(R u121 Z3058 121),Z5029⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5486,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1373,(R Z7591 u28 28),Z1373,Z1373⟩,(R Z2318 u61 61),Z3519⟩,⟨⟨(R u90 Z472 90),Z6716,(R u90 Z472 90),(R u90 Z472 90)⟩,(R u65 Z1704 65),(R Z2503 u108 108),Z3830⟩,⟨⟨(R u71 Z736 71),(R Z6891 u28 28),(R u71 Z736 71),(R u71 Z736 71)⟩,(R (R Z1866 u99 99) u108 108),(R (R Z2715 u84 84) u120 120),(R (R Z4831 u12 12) u76 76)⟩,⟨⟨(R u93 Z1051 93),Z7191,(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2071,(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),(R (R Z5120 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5627,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1487 93),(R Z7705 u99 99),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u62 Z2360 62),Z3617⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z6762,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1749,(R Z2581 u54 54),Z3880⟩,⟨⟨Z787,Z6941,Z787,Z787⟩,Z1928,(R (R Z2876 u120 120) u127 127),(R (R Z4862 u12 12) u76 76)⟩,⟨⟨Z1103,Z7260,Z1103,Z1103⟩,(R u121 Z2123 121),Z3322,(R (R Z5146 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5242,Z35,Z35⟩,⟨(R u71 Z1161 71),(R Z7437 u99 99),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2207,Z3390⟩,⟨⟨(R u7 Z342 7),Z5709,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1604 u127 127),(R Z7777 u99 99),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u63 Z2407 63),Z3708⟩,⟨⟨Z663,Z6833,Z663,Z663⟩,(R Z1790 u3 3),(R Z2634 u55 55),(R (R (R (R Z4759 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z853 65),Z7050,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1973,(R u63 (R u57 Z3019 57) 63),(R (R Z4919 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5290,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7488 u55 55),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,(R u44 Z2254 44),Z3469⟩,⟨⟨(R u1 Z392 1),Z5777,(R u1 Z392 1),(R u1 Z392 1)⟩,(R Z1654 u94 94),(R u44 Z2461 44),Z3782⟩,⟨⟨Z705,(R (R Z6868 u55 55) u99 99),Z705,Z705⟩,(R u44 Z1832 44),(R u56 Z2671 56),(R (R Z4801 u12 12) u76 76)⟩,⟨⟨(R (R Z940 u3 3) u20 20),(R Z7152 u99 99),(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,(R u71 Z2023 71),Z3071,(R (R Z5065 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5591,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1384,(R (R Z7596 u28 28) u55 55),Z1384,Z1384⟩,Z2325,Z3530⟩,⟨⟨Z484,Z6725,Z484,Z484⟩,Z1724,Z2507,Z3860⟩,⟨⟨(R u71 Z745 71),Z6895,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1871,(R (R (R (R u53 Z2740 53) u54 54) u55 55) u61 61),(R (R Z4840 u12 12) u76 76)⟩,⟨⟨Z1076,Z7200,Z1076,Z1076⟩,(R Z2079 u120 120),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R (R Z5127 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z5658,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),Z7725,(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1498 u89 89) 93) u94 94) u125 125)⟩,(R u62 Z2367 62),Z3633⟩,⟨⟨(R Z545 u67 67),(R Z6778 u55 55),(R Z545 u67 67),(R Z545 u67 67)⟩,Z1753,Z2587,Z3884⟩,⟨⟨Z799,Z6980,Z799,Z799⟩,Z1951,(R (R u56 (R (R Z2900 u54 54) u55 55) 56) u64 64),(R (R Z4869 u12 12) u76 76)⟩,⟨⟨Z1114,Z7285,Z1114,Z1114⟩,Z2131,Z3341,(R (R Z5152 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5165 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1126 u94 94),(R Z7300 u99 99),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2171,Z3357⟩,⟨⟨(R u71 Z331 71),Z5667,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,(R (R Z7741 u28 28) u99 99),Z1553,Z1553⟩,(R u126 Z2384 126),Z3647⟩,⟨⟨(R u93 Z628 93),(R Z6799 u99 99),(R u93 Z628 93),(R u93 Z628 93)⟩,Z1758,Z2598,(R (R Z4739 u12 12) u76 76)⟩,⟨⟨Z808,(R Z7016 u99 99),Z808,Z808⟩,Z1956,(R u57 Z2939 57),(R (R Z4877 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5258,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1171 71),Z7458,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R Z2238 u108 108),Z3425⟩,⟨⟨(R u71 Z363 71),Z5725,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1630 u64 64),Z7810,(R Z1630 u64 64),(R Z1630 u64 64)⟩,Z2434,Z3732⟩,⟨⟨Z680,(R Z6846 u28 28),Z680,Z680⟩,Z1821,Z2652,(R (R (R (R Z4766 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R Z887 u20 20),Z7073,(R Z887 u20 20),(R Z887 u20 20)⟩,(R u7 Z1981 7),(R u63 (R u57 Z3030 57) 63),Z4991⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),Z5452,(R (R Z164 u3 3) u20 20),(R (R Z164 u3 3) u20 20)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R Z7550 u99 99),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,(R u44 (R Z2266 u12 12) 44),Z3498⟩,⟨⟨(R u65 Z424 65),Z5855,(R u65 Z424 65),(R u65 Z424 65)⟩,(R u1 Z1663 1),Z2482,Z3805⟩,⟨⟨(R u7 Z716 7),Z6884,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1837,(R u56 Z2683 56),(R (R Z4806 u12 12) u76 76)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7166 u55 55),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,(R u56 Z2047 56),Z3115,(R (R Z5090 u20 20) u84 84)⟩⟩,⟨⟨⟨Z291,Z5610,Z291,Z291⟩,⟨(R Z1391 u89 89),(R Z7650 u28 28),(R Z1391 u89 89),(R Z1391 u89 89)⟩,(R Z2345 u125 125),Z3547⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z6733,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,Z1735,(R u121 Z2541 121),Z3873⟩,⟨⟨Z758,Z6906,Z758,Z758⟩,(R Z1919 u69 69),(R u126 Z2816 126),(R (R Z4847 u12 12) u76 76)⟩,⟨⟨Z1082,Z7242,Z1082,Z1082⟩,(R u57 Z2089 57),(R u126 Z3302 126),(R (R Z5133 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5176 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z1132 7),(R Z7360 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2186 u108 108) u122 122),Z3375⟩,⟨⟨(R u7 Z335 7),Z5674,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1580 93),(R (R Z7752 u28 28) u99 99),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u126 Z2391 126),Z3663⟩,⟨⟨(R u93 Z637 93),Z6812,(R u93 Z637 93),(R u93 Z637 93)⟩,Z1762,(R Z2607 u122 122),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z7030 u55 55),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1962,(R u121 Z2956 121),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5270,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1182,(R Z7469 u99 99),Z1182,Z1182⟩,(R u44 Z2243 44),Z3441⟩,⟨⟨(R u71 Z367 71),Z5754,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1639,(R Z7825 u99 99),Z1639,Z1639⟩,Z2449,Z3739⟩,⟨⟨Z691,(R Z6856 u99 99),Z691,Z691⟩,Z1825,(R Z2662 u99 99),(R (R Z4774 u12 12) u76 76)⟩,⟨⟨(R u90 Z899 90),(R Z7097 u28 28),(R u90 Z899 90),(R u90 Z899 90)⟩,(R u7 Z1992 7),(R u121 Z3046 121),Z5005⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z5474,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨Z1341,(R Z7588 u28 28),Z1341,Z1341⟩,Z2297,Z3505⟩,⟨⟨Z440,Z6661,Z440,Z440⟩,(R u65 Z1694 65),Z2500,Z3827⟩,⟨⟨(R u7 Z723 7),Z6888,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1860,Z2700,(R (R Z4828 u12 12) u76 76)⟩,⟨⟨(R Z969 u67 67),Z7179,(R Z969 u67 67),(R Z969 u67 67)⟩,Z2061,(R (R Z3121 u108 108) u122 122),(R (R Z5116 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z5619,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1427,(R Z7695 u28 28),Z1427,Z1427⟩,(R u62 Z2354 62),Z3613⟩,⟨⟨(R Z519 u3 3),Z6750,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1743,(R Z2556 u117 117),Z3877⟩,⟨⟨Z782,Z6927,Z782,Z782⟩,(R (R Z1923 u69 69) u117 117),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R Z4859 u12 12) u76 76)⟩,⟨⟨(R Z1100 u54 54),(R Z7252 u28 28),(R Z1100 u54 54),(R Z1100 u54 54)⟩,(R u121 Z2117 121),Z3318,(R (R Z5141 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5215,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R Z7397 u55 55),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u44 Z2194 44),Z3385⟩,⟨⟨(R u7 Z339 7),Z5693,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1585,(R Z7766 u28 28),Z1585,Z1585⟩,Z2401,Z3690⟩,⟨⟨Z653,Z6823,Z653,Z653⟩,(R Z1787 u3 3),(R Z2612 u122 122),(R (R (R (R Z4756 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z843 65),Z7042,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1969,(R u62 (R u57 Z2970 57) 62),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5278,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1222,Z7481,Z1222,Z1222⟩,(R u44 Z2248 44),Z3449⟩,⟨⟨Z386,Z5766,Z386,Z386⟩,⟨Z1649,(R Z7848 u55 55),Z1649,Z1649⟩,(R Z2453 u127 127),Z3776⟩,⟨⟨(R Z702 u94 94),(R Z6863 u99 99),(R Z702 u94 94),(R Z702 u94 94)⟩,(R u44 Z1829 44),Z2666,(R (R Z4778 u12 12) u76 76)⟩,⟨⟨(R u90 Z910 90),(R Z7127 u55 55),(R u90 Z910 90),(R u90 Z910 90)⟩,(R u71 Z2013 71),(R u121 Z3059 121),(R (R Z5060 u20 20) u84 84)⟩⟩,⟨⟨⟨Z247,Z5494,Z247,Z247⟩,⟨Z1374,(R Z7592 u28 28),Z1374,Z1374⟩,(R Z2319 u61 61),Z3521⟩,⟨⟨Z473,Z6717,Z473,Z473⟩,(R Z1706 u99 99),Z2504,Z3854⟩,⟨⟨(R u71 Z739 71),Z6892,(R u71 Z739 71),(R u71 Z739 71)⟩,(R Z1867 u99 99),(R Z2716 u84 84),(R (R Z4836 u12 12) u76 76)⟩,⟨⟨(R u93 Z1054 93),Z7193,(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2074,(R u126 Z3201 126),(R (R Z5121 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z5630,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),Z7710,(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125),(R (R (R u93 (R Z1495 u89 89) 93) u94 94) u125 125)⟩,(R u62 Z2362 62),Z3619⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z6763 u55 55),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,Z1750,(R Z2582 u54 54),Z3881⟩,⟨⟨Z788,Z6953,Z788,Z788⟩,Z1931,(R (R Z2877 u117 117) u127 127),(R (R Z4863 u12 12) u76 76)⟩,⟨⟨Z1106,Z7263,Z1106,Z1106⟩,(R u121 Z2125 121),Z3326,(R (R Z5149 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5245,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z1163 71),(R Z7443 u55 55),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2228,Z3413⟩,⟨⟨(R u7 Z343 7),Z5710,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1606,Z7788,Z1606,Z1606⟩,(R u63 Z2413 63),Z3713⟩,⟨⟨Z666,(R Z6838 u55 55),Z666,Z666⟩,(R Z1791 u3 3),Z2643,(R (R (R (R Z4760 u12 12) u20 20) u76 76) u84 84)⟩,⟨⟨(R u65 Z856 65),Z7059,(R u65 Z856 65),(R u65 Z856 65)⟩,Z1974,(R u57 Z3020 57),Z4925⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5434,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z7491 u28 28),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,(R u44 Z2256 44),Z3470⟩,⟨⟨(R u1 Z398 1),Z5789,(R u1 Z398 1),(R u1 Z398 1)⟩,(R Z1655 u94 94),Z2463,Z3789⟩,⟨⟨(R u7 Z707 7),Z6869,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u44 Z1833 44),(R u56 Z2672 56),(R (R Z4802 u12 12) u76 76)⟩,⟨⟨(R (R Z942 u3 3) u20 20),(R Z7153 u99 99),(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,Z2030,(R (R Z3093 u28 28) u64 64),(R (R Z5066 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5601,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1387,(R Z7622 u55 55),Z1387,Z1387⟩,Z2334,Z3531⟩,⟨⟨(R u90 Z485 90),Z6729,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1726,(R u57 Z2509 57),Z3861⟩,⟨⟨(R u71 Z746 71),Z6896,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u53 Z1879 53),(R (R (R (R u53 Z2741 53) u54 54) u55 55) u61 61),(R (R Z4841 u12 12) u76 76)⟩,⟨⟨Z1077,(R Z7208 u99 99),Z1077,Z1077⟩,(R Z2080 u120 120),(R (R u63 (R (R Z3232 u55 55) u61 61) 63) u64 64),(R (R Z5128 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u71 Z320 71),Z5661,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R Z7726 u55 55),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,(R u62 Z2368 62),Z3635⟩,⟨⟨Z599,Z6790,Z599,Z599⟩,Z1754,Z2589,Z3885⟩,⟨⟨Z800,(R Z6985 u99 99),Z800,Z800⟩,Z1952,(R (R u56 (R (R Z2902 u54 54) u55 55) 56) u64 64),(R (R Z4870 u12 12) u76 76)⟩,⟨⟨Z1115,(R Z7286 u55 55),Z1115,Z1115⟩,Z2136,Z3351,(R (R Z5155 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23293 ok23293)
