import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s34998 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359083) (lf 90117) (lf 90117)) (node (lf 12013854883) (lf 819749693805658152) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 868442) (lf 1630279) (lf 1630279)) (node (lf 8121098313) (lf 8191210127429340741640) (lf 8121098313) (lf 8121098313))) (node (node (lf 221195) (lf 327687) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 864785691287486508) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1130534357749841932) (lf 7449862223) (lf 7449862223)) (node (lf 811059) (lf 6272640663966070390804) (lf 811059) (lf 811059))) (node (node (lf 10134659219) (lf 126453166161992) (lf 10134659219) (lf 10134659219)) (node (lf 12349489300) (lf 864793390150582330) (lf 12349489300) (lf 12349489300)) (node (lf 9076798001593970114710) (lf 138001058709546) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260675) (lf 792726996127137824) (lf 3260675) (lf 3260675))) (node (node (lf 85232590957989897410068490) (lf 15436177510) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 11732412989545260630046) (lf 15301640264) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123160269340830) (lf 675614713043927048) (lf 123160269340830) (lf 123160269340830)) (node (lf 3260721) (lf 8781541999571487998020) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1035930175722176552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528773) (lf 131956831289446) (lf 4899528773) (lf 4899528773)) (node (lf 7315742821) (lf 7010429357724455305228) (lf 7315742821) (lf 7315742821))) (node (node (lf 81000834017453136398098442) (lf 837769595577647158) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12819226795) (lf 112161729380396) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 1130496975025029142) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 891795194289324054) (lf 958549) (lf 958549))) (node (node (lf 10537312389) (lf 1035944471588290644) (lf 10537312389) (lf 10537312389)) (node (lf 105015642742935) (lf 1035930175990972474) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564384981) (lf 1130525564072607792) (lf 14564384981) (lf 14564384981)) (node (lf 3260685) (lf 855785095410728998) (lf 3260685) (lf 3260685))) (node (node (lf 33537319477261) (lf 963856087935942684) (lf 33537319477261) (lf 33537319477261)) (node (lf 35738356162593) (lf 1008918473160212556) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181492323) (lf 7231817306008113594376) (lf 7181492323) (lf 7181492323)) (lf 3506497))) (node (node (node (lf 1409392645) (lf 85771235688476) (lf 1409392645) (lf 1409392645)) (node (lf 32438747504683) (lf 1117004865827602472) (lf 32438747504683) (lf 32438747504683)) (node (lf 58829979607107) (lf 1130485978969063432) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 972854491231813644) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 864793392365174842) (lf 385055) (lf 385055)) (node (lf 62125695639569) (lf 1116987273641803820) (lf 62125695639569) (lf 62125695639569)) (node (lf 990910679573217476) (lf 138001058578458) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 141303956054201) (lf 855768595756744730) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 14429708439) (lf 123154631229530) (lf 14429708439) (lf 14429708439)) (node (lf 16711688377) (lf 12885639232) (lf 16711688377) (lf 16711688377)) (node (lf 104576584825608357357961242) (lf 1130522266879852612) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162395) (lf 7010555475006696325162) (lf 3162395) (lf 3162395))) (node (node (lf 4228128799) (lf 837755299711893532) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 131955086458956) (lf 5033746499) (lf 5033746499)) (node (lf 6912794663) (lf 6494001586253917896712) (lf 6912794663) (lf 6912794663)) (lf 3342667))) (node (node (node (lf 319495) (lf 102263909990440) (lf 319495) (lf 319495)) (node (lf 1417261) (lf 1080990361923141672) (lf 1417261) (lf 1417261)) (node (lf 13758980293) (lf 1130488178260787212) (lf 13758980293) (lf 13758980293)) (node (lf 62129856946225) (lf 7453340366678639755276) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 2214731789) (lf 105562445135936) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564863632) (lf 1008906378532159542) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 135804653084887) (lf 138003608223776) (lf 135804653084887) (lf 135804653084887)) (node (lf 2105565) (lf 882806692369694746) (lf 2105565) (lf 2105565))) (node (node (lf 118757323341960) (lf 15033491552) (lf 118757323341960) (lf 118757323341960)) (node (lf 1126002723126591642) (lf 116554273030216) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101304989) (lf 6493884492663606050824) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 972881985465417790) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732817) (lf 112160655638556) (lf 35736342732817) (lf 35736342732817)) (node (lf 55531042086981) (lf 136353669906516) (lf 55531042086981) (lf 55531042086981)) (node (lf 7584145509) (lf 7010555456314998652936) (lf 7584145509) (lf 7584145509)) (lf 3490139)))) (node (node (node (node (lf 286727) (lf 3211631) (lf 286727) (lf 286727)) (node (lf 1876131) (lf 963864884028997672) (lf 1876131) (lf 1876131)) (node (lf 56630687899719) (lf 126458870415456) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030211084363) (lf 7969876220142187741192) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 1269899) (lf 837764098019508268) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1035922479140896812) (lf 7449485359) (lf 7449485359)) (node (lf 16175079569) (lf 1130494775867523092) (lf 16175079569) (lf 16175079569)) (node (lf 2023651) (lf 7305703368091958116372) (lf 2023651) (lf 2023651))) (node (node (lf 10403111059) (lf 1105992) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 1035930175722291258) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426882133) (lf 1130514568553513002) (lf 66526426882133) (lf 66526426882133)) (node (lf 3482023) (lf 104465953177632) (lf 3482023) (lf 3482023))) (node (node (lf 6862900449933387776138) (lf 1138794) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372703) (lf 131948912394312) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690018337) (lf 7010438362724686807048) (lf 53332690018337) (lf 53332690018337)) (lf 3359035))) (node (node (node (lf 1597575) (lf 3391869) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 1116998268757737512) (lf 127005875298467) (lf 127005875298467)) (node (lf 4899528713) (lf 16643981418) (lf 4899528713) (lf 4899528713)) (node (lf 7584194637) (lf 7453160222693544607756) (lf 7584194637) (lf 7584194637))) (node (node (lf 6346382602072256233604) (lf 954863185889493046) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040583343) (lf 9150548925446248644652) (lf 16040583343) (lf 16040583343)) (node (lf 1744981) (lf 1130511268676403222) (lf 1744981) (lf 1744981)) (node (lf 8121147447) (lf 6494019608349008805910) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295408773) (lf 14227767307) (lf 14295408773) (lf 14295408773)) (node (lf 9076653869361651925158) (lf 131953878499386) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 138002266783818) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 972878685722574886) (lf 3244303) (lf 3244303))) (node (node (lf 86322065875085) (lf 6862963500321660567580) (lf 86322065875085) (lf 86322065875085)) (node (lf 1441187618913386528) (lf 13690945612) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 15504007363) (lf 8781343808202534502408) (lf 15504007363) (lf 15504007363)) (lf 3195205))) (node (node (node (lf 10000343173) (lf 85771235835932) (lf 10000343173) (lf 10000343173)) (node (lf 58827831861283) (lf 14227767336) (lf 58827831861283) (lf 58827831861283)) (node (lf 99740291233317385788735498) (lf 1130496974085505032) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129856897103) (lf 7305658327697637818380) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1187979) (lf 102263641948218) (lf 1187979) (lf 1187979)) (node (lf 91882494649641645491159056) (lf 136350985551916) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 990910679573102740) (lf 1130514567479771162) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 136905708208312) (lf 6272640667264605274138) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 7896026205551422750854) (lf 9329000538) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 34638710399003) (lf 1116998268758081600) (lf 34638710399003) (lf 34638710399003)) (node (lf 6510321755) (lf 1130522267014070342) (lf 6510321755) (lf 6510321755)) (node (lf 3375389) (lf 7453340383171314171946) (lf 3375389) (lf 3375389))) (node (node (lf 6375596059) (lf 864776896402423836) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1008922871206723668) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526599) (lf 7305658325498614562824) (lf 131407143526599) (lf 131407143526599)) (lf 3490125))) (node (node (node (lf 1368199) (lf 117657073008680) (lf 1368199) (lf 1368199)) (node (lf 59926403964941) (lf 868392) (lf 59926403964941) (lf 59926403964941)) (node (lf 14832738501) (lf 765688910721662988) (lf 14832738501) (lf 14832738501)) (node (lf 17248952559) (lf 8781541968785162420236) (lf 17248952559) (lf 17248952559))) (node (node (lf 3288604689) (lf 12885426187) (lf 3288604689) (lf 3288604689)) (node (lf 1499315) (lf 116560447045686) (lf 1499315) (lf 1499315)) (node (lf 122609976631495) (lf 101166210785318) (lf 122609976631495) (lf 122609976631495)) (node (lf 17249018081) (lf 1071957876719599642) (lf 17249018081) (lf 17249018081))) (node (node (lf 118759605043336) (lf 1035953267949748324) (lf 118759605043336) (lf 118759605043336)) (node (lf 4362575917) (lf 1008923970718318664) (lf 4362575917) (lf 4362575917)) (node (lf 1008927826794610844) (lf 7453115184498247565320) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3244331) (lf 1071964475802632260) (lf 3244331) (lf 3244331))) (node (node (lf 10625756950164884652048) (lf 117658213859356) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 117111747289283) (lf 9150593984532266614870) (lf 117111747289283) (lf 117111747289283)) (node (lf 8121098343) (lf 7969786148149640167432) (lf 8121098343) (lf 8121098343)) (lf 3318163)))) (node (node (node (node (lf 286739) (lf 3457393) (lf 286739) (lf 286739)) (node (lf 125355869618308) (lf 11543085096) (lf 125355869618308) (lf 125355869618308)) (node (lf 98531217821735768226848774) (lf 9150621013826612281444) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076801067) (lf 7969885227341442498568) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 24740152582149) (lf 94567328989228) (lf 24740152582149) (lf 24740152582149)) (node (lf 4228243495) (lf 11543314476) (lf 4228243495) (lf 4228243495)) (node (lf 131956429389968) (lf 1130507970007253012) (lf 131956429389968) (lf 131956429389968)) (node (lf 2056403) (lf 7969876226739257507860) (lf 2056403) (lf 2056403))) (node (node (lf 14161240211) (lf 112159515033676) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503578646) (lf 918836585679126586) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332287332425) (lf 101166881873968) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211529) (lf 891820483057057824) (lf 3211529) (lf 3211529))) (node (node (lf 837756402512576650) (lf 16107266160) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 864796144299327662) (lf 16107044936) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321437) (lf 7969669054559328321544) (lf 15101321437) (lf 15101321437)) (lf 3244351))) (node (node (node (lf 1335443) (lf 3506557) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 117653516124200) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286921) (lf 137999045009434) (lf 5973286921) (lf 5973286921)) (node (lf 7315497005) (lf 7010456379322219577356) (lf 7315497005) (lf 7315497005))) (node (node (lf 7527046286980775231620) (lf 1008906381418037302) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 62126769446959) (lf 11543461932) (lf 62126769446959) (lf 62126769446959)) (node (lf 102762974726246480931749908) (lf 1130525562327777302) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16712130775) (lf 999900282413105174) (lf 16712130775) (lf 16712130775))) (node (node (lf 1237015) (lf 1035945568885194763) (lf 1237015) (lf 1237015)) (node (lf 9076653868811560468630) (lf 9150503900445091135552) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189259) (lf 1130511271360757822) (lf 52233044189259) (lf 52233044189259)) (node (lf 3178773) (lf 7453340380972290916390) (lf 3178773) (lf 3178773))) (node (node (lf 86321998758028) (lf 9150359765465805717532) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624272048) (lf 1026932872340865100) (lf 106115624272048) (lf 106115624272048)) (node (lf 15369789637) (lf 101164196823048) (lf 15369789637) (lf 15369789637)) (lf 3260743))) (node (node (node (lf 1155205) (lf 1080949681804935196) (lf 1155205) (lf 1155205)) (node (lf 90068884532267569981440010) (lf 14362001448) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1679437) (lf 1130511267736879112) (lf 1679437) (lf 1679437)) (node (lf 13503521126143398363182) (lf 7453250294686092181516) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1302667) (lf 12483354682) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 8486340043499488362550) (lf 132504104607917) (lf 132504104607917)) (node (lf 48934106488855) (lf 137999849668640) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7453232287984164061210) (lf 1007707) (lf 1007707))) (node (node (lf 12416376969) (lf 737291) (lf 12416376969) (lf 12416376969)) (node (lf 94905178124558541550665754) (lf 136352327729216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510321749) (lf 1130525565817438282) (lf 6510321749) (lf 6510321749)) (node (lf 3178785) (lf 891813893100847152) (lf 3178785) (lf 3178785))) (node (node (lf 10671579287) (lf 918820090991411228) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 9150593983432754987092) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 8781397851398063046664) (lf 131407143297191) (lf 131407143297191)) (lf 3473749))) (node (node (node (lf 40134926016521) (lf 126452897726504) (lf 40134926016521) (lf 40134926016521)) (node (lf 11068532865974057410572) (lf 819749695013699628) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 15906480269) (lf 138001058463756) (lf 15906480269) (lf 15906480269)) (node (lf 17248952497) (lf 6272586620770541846548) (lf 17248952497) (lf 17248952497))) (node (node (lf 11879456905) (lf 112159514787912) (lf 11879456905) (lf 11879456905)) (node (lf 12550856883) (lf 125356540198966) (lf 12550856883) (lf 12550856883)) (node (lf 122609976533143) (lf 1130511269750145062) (lf 122609976533143) (lf 122609976533143)) (node (lf 17248821441) (lf 8781505947684724785178) (lf 17248821441) (lf 17248821441))) (node (node (lf 32437539397651) (lf 15301640203) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244535) (lf 136347495645256) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690034719) (lf 5682263782215928414216) (lf 53332690034719) (lf 53332690034719)) (node (lf 3375405) (lf 972888582535184458) (lf 3375405) (lf 3375405))) (node (node (lf 2886000675) (lf 10469720092) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 131955757547606) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121016361) (lf 909828288926007304) (lf 8121016361) (lf 8121016361)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 56628540153895) (lf 100062672109608) (lf 56628540153895) (lf 56628540153895)) (node (lf 126457193447558) (lf 9150666049822886068324) (lf 126457193447558) (lf 126457193447558)) (node (lf 109412288176133265261609002) (lf 8191264170624869285896) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 42334217805837) (lf 11543830572) (lf 42334217805837) (lf 42334217805837)) (node (lf 11879702695) (lf 8412634126500250615852) (lf 11879702695) (lf 11879702695)) (node (lf 6107603027) (lf 1130534358286712852) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 8781541973183208931348) (lf 1728691) (lf 1728691))) (node (node (lf 10182981046450943836164) (lf 13690830859) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 101717107859607) (lf 102261695660090) (lf 101717107859607) (lf 101717107859607)) (node (lf 12691792317210438565960) (lf 1130511270421233712) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326217) (lf 7305676356389798494246) (lf 3326217) (lf 3326217))) (node (node (lf 33537319477275) (lf 16644137080) (lf 33537319477275) (lf 33537319477275)) (node (lf 860289795624386718) (lf 954875278302806092) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 17248821465) (lf 6272586614173472079880) (lf 17248821465) (lf 17248821465)) (lf 3375425))) (node (node (node (lf 1089541) (lf 774704907143184412) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 126450682888232) (lf 3288670247) (lf 3288670247)) (node (lf 50032947060803) (lf 138003608412254) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 8781343810401557757964) (lf 15906676941) (lf 15906676941))) (node (node (lf 385041) (lf 1116992772475125814) (lf 385041) (lf 385041)) (node (lf 62126769446957) (lf 8855464070661142249516) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510599237829) (lf 765696606900404250) (lf 121510599237829) (lf 121510599237829)) (node (lf 16577650871) (lf 7969885235038023893014) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777044239291965446) (lf 1117010364392734806) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953526455) (lf 8412679173491640680512) (lf 12953526455) (lf 12953526455)) (node (lf 52232909905947) (lf 1130525565012131902) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211543) (lf 7969885243834116915238) (lf 3211543) (lf 3211543))) (node (node (lf 120956816359564) (lf 100066027552796) (lf 120956816359564) (lf 120956816359564)) (node (lf 140750441873584) (lf 1080976068272013388) (lf 140750441873584) (lf 140750441873584)) (node (lf 6913024039) (lf 909801896485847048) (lf 6913024039) (lf 6913024039)) (lf 3195211))) (node (node (node (lf 1613957) (lf 10470121500) (lf 1613957) (lf 1613957)) (node (lf 783720904639398026) (lf 1035953265466703912) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12249124504285601153092) (lf 1130525561388253192) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16108085422) (lf 855785093665898508) (lf 16108085422) (lf 16108085422))) (node (node (lf 1433759) (lf 105562444988480) (lf 1433759) (lf 1433759)) (node (lf 1080969475564880044) (lf 105565330604086) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 52232641372183) (lf 138001460477984) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105595) (lf 7453250302382673575962) (lf 2105595) (lf 2105595))) (node (node (lf 14563844233) (lf 123154631311456) (lf 14563844233) (lf 14563844233)) (node (lf 105015911211163) (lf 1080976068271767624) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241820701) (lf 5534653800828964536328) (lf 6241820701) (lf 6241820701)) (node (lf 3162407) (lf 7969903263730184568880) (lf 3162407) (lf 3162407))) (node (node (lf 14966579351) (lf 1080949679992668188) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 1117009263874359380) (lf 1613893) (lf 1613893)) (node (lf 1071983720075411622) (lf 7305676339897124077576) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3359067))) (node (node (node (lf 9740205152083120300038) (lf 131950455947304) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 15906218155) (lf 837764094731173932) (lf 15906218155) (lf 15906218155)) (node (lf 6375989323) (lf 909804098395127820) (lf 6375989323) (lf 6375989323)) (node (lf 974931) (lf 8781343814799604269076) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 9328869448) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 136351656640566) (lf 12550824083) (lf 12550824083)) (node (lf 8191327264458147414166) (lf 1130525563401519142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3195139) (lf 8781623041275036631066) (lf 3195139) (lf 3195139))) (node (node (lf 50031738707987) (lf 1117019160485757030) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576148511) (lf 1035953265466703944) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025162911) (lf 7453151213295266594824) (lf 123710025162911) (lf 123710025162911)) (node (lf 3522861) (lf 8781541996272953114686) (lf 3522861) (lf 3522861))) (node (node (lf 1400995) (lf 126454307012636) (lf 1400995) (lf 1400995)) (node (lf 1026932878448541828) (lf 15301640282) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584129065) (lf 7231979435594699227144) (lf 7584129065) (lf 7584129065)) (lf 3424613))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 15235080355) (lf 837764092583575592) (lf 15235080355) (lf 15235080355)) (node (lf 47833655337027) (lf 16107044954) (lf 47833655337027) (lf 47833655337027)) (node (lf 8121098281) (lf 8781505937789120135176) (lf 8121098281) (lf 8121098281))) (node (node (lf 352267) (lf 327691) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 9150449846254446313516) (lf 3288719403) (lf 3288719403)) (node (lf 16175079629) (lf 1130485979774369812) (lf 16175079629) (lf 16175079629)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987))) (node (node (lf 10403094675) (lf 9329000520) (lf 10403094675) (lf 10403094675)) (node (lf 1499191) (lf 9150449853951027707962) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1130507971483648042) (lf 1777753) (lf 1777753)) (node (lf 3285391) (lf 101166478606368) (lf 3285391) (lf 3285391))) (node (node (lf 87421711769747) (lf 131950724382826) (lf 87421711769747) (lf 87421711769747)) (node (lf 106115691405495) (lf 1080990361923141704) (lf 106115691405495) (lf 106115691405495)) (node (lf 14967029918) (lf 6124994647185017716744) (lf 14967029918) (lf 14967029918)) (node (lf 3309873) (lf 7969903275824812474438) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 88859811120682653817520134) (lf 1080966172666970152) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 136354877866086) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742797) (lf 7305577262904345001996) (lf 7315742797) (lf 7315742797))) (node (node (lf 112710479126669) (lf 864791193341919286) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040452267) (lf 954857686116761644) (lf 16040452267) (lf 16040452267)) (node (lf 14430134467) (lf 1130500273559961622) (lf 14430134467) (lf 14430134467)) (node (lf 2023543) (lf 828753600967917590) (lf 2023543) (lf 2023543))) (node (node (lf 1286293) (lf 116557561544788) (lf 1286293) (lf 1286293)) (node (lf 135802505322647) (lf 126456320278586) (lf 135802505322647) (lf 135802505322647)) (node (lf 136904298930391) (lf 1130534360165761072) (lf 136904298930391) (lf 136904298930391)) (node (lf 3293453) (lf 882806693175001126) (lf 3293453) (lf 3293453))) (node (node (lf 85837127663781805736280084) (lf 1008892084880736284) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738221944865) (lf 112157300310092) (lf 35738221944865) (lf 35738221944865)) (node (lf 15504023779) (lf 7305604282303086018568) (lf 15504023779) (lf 15504023779)) (lf 3522881))) (node (node (node (lf 4630618117) (lf 954848892238331932) (lf 4630618117) (lf 4630618117)) (node (lf 58827831877675) (lf 13690830888) (lf 58827831877675) (lf 58827831877675)) (node (lf 99739700883462732043010058) (lf 1130488177992351752) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129856929895) (lf 6272640659568023879692) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647199) (lf 102263910105146) (lf 647199) (lf 647199)) (node (lf 91880723694654925561987088) (lf 11543593004) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 990910679573217428) (lf 1130507970409906202) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 140754200477912) (lf 891797393312579610) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 14429905047) (lf 125353386082394) (lf 14429905047) (lf 14429905047)) (node (lf 2039993) (lf 123158187999296) (lf 2039993) (lf 2039993)) (node (lf 104576584825608357357895706) (lf 1130525565414785092) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195163) (lf 7453277332776530870314) (lf 3195163) (lf 3195163))) (node (node (lf 6375612447) (lf 9150422815860589019164) (lf 6375612447) (lf 6375612447)) (node (lf 5570617411) (lf 136353133035596) (lf 5570617411) (lf 5570617411)) (node (lf 61029808365607) (lf 828753600028393480) (lf 61029808365607) (lf 61029808365607)) (lf 3375437))) (node (node (node (lf 581639) (lf 105562444922920) (lf 581639) (lf 581639)) (node (lf 33538393350187) (lf 1117019159478976552) (lf 33538393350187) (lf 33538393350187)) (node (lf 14832738507) (lf 76974068596748) (lf 14832738507) (lf 14832738507)) (node (lf 7584210993) (lf 7305793435686459179020) (lf 7584210993) (lf 7584210993))) (node (node (lf 3288473613) (lf 1008911878976176192) (lf 3288473613) (lf 3288473613)) (node (lf 3959873587) (lf 100062672257078) (lf 3959873587) (lf 3959873587)) (node (lf 122610110881943) (lf 138004682096672) (lf 122610110881943) (lf 122610110881943)) (node (lf 1941725) (lf 891813891624452122) (lf 1941725) (lf 1941725))) (node (node (lf 118759605059732) (lf 15033171979) (lf 118759605059732) (lf 118759605059732)) (node (lf 4362575931) (lf 1008922871206674504) (lf 4362575931) (lf 4362575931)) (node (lf 14832804045) (lf 828739306377019400) (lf 14832804045) (lf 14832804045)) (node (lf 3326247) (lf 999903583229689918) (lf 3326247) (lf 3326247))) (node (node (lf 53328528777233) (lf 954848888949997596) (lf 53328528777233) (lf 53328528777233)) (node (lf 55531042021381) (lf 117654858448982) (lf 55531042021381) (lf 55531042021381)) (node (lf 8121016421) (lf 7231916385199915925512) (lf 8121016421) (lf 8121016421)) (lf 3539291)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 1417349) (lf 1035922479140667432) (lf 1417349) (lf 1417349)) (node (lf 98530627489893313900199942) (lf 136354475212896) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 61030211084331) (lf 8191237149027105013768) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 1400971) (lf 864785695783780396) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 94565114118188) (lf 3154468903) (lf 3154468903)) (node (lf 16107962572) (lf 1130496974890811412) (lf 16107962572) (lf 16107962572)) (node (lf 2023635) (lf 855785094202769428) (lf 2023635) (lf 2023635))) (node (node (lf 12013723795) (lf 1138760) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 1080966172667084858) (lf 65425170161703) (lf 65425170161703)) (node (lf 53332287348809) (lf 1130522265135022122) (lf 53332287348809) (lf 53332287348809)) (node (lf 3514795) (lf 107764488110112) (lf 3514795) (lf 3514795))) (node (node (lf 711654513434574986) (lf 1117024658043895920) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105015911309487) (lf 136347495776328) (lf 105015911309487) (lf 105015911309487)) (node (lf 1585320401457348696) (lf 7231799291609604079624) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3391803))) (node (node (node (lf 1204363) (lf 3416479) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 12885426216) (lf 127005875364007) (lf 127005875364007)) (node (lf 5973286981) (lf 136355548954736) (lf 5973286981) (lf 5973286981)) (node (lf 7584194605) (lf 6125012663782550487052) (lf 7584194605) (lf 7584194605))) (node (node (lf 7526974222789667537028) (lf 963870385144250422) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1450033) (lf 1026915279752085548) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 1130512368188047382) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 828755799991205910) (lf 7986798647) (lf 7986798647))) (node (node (lf 1745045) (lf 14228217940) (lf 1745045) (lf 1745045)) (node (lf 9076653869361651925142) (lf 136351925076026) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 138003206307928) (lf 16711885013) (lf 16711885013)) (node (lf 3260687) (lf 999900283486847014) (lf 3260687) (lf 3260687))) (node (node (lf 121506572230805) (lf 7084324429206577840156) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691389105) (lf 1008918473831350348) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504007331) (lf 747672307484590088) (lf 15504007331) (lf 15504007331)) (lf 3162439))) (node (node (node (lf 1122437) (lf 1035913685262712860) (lf 1122437) (lf 1122437)) (node (lf 90067113590792198824411146) (lf 1008923970718318632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 112163810721930) (lf 1130500272620437512) (lf 112163810721930) (lf 112163810721930)) (node (lf 61030076833871) (lf 7453232280287582666764) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187975) (lf 102263910383674) (lf 1187975) (lf 1187975)) (node (lf 106114751783085) (lf 7084387493895012302902) (lf 106114751783085) (lf 106114751783085)) (node (lf 1761367) (lf 1130522264061280282) (lf 1761367) (lf 1761367)) (node (lf 140754200232120) (lf 828753601236353050) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 10134659209) (lf 136348502523994) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115739) (lf 12885770304) (lf 34638576115739) (lf 34638576115739)) (node (lf 6241869909) (lf 1130525565549002822) (lf 6241869909) (lf 6241869909)) (node (lf 3391773) (lf 8781541985277836836906) (lf 3391773) (lf 3391773))) (node (node (lf 4228112407) (lf 864776897476165660) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 1026937269984641108) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 7453232278088559411208) (lf 127008828350631) (lf 127008828350631)) (lf 3375445))) (node (node (node (lf 1630343) (lf 9328869416) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508940) (lf 1117024657037197352) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15906480325) (lf 1130496974353940492) (lf 15906480325) (lf 15906480325)) (node (lf 141303419363505) (lf 8191264172823892541452) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940489) (lf 12886040640) (lf 9731940489) (lf 9731940489)) (node (lf 1532083) (lf 117659958689846) (lf 1532083) (lf 1532083)) (node (lf 122609976631447) (lf 101166210834470) (lf 122609976631447) (lf 122609976631447)) (node (lf 17249018049) (lf 7453340374375221149722) (lf 17249018049) (lf 17249018049))) (node (node (lf 1269787) (lf 125353654567012) (lf 1269787) (lf 1269787)) (node (lf 4362575901) (lf 1117010363385823304) (lf 4362575901) (lf 4362575901)) (node (lf 1826911) (lf 7969624018563054534664) (lf 1826911) (lf 1826911)) (node (lf 3260715) (lf 972886383511928902) (lf 3260715) (lf 3260715))) (node (node (lf 87046201075363972919820304) (lf 1008892084881145884) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 125907840311491) (lf 125358687682646) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584145481) (lf 855785093397463048) (lf 7584145481) (lf 7584145481)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 1368103) (lf 837769590141796392) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 1080989262411546724) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 8191246156226359771144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 24740957921293) (lf 1080958477897957420) (lf 24740957921293) (lf 24740957921293)) (node (lf 7449468967) (lf 7822338316140471222316) (lf 7449468967) (lf 7449468967)) (node (lf 16107962512) (lf 1130514567077117972) (lf 16107962512) (lf 16107962512)) (node (lf 2056371) (lf 7453376399873705295892) (lf 2056371) (lf 2056371))) (node (node (lf 7748434236364146507923) (lf 1080976070084001868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 112162668904506) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 138001058758704) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227913) (lf 972886377069330464) (lf 3227913) (lf 3227913))) (node (node (lf 1286173) (lf 16643981319) (lf 1286173) (lf 1286173)) (node (lf 864796144299327646) (lf 16643981384) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101321433) (lf 8191029983444245594120) (lf 15101321433) (lf 15101321433)) (lf 3277119))) (node (node (node (lf 1597587) (lf 3539325) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 6040387624) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1663051) (lf 137999850315814) (lf 1663051) (lf 1663051)) (node (lf 16175177957) (lf 7305604284502109274124) (lf 16175177957) (lf 16175177957))) (node (node (lf 139275) (lf 1026920779927552054) (lf 139275) (lf 139275)) (node (lf 35737416605737) (lf 1008900881645305900) (lf 35737416605737) (lf 35737416605737)) (node (lf 102762974726248130400518164) (lf 1130534358420930582) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 8191210135125922136086) (lf 16712130743) (lf 16712130743))) (node (node (lf 10256632915856606773254) (lf 117657073172566) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12953526455) (lf 112163071557696) (lf 12953526455) (lf 12953526455)) (node (lf 52233044189211) (lf 1130512370872401982) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 7969849215037097885734) (lf 3195157) (lf 3195157))) (node (node (lf 120956816408724) (lf 6863008536317934354460) (lf 120956816408724) (lf 120956816408724)) (node (lf 1153027620231119024) (lf 9150611993433217990732) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15906676933) (lf 855758700152094728) (lf 15906676933) (lf 15906676933)) (lf 3293511))) (node (node (node (lf 13221601413) (lf 1116978478555529244) (lf 13221601413) (lf 13221601413)) (node (lf 102816082665643) (lf 131948912263208) (lf 102816082665643) (lf 102816082665643)) (node (lf 42336231399437) (lf 1130512367248523272) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507192058031) (lf 8191120057635816423436) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1433739) (lf 12482723851) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 837769593363054646) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232641470535) (lf 138000118136864) (lf 52232641470535) (lf 52232641470535)) (node (lf 1007675) (lf 6494019610548032061466) (lf 1007675) (lf 1007675))) (node (node (lf 14563860617) (lf 1138778) (lf 14563860617) (lf 14563860617)) (node (lf 94905178115550791936065562) (lf 112156226453576) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 6510321741) (lf 1130534361910591562) (lf 6510321741) (lf 6510321741)) (node (lf 3211553) (lf 909828291610361904) (lf 3211553) (lf 3211553))) (node (node (lf 12819095707) (lf 954848888547246108) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 123159530176596) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 6494019600652427411464) (lf 135805189808295) (lf 135805189808295)) (lf 3490133))) (node (node (node (lf 9740061023700435124228) (lf 126450682626059) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686315) (lf 100067101294636) (lf 11879686315) (lf 11879686315)) (node (lf 121509793800333) (lf 1130507969470382092) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153054011731837104) (lf 828747003763834900) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1187977) (lf 116553870278667) (lf 1187977) (lf 1187977)) (node (lf 12282388643) (lf 126456051843126) (lf 12282388643) (lf 12282388643)) (node (lf 135804653068439) (lf 1130512369261789222) (lf 135804653068439) (lf 135804653068439)) (node (lf 1157561459784024256) (lf 7305793443383040573466) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 50029725442067) (lf 15301959780) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356244527) (lf 737352) (lf 35738356244527) (lf 35738356244527)) (node (lf 105784551419033653416149022) (lf 6124985639985762959368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 999917876880851032) (lf 3440941) (lf 3440941))) (node (node (lf 3422871587) (lf 8486511165991677591580) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 136353804124246) (lf 125908377182341) (lf 125908377182341)) (node (lf 6912811049) (lf 972878683709308936) (lf 6912811049) (lf 6912811049)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3408249) (lf 1138821) (lf 1138821)) (node (lf 30239724199971) (lf 12214255656) (lf 30239724199971) (lf 30239724199971)) (node (lf 126458200121478) (lf 136354743648356) (lf 126458200121478) (lf 126458200121478)) (node (lf 109412288167125515646877738) (lf 8191327221019652587528) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 80999653353768227677749252) (lf 11543085067) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819243183) (lf 918828889097732140) (lf 12819243183) (lf 12819243183)) (node (lf 6107619411) (lf 1130488178931875862) (lf 6107619411) (lf 6107619411)) (node (lf 1126035161941164210) (lf 828747003898052630) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 1220755) (lf 963886877550231636) (lf 1220755) (lf 1220755)) (node (lf 105015642841255) (lf 12482986042) (lf 105015642841255) (lf 105015642841255)) (node (lf 12691900407449987498056) (lf 1130512369932877872) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178765) (lf 8781415882289246978086) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 774704900767809564) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 9150539935839179931724) (lf 1581121) (lf 1581121)) (node (lf 1153045214564942040) (lf 6493947543058389352456) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3408193))) (node (node (node (lf 872488965) (lf 819740903416971292) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 131948912115752) (lf 2751782921) (lf 2751782921)) (node (lf 58829040083011) (lf 138004682154094) (lf 58829040083011) (lf 58829040083011)) (node (lf 15906676909) (lf 101164465258508) (lf 15906676909) (lf 15906676909))) (node (node (lf 253963) (lf 12214255627) (lf 253963) (lf 253963)) (node (lf 62125695672337) (lf 9150611975841031946284) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510599237781) (lf 1130496975293464602) (lf 121510599237781) (lf 121510599237781)) (node (lf 2039929) (lf 8191246163922941165590) (lf 2039929) (lf 2039929))) (node (node (lf 84023517546408279781031942) (lf 14362402902) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 136902151184567) (lf 117660629778496) (lf 136902151184567) (lf 136902151184567)) (node (lf 52232909840411) (lf 1130534361105285182) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 7969903258232626429990) (lf 3227927) (lf 3227927))) (node (node (lf 1302559) (lf 7084387479601361141788) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 1117004865827848268) (lf 1597507) (lf 1597507)) (node (lf 7449927751) (lf 999873890375434248) (lf 7449927751) (lf 7449927751)) (lf 3244363))) (node (node (node (lf 1105927) (lf 94567328481320) (lf 1105927) (lf 1105927)) (node (lf 837765199746654346) (lf 1080989262411497512) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12249124504285601153036) (lf 1130534357481406472) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 131957436235950) (lf 882806691430170636) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 783713206245867654) (lf 918839886428602432) (lf 783713206245867654) (lf 783713206245867654)) (node (lf 1080961229026328720) (lf 918834384642572342) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 103367511432038939215151174) (lf 138001863180320) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2056429) (lf 7969759136447480545306) (lf 2056429) (lf 2056429))) (node (node (lf 14564139157) (lf 1080987063388209163) (lf 14564139157) (lf 14564139157)) (node (lf 1126004372998078634) (lf 1117004865827602504) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6241755165) (lf 5682227753418909384712) (lf 6241755165) (lf 6241755165)) (node (lf 3211559) (lf 882809992917844030) (lf 3211559) (lf 3211559))) (node (node (lf 14966841503) (lf 1116978477548503068) (lf 14966841503) (lf 14966841503)) (node (lf 46734412161093) (lf 14227947604) (lf 46734412161093) (lf 46734412161093)) (node (lf 1108012517094375590) (lf 7453250292487068925960) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3391835))) (node (node (node (lf 79174032212100) (lf 131950724382760) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879686285) (lf 837764095804915756) (lf 11879686285) (lf 11879686285)) (node (lf 7449731147) (lf 909804098797781004) (lf 7449731147) (lf 7449731147)) (node (lf 1007715) (lf 101165002129428) (lf 1007715) (lf 1007715))) (node (node (lf 1812111379) (lf 123154362794056) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 864793387868880954) (lf 1515699) (lf 1515699)) (node (lf 9076798002144061571222) (lf 1130534359494672422) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3219847) (lf 101166210138144) (lf 3219847) (lf 3219847))) (node (node (lf 85231410240267290920763402) (lf 1117019160754192486) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 96111964126363120197550110) (lf 125351439925320) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 15034212566) (lf 7969660047360073564168) (lf 15034212566) (lf 15034212566)) (node (lf 3178801) (lf 7969903271426765963326) (lf 3178801) (lf 3178801))) (node (node (lf 1466531) (lf 1116978477548781596) (lf 1466531) (lf 1466531)) (node (lf 1026937276495052932) (lf 126450951569498) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121000009) (lf 7305766411889671651336) (lf 8121000009) (lf 8121000009)) (lf 3457381))))) (node (node (node (node (node (lf 286725) (lf 3457387) (lf 286725) (lf 286725)) (node (lf 1417379) (lf 864785690750451752) (lf 1417379) (lf 1417379)) (node (lf 47834058006599) (lf 16643981402) (lf 47834058006599) (lf 47834058006599)) (node (lf 7583899689) (lf 7305793433487435923464) (lf 7583899689) (lf 7583899689))) (node (node (lf 614411) (lf 1138728) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 105564659515436) (lf 3288719399) (lf 3288719399)) (node (lf 15101173905) (lf 1130488178797658132) (lf 15101173905) (lf 15101173905)) (node (lf 111830139851395718072385586) (lf 7305658332095684329492) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12013707411) (lf 131950724382792) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680295) (lf 105565599039546) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287348821) (lf 1130511270018580522) (lf 53332287348821) (lf 53332287348821)) (node (lf 3318163) (lf 891806189405683744) (lf 3318163) (lf 3318163))) (node (node (lf 102815008792731) (lf 136348502524010) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405487) (lf 1117019159478976584) (lf 106115691405487) (lf 106115691405487)) (node (lf 1843297) (lf 6272568599774962565128) (lf 1843297) (lf 1843297)) (node (lf 3408183) (lf 8781560015069509140550) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1204359) (lf 3219847) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 12482723880) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286983) (lf 1117024657037197418) (lf 5973286983) (lf 5973286983)) (node (lf 7315742765) (lf 7969660049559096819724) (lf 7315742765) (lf 7315742765))) (node (node (lf 112710479093893) (lf 100064886849590) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226791) (lf 116559775957036) (lf 12819226791) (lf 12819226791)) (node (lf 14430134419) (lf 138001058545686) (lf 14430134419) (lf 14430134419)) (node (lf 8121147495) (lf 7010510428015306260502) (lf 8121147495) (lf 8121147495))) (node (node (lf 14295474325) (lf 1117009264881107028) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 1080966172667363386) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101272279) (lf 138001461477438) (lf 15101272279) (lf 15101272279)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 85837127663781805736280076) (lf 1080949679992406044) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1441187619047702576) (lf 1080976068271882316) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 15369789635) (lf 7453178234893030866952) (lf 15369789635) (lf 15369789635)) (lf 3547567))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 4630683653) (lf 4630683653)) (node (lf 32438747488291) (lf 1080980466318344232) (lf 32438747488291) (lf 32438747488291)) (node (lf 99740291179273090748661770) (lf 137997836353544) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129856929871) (lf 828753600296828940) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 647215) (lf 102263910252602) (lf 647215) (lf 647215)) (node (lf 91882494582086001678942224) (lf 9150666019036560490540) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 972894631594852500) (lf 1130511268944838682) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 140754200477880) (lf 972862187813208090) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 118209782145171) (lf 126453166162010) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711688377) (lf 125357211287616) (lf 16711688377) (lf 16711688377)) (node (lf 104576584816600607743361050) (lf 1130534361507938372) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3244315) (lf 909828291207708714) (lf 3244315) (lf 3244315))) (node (node (lf 2080595991) (lf 102265050841116) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 8265105231896812109908) (lf 13356277955) (lf 13356277955)) (node (lf 65428391780391) (lf 7010510420318724866056) (lf 65428391780391) (lf 65428391780391)) (lf 3440973))) (node (node (node (lf 1122439) (lf 9328721960) (lf 1122439) (lf 1122439)) (node (lf 26941055131661) (lf 15435874344) (lf 26941055131661) (lf 26941055131661)) (node (lf 15906480331) (lf 137998104789004) (lf 15906480331) (lf 15906480331)) (node (lf 1657386792662171696) (lf 7453376395475658784780) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 2214731785) (lf 105562445267008) (lf 2214731785) (lf 2214731785)) (node (lf 3691405347) (lf 1080963973643829302) (lf 3691405347) (lf 3691405347)) (node (lf 135804250415303) (lf 1130496976098770982) (lf 135804250415303) (lf 135804250415303)) (node (lf 140754267504860) (lf 972878684917268506) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 972878684649324680) (lf 15033524320) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 4094124077) (lf 1117009263874179144) (lf 4094124077) (lf 4094124077)) (node (lf 14832803997) (lf 7231754255613330292744) (lf 14832803997) (lf 14832803997)) (node (lf 3162411) (lf 891820490707484740) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293661) (lf 8265096193911231774748) (lf 53330676293661) (lf 53330676293661)) (node (lf 97926090784102505085681668) (lf 1117010363385856086) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 6913040457) (lf 7305703361494888349704) (lf 6913040457) (lf 6913040457)) (lf 3211615)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 1876141) (lf 1080958476085461032) (lf 1876141) (lf 1876141)) (node (lf 98531217785703672605851654) (lf 1035953265735155812) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 59930564976683) (lf 8781532959386884407304) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 1663115) (lf 94562832187403) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1080958476085690412) (lf 4228243499) (lf 4228243499)) (node (lf 15034056848) (lf 1130500273425743892) (lf 15034056848) (lf 15034056848)) (node (lf 2023603) (lf 972878684514615316) (lf 2023603) (lf 2023603))) (node (node (lf 14161207443) (lf 954875280248963148) (lf 14161207443) (lf 14161207443)) (node (lf 65425170161687) (lf 12482838586) (lf 65425170161687) (lf 65425170161687)) (node (lf 66526963769431) (lf 1130525563669954602) (lf 66526963769431) (lf 66526963769431)) (node (lf 3383707) (lf 108863999754272) (lf 3383707) (lf 3383707))) (node (node (lf 837756402579759242) (lf 1117024658312331376) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015911309471) (lf 868424) (lf 105015911309471) (lf 105015911309471)) (node (lf 1585320401457348640) (lf 7305586267904576503816) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3440955))) (node (node (node (lf 1335435) (lf 3441021) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 112155286896680) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 48933166948361) (lf 137998105485324) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315693645) (lf 6272586616372495335436) (lf 7315693645) (lf 7315693645))) (node (node (lf 7527046280383705464964) (lf 100064886997046) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416622125) (lf 94565114265644) (lf 35737416622125) (lf 35737416622125)) (node (lf 102762974726248130400632900) (lf 1130514567211335702) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7986667575) (lf 891813891356016662) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 1008923973335646294) (lf 10537312389) (lf 10537312389)) (node (lf 9076626847213796245654) (lf 1116998268757803072) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16711950553) (lf 138003608961118) (lf 16711950553) (lf 16711950553)) (node (lf 3293455) (lf 1071957877524906022) (lf 3293455) (lf 3293455))) (node (node (lf 121506572230797) (lf 774704902646890524) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744825) (lf 9150593979034708475980) (lf 141300197744825) (lf 141300197744825)) (node (lf 1876069) (lf 765686706262507528) (lf 1876069) (lf 1876069)) (lf 3211591))) (node (node (node (lf 13221568645) (lf 85771235967004) (lf 13221568645) (lf 13221568645)) (node (lf 90068884478223274941366282) (lf 117654858416168) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13691871370) (lf 138001058430984) (lf 13691871370) (lf 13691871370)) (node (lf 110620845065368920025317422) (lf 6494019602851450667020) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302673) (lf 1080966174479351866) (lf 1302673) (lf 1302673)) (node (lf 132503030849709) (lf 837769591081353270) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232775721031) (lf 1130525562596212762) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056315) (lf 7010510430214329516058) (lf 2056315) (lf 2056315))) (node (node (lf 12416376981) (lf 136348770959450) (lf 12416376981) (lf 12416376981)) (node (lf 34638576050203) (lf 9150666030031676768320) (lf 34638576050203) (lf 34638576050203)) (node (lf 6241869901) (lf 1130534361642156102) (lf 6241869901) (lf 6241869901)) (node (lf 3490077) (lf 855785096081817648) (lf 3490077) (lf 3490077))) (node (node (lf 6375596055) (lf 9150449837458353291292) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 1117009263874228308) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 7969741112153366380552) (lf 135805726941383) (lf 135805726941383)) (lf 3391829))) (node (node (node (lf 1122313) (lf 125353386082344) (lf 1122313) (lf 1122313)) (node (lf 11068532865974057410602) (lf 16107044904) (lf 11068532865974057410602) (lf 11068532865974057410602)) (node (lf 13758931085) (lf 792710508083281932) (lf 13758931085) (lf 13758931085)) (node (lf 16175194289) (lf 8781559983183671934988) (lf 16175194289) (lf 16175194289))) (node (node (lf 11879456909) (lf 112159246352456) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 12214550582) (lf 1466531) (lf 1466531)) (node (lf 118211661586583) (lf 138001058676774) (lf 118211661586583) (lf 118211661586583)) (node (lf 17248952545) (lf 7969849208440028119066) (lf 17248952545) (lf 17248952545))) (node (node (lf 32437673631771) (lf 1080989264223535204) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094009373) (lf 14362001480) (lf 4094009373) (lf 4094009373)) (node (lf 53332690034775) (lf 8190984947447971807240) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309867) (lf 999907981276201030) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516225552) (lf 85769021243420) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125908377182403) (lf 126458199326806) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584145449) (lf 882806691161735176) (lf 7584145449) (lf 7584145449)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 30239321546787) (lf 100060390408232) (lf 30239321546787) (lf 30239321546787)) (node (lf 127008023044291) (lf 1117018059967381604) (lf 127008023044291) (lf 127008023044291)) (node (lf 58830516477995) (lf 8781541966586139164680) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 42333143965709) (lf 1116987274916986924) (lf 42333143965709) (lf 42333143965709)) (node (lf 7449600047) (lf 918828888023990316) (lf 7449600047) (lf 7449600047)) (node (lf 1728595) (lf 1130522263658627092) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 7969885233938512265236) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 1117004867103031372) (lf 1220629) (lf 1220629)) (node (lf 105015777091751) (lf 116560715481146) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 855780694075883568) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 828755801064947750) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236565) (lf 16644104312) (lf 18143888236565) (lf 18143888236565)) (node (lf 864796144299262110) (lf 954875277229064268) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 17248821471) (lf 693629111553441800) (lf 17248821471) (lf 17248821471)) (lf 3309887))) (node (node (node (lf 1597603) (lf 3383707) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 123151745351720) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 50033081294923) (lf 138000118751274) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175177933) (lf 7453178237092054122508) (lf 16175177933) (lf 16175177933))) (node (node (lf 139271) (lf 100064887128118) (lf 139271) (lf 139271)) (node (lf 26941055115281) (lf 123156845821996) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510330785941) (lf 137999044313114) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 7305793441184017317910) (lf 16577781975) (lf 16577781975))) (node (node (lf 10256777031044682629126) (lf 1080981567373705302) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1515703) (lf 116561118134336) (lf 1515703) (lf 1515703)) (node (lf 51133398212635) (lf 1130514569895690302) (lf 51133398212635) (lf 51133398212635)) (node (lf 3227925) (lf 7305793449980110340134) (lf 3227925) (lf 3227925))) (node (node (lf 120956816408716) (lf 819740898920677404) (lf 120956816408716) (lf 120956816408716)) (node (lf 140750441922744) (lf 125358016593996) (lf 140750441922744) (lf 140750441922744)) (node (lf 129757741859012) (lf 882780298318970888) (lf 129757741859012) (lf 129757741859012)) (lf 3342663))) (node (node (node (lf 1220741) (lf 1116978478823964700) (lf 1220741) (lf 1220741)) (node (lf 102815948431523) (lf 737320) (lf 102815948431523) (lf 102815948431523)) (node (lf 51132458688525) (lf 1130514566271811592) (lf 51132458688525) (lf 51132458688525)) (node (lf 16108085478) (lf 828759097855049740) (lf 16108085478) (lf 16108085478))) (node (node (lf 1302663) (lf 12483387450) (lf 1302663) (lf 1302663)) (node (lf 132504104607889) (lf 102266795671606) (lf 132504104607889) (lf 132504104607889)) (node (lf 47834326425623) (lf 138000520839200) (lf 47834326425623) (lf 47834326425623)) (node (lf 2056379) (lf 828755800259641370) (lf 2056379) (lf 2056379))) (node (node (lf 14564139159) (lf 1026943869403299936) (lf 14564139159) (lf 14564139159)) (node (lf 105015911276715) (lf 1008918473160097864) (lf 105015911276715) (lf 105015911276715)) (node (lf 6510321693) (lf 1130534362850115672) (lf 6510321693) (lf 6510321693)) (node (lf 3244321) (lf 972878686393663536) (lf 3244321) (lf 3244321))) (node (node (lf 14966579355) (lf 85767947354140) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 9150611997831264501844) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365720846534) (lf 828755799051681800) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3359063))) (node (node (node (lf 9740205138888510980100) (lf 126453166161960) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390292621) (lf 7084387488397454164012) (lf 97318390292621) (lf 97318390292621)) (node (lf 8707854107422429315212) (lf 1130511268005314572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958563) (lf 7010456383720266088468) (lf 958563) (lf 958563))) (node (node (lf 1450129) (lf 116557561364552) (lf 1450129) (lf 1450129)) (node (lf 12282388627) (lf 12214681654) (lf 12282388627) (lf 12282388627)) (node (lf 135804116066455) (lf 1130514568285077542) (lf 135804116066455) (lf 135804116066455)) (node (lf 3162371) (lf 7969885237237047148570) (lf 3162371) (lf 3162371))) (node (node (lf 50031738724379) (lf 126453166194790) (lf 50031738724379) (lf 50031738724379)) (node (lf 35738356211759) (lf 1117015860944044104) (lf 35738356211759) (lf 35738356211759)) (node (lf 12913153249393756454942) (lf 7231790284410349322248) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3457325) (lf 7305793463174249873470) (lf 3457325) (lf 3457325))) (node (node (lf 6644097059) (lf 123155772080156) (lf 6644097059) (lf 6644097059)) (node (lf 1026937276964839618) (lf 1117015860944044122) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 8121098341) (lf 999900281473581064) (lf 8121098341) (lf 8121098341)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3424633) (lf 1204357) (lf 1204357)) (node (lf 56628540137507) (lf 102259413696552) (lf 56628540137507) (lf 56628540137507)) (node (lf 1035945575395639430) (lf 15435907174) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941613) (lf 8781650052977196253192) (lf 1941613) (lf 1941613))) (node (node (lf 81000833945388945089052676) (lf 11543863340) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040468655) (lf 8855355984270085161004) (lf 16040468655) (lf 16040468655)) (node (lf 14430150867) (lf 137998775877654) (lf 14430150867) (lf 14430150867)) (node (lf 991349) (lf 7010456384819777716246) (lf 991349) (lf 991349))) (node (node (lf 14295408787) (lf 116557561413716) (lf 14295408787) (lf 14295408787)) (node (lf 105015642841239) (lf 123157785346106) (lf 105015642841239) (lf 105015642841239)) (node (lf 123709622509781) (lf 1130514568956166192) (lf 123709622509781) (lf 123709622509781)) (node (lf 3195149) (lf 828759099599880230) (lf 3195149) (lf 3195149))) (node (node (lf 33537051025421) (lf 837755296490520604) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356260913) (lf 116561923440716) (lf 35738356260913) (lf 35738356260913)) (node (lf 1859683) (lf 828747002958528520) (lf 1859683) (lf 1859683)) (lf 3440961))) (node (node (node (lf 1409359877) (lf 864776894657298439) (lf 1409359877) (lf 1409359877)) (node (lf 3288670217) (lf 136347495497768) (lf 3288670217) (lf 3288670217)) (node (lf 58829979623499) (lf 1130480481410842632) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906480301) (lf 855760899175350284) (lf 15906480301) (lf 15906480301))) (node (node (lf 385035) (lf 12214951990) (lf 385035) (lf 385035)) (node (lf 35737416572945) (lf 125355869110316) (lf 35737416572945) (lf 35737416572945)) (node (lf 119311307415701) (lf 1130500273828397082) (lf 119311307415701) (lf 119311307415701)) (node (lf 1693419988264583256) (lf 765696601867157530) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12282159251) (lf 14362001419) (lf 12282159251) (lf 12282159251)) (node (lf 16711622839) (lf 1026926274868363328) (lf 16711622839) (lf 16711622839)) (node (lf 50033349713947) (lf 1130512371275055172) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 8781559997477323096102) (lf 3277079) (lf 3277079))) (node (node (lf 2214846491) (lf 837755297430192156) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 13691076684) (lf 4765294659) (lf 4765294659)) (node (lf 7449927719) (lf 1071931485487104008) (lf 7449927719) (lf 7449927719)) (lf 3260747))) (node (node (node (lf 73735) (lf 100064886702120) (lf 73735) (lf 73735)) (node (lf 837764100167843978) (lf 1117018059967332392) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 100344827939107644646129676) (lf 1130484879725854732) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040902830) (lf 891813890684928012) (lf 16040902830) (lf 16040902830))) (node (node (lf 1187857) (lf 954868683447631936) (lf 1187857) (lf 1187857)) (node (lf 8855301943827497320592) (lf 963870381587365942) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 119311441748167) (lf 138001997414432) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056413) (lf 828759098794573850) (lf 2056413) (lf 2056413))) (node (node (lf 14564139145) (lf 1117015861950873696) (lf 14564139145) (lf 14564139145)) (node (lf 1126004372998078618) (lf 13690830920) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15101305045) (lf 630578716770140168) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 891817192172601406) (lf 3227943) (lf 3227943))) (node (node (lf 999903581552459926) (lf 10469572636) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55530505183301) (lf 9150666041026793046100) (lf 55530505183301) (lf 55530505183301)) (node (lf 1108016365720617126) (lf 8191120055436793167880) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3440987))) (node (node (node (lf 1138699) (lf 136348502523944) (lf 1138699) (lf 1138699)) (node (lf 15906218125) (lf 9150422824656682041388) (lf 15906218125) (lf 15906218125)) (node (lf 6375989319) (lf 1130514566540247052) (lf 6375989319) (lf 6375989319)) (node (lf 1007699) (lf 855765297221861396) (lf 1007699) (lf 1007699))) (node (node (lf 1812127763) (lf 123154631229512) (lf 1812127763) (lf 1812127763)) (node (lf 1466517) (lf 7527136375461634375738) (lf 1466517) (lf 1466517)) (node (lf 9076770979996205891734) (lf 1130500274902138922) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227907) (lf 891803990382395424) (lf 3227907) (lf 3227907))) (node (node (lf 85232590831888008332066826) (lf 15436144742) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11732417495893935505438) (lf 1080989262411497544) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123160269340830) (lf 8191020976244990836744) (lf 123160269340830) (lf 123160269340830)) (node (lf 3211569) (lf 7453376426261984362564) (lf 3211569) (lf 3211569))) (node (node (lf 1859747) (lf 10469851164) (lf 1859747) (lf 1859747)) (node (lf 8412670172895966150788) (lf 15435874394) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8120999977) (lf 7453340364479616499720) (lf 8120999977) (lf 8120999977)) (lf 3506533))))) (node (node (node (node (node (lf 548869) (lf 3506539) (lf 548869) (lf 548869)) (node (lf 15369347235) (lf 94562832187432) (lf 15369347235) (lf 15369347235)) (node (lf 56630151028807) (lf 125359358771296) (lf 56630151028807) (lf 56630151028807)) (node (lf 8120770601) (lf 7453367386077380771848) (lf 8120770601) (lf 8120770601))) (node (node (lf 1155211) (lf 819749699509993516) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 918828887084433452) (lf 4228259887) (lf 4228259887)) (node (lf 16174915729) (lf 137998641659924) (lf 16174915729) (lf 16174915729)) (node (lf 2056439) (lf 6494019607249497178132) (lf 2056439) (lf 2056439))) (node (node (lf 14161191059) (lf 136348770959432) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680279) (lf 102260621770810) (lf 34638307680279) (lf 34638307680279)) (node (lf 48934106603593) (lf 1130512369530224682) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 891809487940616224) (lf 3449251) (lf 3449251))) (node (node (lf 102814874558611) (lf 136348770959466) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405471) (lf 15435874376) (lf 106115691405471) (lf 106115691405471)) (node (lf 53332690051105) (lf 828744803935240200) (lf 53332690051105) (lf 53332690051105)) (node (lf 3424567) (lf 8191327255104513048646) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1335431) (lf 3375485) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 105559156588584) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 16107044970) (lf 48933166964745) (lf 48933166964745)) (node (lf 7584194661) (lf 7305586270103599759372) (lf 7584194661) (lf 7584194661))) (node (node (lf 112711552966797) (lf 918834388870463542) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452263) (lf 8412679162496524402732) (lf 16040452263) (lf 16040452263)) (node (lf 963886882651390098) (lf 1130507970141470742) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 8121147479) (lf 7305658333195195957270) (lf 8121147479) (lf 8121147479))) (node (node (lf 1220741) (lf 1117009265149542484) (lf 1220741) (lf 1220741)) (node (lf 7010591510958326464662) (lf 12483117114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16711885015) (lf 138001998348358) (lf 16711885015) (lf 16711885015)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535))) (node (node (lf 85837127663780156267462668) (lf 10469310492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1441187619047702560) (lf 1117004865827717196) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15369789603) (lf 8191047997842755108872) (lf 15369789603) (lf 15369789603)) (lf 3178821))) (node (node (node (lf 9463472261) (lf 85770967400476) (lf 9463472261) (lf 9463472261)) (node (lf 58827831894059) (lf 1117009263874179112) (lf 58827831894059) (lf 58827831894059)) (node (lf 99740291233317385855918090) (lf 1130494775062216712) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 62129856929839) (lf 7010510422517748121612) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 81605370723245044590002182) (lf 102261695397895) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494649641645491191824) (lf 131952938975276) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 990909030104334484) (lf 1130512368456482842) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153058410315055288) (lf 1071941381091754010) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 118209782210711) (lf 7114276871) (lf 118209782210711) (lf 118209782210711)) (node (lf 1531963) (lf 126456722931776) (lf 1531963) (lf 1531963)) (node (lf 1810525) (lf 1130514570432561222) (lf 1810525) (lf 1810525)) (node (lf 3277083) (lf 972878685991010346) (lf 3277083) (lf 3277083))) (node (node (lf 4228112411) (lf 864776895194464284) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 9150548947436481200212) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 7231871349203642138632) (lf 61029808136231) (lf 61029808136231)) (lf 3457357))) (node (node (node (lf 1237127) (lf 117656804573224) (lf 1237127) (lf 1237127)) (node (lf 59926672416811) (lf 131948912394280) (lf 59926672416811) (lf 59926672416811)) (node (lf 13758980237) (lf 1130494775330652172) (lf 13758980237) (lf 13758980237)) (node (lf 16175194349) (lf 7969885229540465754124) (lf 16175194349) (lf 16175194349))) (node (node (lf 3288473609) (lf 1116998270033264704) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 12214403126) (lf 3691405331) (lf 3691405331)) (node (lf 119311441649815) (lf 1130500274633703462) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249018097) (lf 999900282681540634) (lf 17249018097) (lf 17249018097))) (node (node (lf 118759605059720) (lf 1035953267681312868) (lf 118759605059720) (lf 118759605059720)) (node (lf 4094124061) (lf 14227767368) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 7305541231908302716936) (lf 14832738461) (lf 14832738461)) (node (lf 3195179) (lf 972885284000301124) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976808796176) (lf 9150539909450900865052) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 97926681079912863791333380) (lf 14362034262) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6913040425) (lf 7453277314084833198088) (lf 6913040425) (lf 6913040425)) (lf 3277151)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 1876101) (lf 1116987273641295912) (lf 1876101) (lf 1876101)) (node (lf 98531217821732469624815622) (lf 8855473108646722584676) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076801099) (lf 7453376393276635529224) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1155085) (lf 94567328710700) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1116987273641525292) (lf 7449468971) (lf 7449468971)) (node (lf 16107798672) (lf 138001058529300) (lf 16107798672) (lf 16107798672)) (node (lf 2056419) (lf 7305793440084505690132) (lf 2056419) (lf 2056419))) (node (node (lf 12013756563) (lf 1026932874287022156) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578662) (lf 918836584605384762) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426882121) (lf 1130534359763107882) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178761) (lf 891817184522125344) (lf 3178761) (lf 3178761))) (node (node (lf 837755303000948874) (lf 16107044875) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 7084410014100092207262) (lf 1117024657037197384) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1585320401323098144) (lf 7453160220494521352200) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3522875))) (node (node (node (lf 1597579) (lf 3473789) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 116553870278696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 4899512329) (lf 137998776573974) (lf 4899512329) (lf 4899512329)) (node (lf 7315693613) (lf 828747003226963980) (lf 7315693613) (lf 7315693613))) (node (node (lf 7527046286980976582794) (lf 1008906378532012043) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 35737416622121) (lf 1116987273641672748) (lf 35737416622121) (lf 35737416622121)) (node (lf 102762974726248130400632852) (lf 1130522263792844822) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130791) (lf 972878684648833046) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 1026938372113596502) (lf 14295474325) (lf 14295474325)) (node (lf 9076653869361651826838) (lf 12885491776) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1117015867454570708) (lf 138004682702958) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3326223) (lf 7305766428382346068006) (lf 3326223) (lf 3326223))) (node (node (lf 121506572181645) (lf 8855211860285916020764) (lf 121506572181645) (lf 121506572181645)) (node (lf 141300197695665) (lf 123158993305676) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382426180) (lf 792708304429383688) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3227975))) (node (node (node (lf 10000375941) (lf 1080949679992307723) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267570048622602) (lf 1117010363385823272) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 13624688778) (lf 1130507969201946632) (lf 13624688778) (lf 13624688778)) (node (lf 13503521126143666798638) (lf 828755799320117260) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1433745) (lf 1116994971498381370) (lf 1433745) (lf 1433745)) (node (lf 132504104607919) (lf 837769592289312822) (lf 132504104607919) (lf 132504104607919)) (node (lf 52232775720983) (lf 1130534358689366042) (lf 52232775720983) (lf 52232775720983)) (node (lf 1007723) (lf 7305658335394219212826) (lf 1007723) (lf 1007723))) (node (node (lf 14563860629) (lf 1106010) (lf 14563860629) (lf 14563860629)) (node (lf 94905178124558541550665770) (lf 131954281152576) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6241869853) (lf 1130522267282505802) (lf 6241869853) (lf 6241869853)) (node (lf 3522845) (lf 882806693846089776) (lf 3522845) (lf 3522845))) (node (node (lf 6375858207) (lf 105563585773596) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 14227816532) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 8191102041038283653128) (lf 135805726941351) (lf 135805726941351)) (lf 3424597))) (node (node (node (lf 40134925950981) (lf 125353654517800) (lf 40134925950981) (lf 40134925950981)) (node (lf 90673421238059478307651596) (lf 16643981352) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14832738445) (lf 1130500272888872972) (lf 14832738445) (lf 14832738445)) (node (lf 16175177905) (lf 7305586274501646270484) (lf 16175177905) (lf 16175177905))) (node (node (lf 1187981) (lf 112155286896651) (lf 1187981) (lf 1187981)) (node (lf 1466515) (lf 123157516910646) (lf 1466515) (lf 1466515)) (node (lf 135804653068487) (lf 1130507971215212582) (lf 135804653068487) (lf 135804653068487)) (node (lf 17248952513) (lf 8191210137324945391642) (lf 17248952513) (lf 17248952513))) (node (node (lf 50029859676187) (lf 1117018061242564708) (lf 50029859676187) (lf 50029859676187)) (node (lf 1564735) (lf 123151745499208) (lf 1564735) (lf 1564735)) (node (lf 53332690034767) (lf 5534689829625983565832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326251) (lf 1071965575314260038) (lf 3326251) (lf 3326251))) (node (node (lf 1335331) (lf 1116978477548650524) (lf 1335331) (lf 1335331)) (node (lf 125908377247941) (lf 1117010363385987158) (lf 125908377247941) (lf 125908377247941)) (node (lf 8121016393) (lf 891813890416492552) (lf 8121016393) (lf 8121016393)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 100061598367784) (lf 30239724216359) (lf 30239724216359)) (node (lf 117661100425350) (lf 15301689444) (lf 117661100425350) (lf 117661100425350)) (node (lf 109412288176133265261609034) (lf 7969903241739952013320) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 42334217707533) (lf 11543085063) (lf 42334217707533) (lf 42334217707533)) (node (lf 11879702699) (lf 8265060173910305767468) (lf 11879702699) (lf 11879702699)) (node (lf 5839167571) (lf 1130525562193559572) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 8191246162823429537812) (lf 1859763) (lf 1859763))) (node (node (lf 1243008891726479364) (lf 13691314252) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 105015777091735) (lf 117660227125306) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769417) (lf 1130507971886301232) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293449) (lf 7010528451209908797478) (lf 3293449) (lf 3293449))) (node (node (lf 18143888236557) (lf 16643981323) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144030826654) (lf 8265096220299510841420) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305049) (lf 6125012661583527231496) (lf 15101305049) (lf 15101305049)) (lf 3350935))) (node (node (node (lf 7158066364012550996100) (lf 85771235426332) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 125351037042728) (lf 26940786663433) (lf 26940786663433)) (node (lf 58829174317131) (lf 138002266234954) (lf 58829174317131) (lf 58829174317131)) (node (lf 16175177901) (lf 7969687071156861091852) (lf 16175177901) (lf 16175177901))) (node (node (lf 253969) (lf 1080963975456096310) (lf 253969) (lf 253969)) (node (lf 62125695672361) (lf 1026915280154820652) (lf 62125695672361) (lf 62125695672361)) (node (lf 117112149942421) (lf 1130494776270176282) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577781943) (lf 7969876227838769135638) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256777044238822162438) (lf 1080981567642140758) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 16711622839) (lf 8265105220901695832128) (lf 16711622839) (lf 16711622839)) (node (lf 52232909905995) (lf 1130522266477199422) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 7453376409769309945894) (lf 3162391) (lf 3162391))) (node (node (lf 990878240020267148) (lf 8264961085922410414108) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 140750441922736) (lf 126457528238156) (lf 140750441922736) (lf 140750441922736)) (node (lf 1892455) (lf 891787497707929608) (lf 1892455) (lf 1892455)) (lf 3162443))) (node (node (node (lf 13221666949) (lf 10469212171) (lf 13221666949) (lf 13221666949)) (node (lf 6862972516324592599178) (lf 15033172008) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 59928551710733) (lf 1130522262853320712) (lf 59928551710733) (lf 59928551710733)) (node (lf 131957436235950) (lf 7305703363693911605260) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1433735) (lf 105557948629003) (lf 1433735) (lf 1433735)) (node (lf 864788446912544912) (lf 864791188845625398) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 65427317907527) (lf 16845832224) (lf 65427317907527) (lf 65427317907527)) (node (lf 14020074998952721350716) (lf 7010528444612839030810) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 12416360585) (lf 1035951068658057312) (lf 12416360585) (lf 12416360585)) (node (lf 105015911276699) (lf 112157300195400) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241820749) (lf 1130534363252768862) (lf 6241820749) (lf 6241820749)) (node (lf 3277089) (lf 7969849220534656024624) (lf 3277089) (lf 3277089))) (node (node (lf 12819095703) (lf 1008892084880998428) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 125358553464916) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1108016365720846502) (lf 7231889363602151653384) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3277145))) (node (node (node (lf 79791760605864921497911300) (lf 9329000488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234445) (lf 837764093523214380) (lf 11611234445) (lf 11611234445)) (node (lf 5302214727) (lf 1130512367516958732) (lf 5302214727) (lf 5302214727)) (node (lf 958547) (lf 7969687075554907602964) (lf 958547) (lf 958547))) (node (node (lf 1204243) (lf 117656804573256) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 131953610063926) (lf 12550824099) (lf 12550824099)) (node (lf 9076798002144061571270) (lf 1130522264866586662) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3187075) (lf 7969903251635556663322) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 1080990363735162982) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576148527) (lf 15033172040) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 7305577260705321746440) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3506477) (lf 7969885257028256448574) (lf 3506477) (lf 3506477))) (node (node (lf 1368227) (lf 1035913683316555804) (lf 1368227) (lf 1368227)) (node (lf 954875284410613892) (lf 15033172058) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7584129097) (lf 1071957875511640072) (lf 7584129097) (lf 7584129097)) (lf 3375461)))) (node (node (node (node (lf 1335429) (lf 3449251) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 102260621656104) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964805) (lf 9150666050922397696102) (lf 48933166964805) (lf 48933166964805)) (node (lf 7584194667) (lf 828743704692031500) (lf 7584194667) (lf 7584194667))) (node (node (lf 81000834017446539126980612) (lf 837769590141796359) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11745452199) (lf 9150503889449974857772) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 1130494776001740822) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 8191048005539336503318) (lf 958565) (lf 958565))) (node (node (lf 10537312403) (lf 1026937272333533268) (lf 10537312403) (lf 10537312403)) (node (lf 100617327796375) (lf 125356808634426) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762043093) (lf 1130522265537675312) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244301) (lf 7305703377987562766374) (lf 3244301) (lf 3244301))) (node (node (lf 18143888187405) (lf 85766739132444) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356260897) (lf 9150548943038434689100) (lf 35738356260897) (lf 35738356260897)) (node (lf 7181475939) (lf 7010456377123196321800) (lf 7181475939) (lf 7181475939)) (lf 3473729))) (node (node (node (lf 4630585349) (lf 864776899690758172) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 589864) (lf 1400875) (lf 1400875)) (node (lf 58829979639883) (lf 1130484879457419272) (lf 58829979639883) (lf 58829979639883)) (node (lf 1080994217999302828) (lf 891789696731185164) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647179) (lf 864793387331960839) (lf 647179) (lf 647179)) (node (lf 62126769446953) (lf 1080958476085968940) (lf 62126769446953) (lf 62126769446953)) (node (lf 121510330671253) (lf 101165405478938) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956299993) (lf 101165404782618) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 14429642899) (lf 14362435670) (lf 14429642899) (lf 14429642899)) (node (lf 1581241) (lf 1116998268757950528) (lf 1581241) (lf 1581241)) (node (lf 104576584825608357357961290) (lf 1130514570298343492) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3293463) (lf 828759099868315690) (lf 3293463) (lf 3293463))) (node (node (lf 2214846487) (lf 837755298638151708) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 9150666036628746534988) (lf 5033730115) (lf 5033730115)) (node (lf 7986798631) (lf 6272640657369000624136) (lf 7986798631) (lf 7986798631)) (lf 3293515))) (node (node (node (lf 188423) (lf 102263641554984) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 15301640232) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12249124504285601103884) (lf 1130485979237498892) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 1974385) (lf 972878683977744396) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 963875882433953856) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564880016) (lf 100061598515254) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 122610110881991) (lf 138002265882656) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105581) (lf 855785094605422618) (lf 2105581) (lf 2105581))) (node (node (lf 101165137297544) (lf 1117015862219309152) (lf 101165137297544) (lf 101165137297544)) (node (lf 1126004372998013082) (lf 963886874261880904) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101305037) (lf 6124949611188743929864) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 909831590682116158) (lf 3260711) (lf 3260711))) (node (node (lf 53328528793629) (lf 9150503880653881835548) (lf 53328528793629) (lf 53328528793629)) (node (lf 55531042054213) (lf 131955623329876) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076870067985174806694) (lf 828759097586614280) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3473755))) (node (node (node (lf 106507) (lf 136348770959400) (lf 106507) (lf 106507)) (node (lf 1062946280693907596) (lf 102266124582956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7449731143) (lf 1130525561656688652) (lf 7449731143) (lf 7449731143)) (node (lf 811091) (lf 972858889278324756) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 125353386082376) (lf 5570256915) (lf 5570256915)) (node (lf 1515669) (lf 864793389076840506) (lf 1515669) (lf 1515669)) (node (lf 9076798002144061472918) (lf 101166479220778) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3252619) (lf 909818389160312864) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897477251082) (lf 15435874315) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 11732417495893667069982) (lf 1117018059967332424) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15034212510) (lf 5682272789415183171592) (lf 15034212510) (lf 15034212510)) (node (lf 3244337) (lf 7969885260326791331908) (lf 3244337) (lf 3244337))) (node (node (lf 11476983971) (lf 136349911810076) (lf 11476983971) (lf 11476983971)) (node (lf 1026937276964839556) (lf 136347495776346) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 6778593321) (lf 7969849198544423469064) (lf 6778593321) (lf 6778593321)) (lf 3539301))))))
set_option maxRecDepth 524288 in
private def p34998 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x132c1c8839b03da16142bd8cf909b215b46798c011fb643fe3098cf4a0db1b5483650fd88f611fc87dccf51fb633ca87cc05f018e426c09d50f381ee03f487950f7899613642c18cf8a1eb20d43c450f3a07632da878c08d1fb611342338c76a1df03a40738c44a1db06fc0e28cb4a1d700f403950e999ea171c6a350a1a142027a873c8250e3940c681882c4a1cb411463350e3860640da7d3ccb71992171c7ed8cc6902b1a1436b8fa71029438663b90af18fd437e07790dd80a202a286ad0d121a91d6e041806103e242fc126875b21b720943b35099a1321d727ebccf518aa42fc0738fd6a1b306f40cb80c7013a435e39288230e35435604380470151434e36a8b22a1a31b740a581b2a19f1b740238049036d433623d847f1a8d1c163ac87610dee1c1438787b32125432e37f90c98e52031a863c0c70e4a1ca437b86ff0e1e1ebc849d09300ed431640c87aea18701840318cf2a18307bc12f50bf83e2088285ecd1b2177171c1e08412a08b021c82250b98db21b543498687065a0ee41c850b78782136420950b5a01e0a84859c03104bd42c6150825ea15f13c42c150ad88f611fc855cd1d1fb6346a854c613078214ec2245035811240d2843cfdb1a954206840906f207e42148438d00a14f1cec099508981ee03f481d8cbaa10f412484282a50db21b54041908707720e441ca8303064206ec0ed81d32111299e6638fdb1991288e53382431445429603980030265428e0258fbea12b425406350a18e3a20943be50879a2642161528069062a406a840c2a500d207dc84382a520921b6436a90850376076c0eb81d307720e441819080a13f426c06347038e06031a84ec8190e7542060439081211e344c844c289194a335c660805f01fa03a4099908921371cec84cc8190e511c0e381872aa12f08f46265085854a4214043806901b5425639682c70e0a1e0a849c007081942463098caca11f02040418cbaa11b208c39b505780be415a816c073018e40b4387508b89b204ea844cca51a5a017c24080c6a10f0c54116474790161d1a842c6d90daa033480a50838daa090c51250818daa07fc12f507f8736079a83ec6d5075641ee18a8390a0e70c0c1cd90728e071c0c39e8132a0f30a1403086d5018e40cc394839b0dfe0e443ae8303043d41de1cd8303072141d60e28132a0e70b0c7ea821ea0e320943a1506f8db61b5413f906d81160a84835c1f904bd41a641187aaa0cf209439350658ea207a237dc0fd00be1bea80bc6d90daa405a831c1e7018e40b43a850618daa417e044818ca05740ac0cb80871901417636c86d507220e6414d83b8a0471a4c343806700d20cb4811505b819a0b5a82cc6f70e1e01ca82bc0fd018e1bee39287270e521bdc37d86ff0ea21d0c39d81e902fa15b409a503b83a6403a203c23701d240ec03081e70ea21d5437b86ff0e4a1d6438980c7044201e403985b7080e00fc6a68fb71a89415639e880b0ebd414e09980730e6e4146411870ea09f0cfc1c8504d8ea6412e4128732a093412419f8d2ea0931b541c883351a5d411e2288442a07f1b54045903ea08b119c22650438e0a1d82401c82b100541063b080c70e0a1cb281ac6d5206940fe150825aa07b1c7c37f8735022d40ee0dd86d5037a06fc6678cb32073022481a503783e2087a81ac109032140ce1619031818e40be3bd902d90461c92815c193032a065c64c8c812053013c054502788fa11e4812cd4d1fb6354a811c6d501aa035c1cc5021819a407e0678398a03b01a4152901b83ee08b280cc3370d89204603482a503ee08ba384c7091021405e06780f1202b0ee41ca5013809a3ed2808c0eb00f5403e36a8393811206421c8c39301b20e42806c5630981080e28f86c684030804101869a8e171c2c410500b82860cb2804c2e90601401e37386c2a00b3f3401b470d8e1a1e62801c49d0a3e3fd2800c12305d63ffe1a183009ffb162c3e6882b0fd93fee09281b29ff312742908ff78aca3fd609284c29fe30cfc7f84ff385d63fc609583008d7b1a7435e47d98d62149c375834186821b1a3e7c81f0f9d1d263ec88350e913fbe3e58fed906a1f62383c7070f0e0c423eac8350fa93fae16a82cf01b53fa615082569fcf0a7c12c4fe58b6a1b8c2604fe3803a00cc1fb41fb83f607e41b04fe186ba0d847efc08b03f20a8412c4fdd879a112a7edc08d079a113a7ecc6e90d953f5e1628fd58eb2208c3bd43618daa0d827e9c06b08321ad420b4fd18f623f3e405873c9f9b07ec0fe869a9f9701ac20b4fc98dd61b2a7e3c3c907960bf434d4fc58c7a1b927e1c6d5164d3f0603280f100f53efe032807a89ff046c10280368897023422544f989fe1a2c27c45958b2a16443724fbd819a15fa7ddcc550a7631627dcc4fb09f21ad47db4fb3811a0f1c7d94fb780d60f1420c4fb580ca03cc03d4fb388c2112a7d8c4a3094a3eb27d7c6d7074a20a4415879a9f5b083c10480369f57159c3724fa98a7e1b5c3ec8fa7906a209a7d2c26d1f471b5c3ba8813105d3e8631e8f9f8abe1b927cec6990d1607440e9832a9f371b442a6843d0a893e66374833d1f2f14b43634f958222062a7c9c69d0d521af27c8c49f094200da7c7cf8f0c4a299a7c7c20d1419191e3228647018d3e3636982e306e20d8c1a74f8b8a921b442b6849b0a7d3e2615c862b04d9) (ReplayFast.packedGroup 6 0x3f6c66e51b78eae1cf40dd80d100ba1b54099813901ee15b40c7819303d146ce8d08cd2a36306ec068805d0daa04cc0f380f7236510ee21d823b236110ee0b5916f03a640d402e86d9193a329c072829108760edc83f8237074223a481a8c9d03a6329c1d081d5196246d40dd86d52066098489a8ca104862c123ccd159196510ee81a879918be00ec0ea8cb1236a074c6538291193a03940dd805d01b246dc0638727104a1be439288230ea21c3c38d816b22de033406886d500e6085421d818f0326079c04d839b2373098416b443ba06a3274068803301ee040c2278017190632b421d819f01391e6681a81d5196246d40e98ca70522327407281bb00ba03648db80c70e4a208c3a8912f0f3243728dbc08300fe328413a8c5ea36b11e423e8cad1fb632aa8d8c1d301b2034402e86d5061244c466c80e500e61c3c3888823104a1c9439b871d236202f4142828b1a2e340c89a827504be09846398031013646ce0c9818ea363074c66c80e503aa34e40dd805d2362324407c813509b234cc7ed8d35010a11e406351b183a6336407281d51a7206ec068805d0daa44bc0818c73031e01fc0c980c708f211f48838d34a0ff345c1848ca28f33064c81a81bb193a41fc3cc51af851607c4041872b0ebe031c11385b70c9619748138d56a26f1b5414d9136a35b03f40e28083069a0c248d5c17b22fe42743a251a9a28a2c02833c017018e419c37c476d8fd21db28d3c6d519fa4696045906aa3470a7432e519fa33e333a8d0c1f92315467e1a68d0ea33b113c68e519b852e33928ccc72f08221ed63cb87b484eb021c36a827504b5435e86b80c6a32f1c9c06347338e66045a8cac0e519a1464e07d80f9196e40d464f519199fa0d3468b507b8daa41ea8c7c08b229146360c9819718e34374638518b8daa022c8b85189a206079a8c3c34d02f5460e02e80df2305461607280df19aa43746325183813601d48c0d0510e3d45fe07e8132a2fb0d34125517b8a92126c2b68540a2ef1b548bb517980d2452a8bbc1d305360e528bac083049545868b080c6831b022436e86d505320b5c06680ed031a403c08181b8a2e70da415983a8a2e30a5c12f51498daa45228b7c30f22d201b419a90350d261a1c0af912306551e2e415878aa2db017407281bf03ce04cc84e8754a2d703b413d82d6a2d30c3c19a8cc0a1bb021c076827b21b945260ff829f04bd0c3e18786d9228a450c1b79148a2cf0a6411651658dae206c4158828a2c7007402381b9031d4586405872aa2bf1b640ab83b4a2bb1b648adc14d076945663368658a2af0cfc180470b8e161f4a8a5c29920351e6636e80d9019a1e6416b512b8daa0eac1c8430f861e3f0a3edc69322551e6613d81b88f1b1bfc673478990561f6a187c30f16960cfc349914b1a490c3e53486cd0daa0e6c1b183911a4a2bd417183510f121e3441a881f0f321e1c18783431851455615f83a4861f1aa418782390749207640f881ca2a71cb40635151998640d4653514fa06a33023e6c82b0f9945360918300a2970c048918cc0a2930cfc1da514784be340a8a2c39b227a3f0a8a1c6d5227a2c028a0c0610daa40dc10f90c1197544fe1d58cc0a27b2bd41b88b4a8e1b0e943868788a27743c469a51399a6a11ec69d513581121b5489a513783a60e6289ac25d04b600c406c900ea26710bc01f8076a233446464d503583a240d2897c0890daa44ba898c0890daa00ec01e8c73192244be08181a9031d44b623680ac8e671ccc4128710857b0af4508512ba2460c0280bccbb0c26332215ec2ab057a42048278ced046e31348519015819a405a15ed04f05561b6436a82a9057a40527ddcfbb18850af6154904f207e0aac36c86d50376074c0eb81db0cba423c1dc90b90ba20e441818a851a4e34b4508847d055e0af46528cc109b203f487c512985060a14672508b80be34346839089039a422a893c05f1892341c2148078a1f711f423c90faa24b1b540eb83170731448e081903aa0530334068902898bb448c8928c5d032a3182892c19f032e3212891cc87196a066c632512181d23192889c6d52225447e17f8c3ea23b337c0df8caca227444c1cc50eda1da326c0de8c9ca23706ec66981bd037e32ec81a8ca0a23304cc07e80f91909445e06390670ecd44564118764a09f1b5419a904ea2270ccc1ca511188fe11ec03290f118fa443e0239010a21b43c401d8072a21734247ed8d06a0f307c483c908314d1442604582a10daa096c12f826103de41e2883c44d21e21144882c03b0139325640c875c8def1b540eb831707220e641cd82a10dee054487746f7a06a423c37b8cd3206a32ec0a8814d02aa31246458c9520c6440e3aa905190321c4a37bd0350dee05440a68c432206321482890628def05440a6815522061bdc3878751192a31148318c86992b079c0f681950b0a32542bf8589192d440e03082890e4a1d64063847b08fe43ac11b90bf0c9629a2875cc551fb6314a831c061046e43aa37fd0490512420436a90fd220242d437f81d7206a0c5c65b839119a20e6c0de8151029a311c644805d032a418a37fd081216a440464f86ff037e334285ac6d500fa02040418cb719ca074c85a510181d2334237fd081193e017c82490fd0512031c39287290dee1bfc3a8873b20da339466890f300be1b5409981350606)) (q (ReplayFast.packedGroup 6 0xec8d751c381b21a4c347868721fa43ec67d8cf90cba076c1988cef15da451421f8cf51fb6176a111c0e5031a06ec8c98223197a468465d828b236f08ec82942238376464c072805d010245fc39e880b0e561d7c1119182a327039411b828520a5088e02e81bb22fe1cf4405875f0e6e208c38780e501b2464c11d905300e60a4c0029195044646c62db865ca35f065c04d5195a342343a8c9c05d037645fc39e880b0ed61d7c395808101ca033406c81f10516031c11385b705ae1974130824d049646bc325834d03b634ea8c1c1bb01b2469c0f8828b018e089c85685b70cba348a21dc39b031a1b740da843b2326020436e818d036a01740dd919322fe1cdc411870f0e7a202c3af9195046e1cec40c874501fa064c06c918302fa05ec29d91ab234e348411f81db232146ae06c916aa32b03940dd80d900ba414c039828505160a4c00291a7044609d42db865d1a1d464e072818d037603648c99053050a0a2c65e82751975464e0c680d9046e46528c1c19301ca06340dd805d2306202c39e875722fe04e40f48cc9099616147ed857b198e136466651838dba06340da819301ca04c40dd80d900ba1c548c98073046e46548c180fd235546568b58cbca3271d7c36e818d036a411400280d9232a08dc8c9519581ca06ec06c805d20a6088c14882930b6e34d432e9048a3071b740c681b50366036402e8073046e460c8c9d16b1a39460e06c80d10daa1134053916b04b60bfc85c919088771b740c681b50326039409881bb00ba32dc04080fd22fe1cf439d880b10321cac3a2817b02fa10ec8228cf4887702040dd86930d0e14ec67c81db066233bc8a28373087e031a0c6c1bb01b2034434986870daa40d40e981d5087647148f0818d066246546778cf919a2476c8eb8ce5226a097c1308031006a063c227819319ea02148c183a115da339c8db82751016319c390809aa307476c8ca81e722da1d5c8c9880b19121c84897809b18cd06360e980d901a21b6436d918f230644c40c68479090211f4813910b0cba19642e88cdd1a66351c336844d21e2411423083b704fe346c69e83a104ca10bc5405131810601fc04290a798d6321e8228d08831b463c8f091c503a606ec02e818d1a06334c0729131018e1ca464388190006429a898d18f01b20a541438d0f213f456467e4c87a38a463c66980e503a6340c8c191e10376033406c80d100ba1b5439287291046206438d87510e7604cc8d880f707360e840c78cfd03260b5c6438261013506368e191e1238a074c0dd805d031a000c8988133051a427a0c6d1c3230647848e281d30376036406a80d100ba1b540c6818f006200cc07b844f02661cf4405872b0f62031c146828f045e34d469d85b70ba242dc69951c380da039487780df23a633520c6c06d031a470c0e9818d23d6064c8c191e102d645bc0dd805d018e1cac643880b23ce1e4c13282430702345a8f5c28d0506345a0c6d18303a606ec06c805d031a474c64380c7051a0a3c8ac8d3a990f47848e281d3206a06ec02e86930d0e1ca4395881910161cec09980f9190e46dc57691e9866a0caa643cc65225e321a8e9c16b22de03640728c65208a474c66f418d8326074c36e86d9011e06e48f38261031a0bfc1da51e781be460c8f091c503a606ec06a805d01361c7c38e8819104a1cec3938139018e132c26c828d051e34cc69d85d10835460e8c791e1238a07540e981bb019a0364068805d0daa34e46708d0d01ca020c1469183018e1c94394882310321c6c3a8873b236204cc1cd83a101ee000c07c8d21031e325c16b8193225e098404d8c7ea307463c0ea8d0d0106036406886d523ca35447ed844f1a9600cc1e3847f031e350c6ab8193007e108c822865918fe19b48c182651a41478621d81d50606478480d8cf8a3cb036423b847b1a96355c8f1c5d10cb9478621d80d901a21b548e391d723bf41ac67251d78876476c87d81d319de46540b5916f0376036402e8083051a031c39287291046206438787af23ae33d43098cfb0cb201cc11e91dd8cda339a8edc03b007a319c8978c88a3b3017401f842f00e9475e21d90fb238a034402e8fdb089e33cc1dd83c709b2102c2118cf0a3ab0a5468751d38c2647468ac8ce2a39f463c36c86db0cbe19cc2e88d071a363374699828d01ce47361d082c8a38f0c0c80dc0d901aa406a8e2c43b02d645bc0ea81d3206a06ec02e8c9f193a329c658918f01ca46d46508083051a031c39287291046206438787af238e0c0c8e68cad0c2632cc84991c5047a328a8e6c0d901aa034402e8fdb089e32ac01a83bb078e08d465485b72397108c20651c98b6e08ba849c0d900ba19742e885b7195610a484951c7a06a075465891b503a6329c21d8c9f231e32841468c9d01ca06ec02e8083018e1cac4058793238e328c1d0837ea38f40d40ea8cb1236a074c653843b193e463c650828d193a03940dd805d0106031c39687e9101a1cac405879301b203540fb822f0b6e1e640dd80cd01b219441bf865f07360b7a8e2d0350876327c06a914aa183036406886d5206e087c8608ca0a38703948778cd4a383036406886d5206e087c8dfd0c119a5414e02e90a50fd21d8410f8011000a414a852c05d0e2e1cfc85251bd8902409a21dc23b087640d40e986930d0e084c1988a1aa133426411251bb99be) (ReplayFast.packedGroup 6 0x46cc8c1c34d15a91e06000878119b143ce3098d02a16b0a4c02e80e7018e1c94394882310321dec3ae82c90442190c5a54fd5850a036432e86590b6e197c1108c719faa0b223c0c0d90002205c67086ff0876063465a823b0f0231c4142828b052633546698ce3207e0b4432c4c71831a32d404081bb01b2034402e86d519ae0eac66a80e718e2338c32e86590b6e197c164877f10321d7411090bf237d322612f8cd298e33354240910920f2334a37fc001031a1bfc65a481783b6336237fc43b0476000437f839b0f023362342c82b102e1a123c0c43b0002036436a839106061e04142829323a233523c0c05d037647043b087e90e7e45fa37fc39b087600040c68cb50df7020418482910376033406c805d22fe1cf4405875f0ed6470411b8cd523660b5c0f8834d04c2092a324c8190e7645fa21dc00119a1101e36a8aed06e22c6a111c0d901a21b548354001887646ac0008223080e0c0c8958cec880f088c21d91ab0002076c67c90fb21e642d40c68cb701ca06ec06c805d22fe45b439e81971016319c3958275018e3394147915919f5088e8d581db0876000467c90f301ca04c40dd80d900ba1a3c3438ce721721bfc32e85db047a085403c807323b210c401c803b007a33c467b8c67191211b41e284bd07ed085638787131046206439b8755026a31c40f6400183b603940c681bb01a2017411186fb23061d543ab881910161bf4389873b0eba1cac3c0800100e608dc10b8215197a348404080fd018e005c23c83bb2339000607281bb00ba0004001803b026a101c11b82171a42031c26c847921e23472203c4cb01b2035402e8407234e348414590bf09b216dc20d8d1a880f00ec0028001007203940dd80d900ba0a148f082c9018e08840c9865f0c92196420351838df603940dd805d03ce064c8c187370e7a208c405870f0ef61cac3af823b00e600e40008005007600fc8c691e18376033406c80d1050a0b0c16480c70442098432f864901521964640518d819a034463791e11a31460e0dd80e503ce07b436c86d504460c0c1c886fb0772076c0c69183046e32f469081950b1232340ad8d1ea30706ec07281e7032607b436c86d504460c0c1c886fb0772076c0c680cd01a201748c680fd032e460c09a877f18e2206463f871300a202ac039803f08da350a8c6cccd18e204d407c82ff1909460e0c981db037603f40ca8197026a31c46908c7f192e0a141618261205131c62b68a548df7088c18181db225634b40c68cc1010203940dd80d100ba46848c68d0103ce1bec1458757018e202c23c847d0e42441c6944223831a06ec8c98c71197a33041d5822298e306ec8c980e500ba020407e917f22da1cf40c981971016088c395875f23060eac63851ab887606340dd91ab23ce464c8f88cc31a2e03f48b6819323e7065c86e8c72a3e306ec8d591e701ca0a448db51e7a35604c40c681dd087606ec02e8cb719de03f48bf91e722da1cec6338193032a20646448791205209dc672828d23bf0d341bd51ab826206340ee843b235632dc67791df032a322417f8ceca3df41443bf51df831a32dc07281bb01b2034402e86d523860d348ef51e7831a32dc040843b01ca06ec06c80d100ba1b540cb81e723861d5c1a6880b19ca1c8412d82610076026a8e1c0fd0102474c0bd51ab831a03940dd80d901aa017436e86d90612330c8a3808101fa470c0c981b3036a46ac0f3804f076e1d543ab82751032202c68186fd0e261cec395828b026a031c26591e700ea005c20283bb082e34ca8f3c0cd01a200fc698827b2259470e18491e688771b541cd843b06060e448e183092356479e8a39105031a330c07e80810262077407281bb01a201748f780750e1e208c37a8737002e04d41dd84cb089e15ec69a858523cd47be06680d1007200ec01f8c7323c234c28f3c18d1986020407281bb00ba01d438787131046206437a8755002e07a41df91e71a61451e06c80d10daa07bc0f89146a20b04c40c681dd220a34c4211842d1a6634dc8f6c4df23af164c2bd5105831a330c07e80810262077407281bb019a01748eb81350e6e208c38d875123ce07a42c2848d08a211b48828c72a3cf03340688195032e3244639804f23c311b405551d781aa132c2bd85931a6e13448f08d32a357063436a830307220c2466180fd0262077407281bb01aa01740c991d703d21d5440c87130e7646ac09a84cb0af6164c69b84d1085a34cc69891e1878a105a8ebc6dd031a06d436a830307220c2466180fd026207740dd80cd00ba16142bd84cb026a1cdc411870f2356478469b84df1a66108c8eb51e18b0a033421691d7891a11b469851ab8dba06340da86d506060e4409880e500ba01e411b91ab20fd474e3a287431032209439d8753026a47160f484cb0b0a15ea8e1c39b0daa10ec181839101ca06340dd805d0dba32dc677808101fa0dc467691c3032606cc0bd812502b61d143a18b1519ee2064412873b0ea604d428281e8a387063465b80cd01a21b544e28195032e3224633804f02b602ac67b846d19e210b4586443b87360394098818d0376017421d8223196e02048bf87370e7a208c405871b0e1e1cac8e180c701ca0334068805d238a01cc01c803b18ce43740548ce704ee44a28e2c18d196e02041cd80e5019a03641578ce721ba0b5c6338261235f))) (q (q (ReplayFast.packedGroup 6 0x3432644c79901b201bc32e85b7031a06ec068805d0daa08ec6448cb501ca299c8a3825f006a07bc22786fb010a33228a3d08f197607c437d4a6788f211f45334c8984761e6406c806f0cba16dc32c81bb00ba02048a38c89231a1bec23c847d23754636073866d19a9322606c80d10daa07bc0f88c88a28f020411d80010f320364037865d0b6e19640dd80d100ba1a3c34386d501ca176c2008fdb228e07bc00281f104be442c23c902ca28f197c37d822108f21d64411866d0ef6473468e502fa05e0b22860c0d922b100063cc80d900de19742db864703ae10ec00081bb00ba454466c91471a7202040729087216b08ec37d508788f211f469a8fdb1a651e6606c806f0cb2191c0eb879905220a143368d168f33036403786590c8e075c677828723b901be32381d700de0e7e1cf8293052a33ba1cfccfb052234ea037c7990c8e075c21d80d901a21b540378cfb19c634ec6ab839f186741ac687439f831a333c04081bb00ba409c0638727104a1d9c3a180cd01a20d340f8824b04c240ac0bd817f000614ec6a9844d08a24364111d045190101be3cc864703ae10ec0c6806f19f234e466682231a1a0d341cf847b08fe134e8438d50873f088c68681f1031a333404081bb01a2017406387270e52209440c87670f5e09443098d511fb6113c6a583bb078e171c8e58d4280df1e6432381d70376017436c848109a60edc0378c330102031c39488190f5e0e7c85a8cd119de33d48608ce6a2830e845a050b581b2450485a8237234d450636c81d7076e036406886d503de451c12f91a719a63424860c3a10a762d0285ac4810376017404080c70e56202c3f3872910321d7436c81d7076e1bec10f85c70606450486090b519be14ec20351418b6e12040dd80d901aa034436a8d351a66340c29d825f006a10742658576a18342d41d090c1080d42d60408481168242d4860c53b1a3930ce36c864703ae0edc240818d0376036406886d5196e330c65a8cbd197608dc1d0825f11d207bc85a406f8db2191c0eb84d3076e12040c681bb010601bc65b8cc3196a32f40f88237074242d2269c4810f3206340dd80d100ba134c8b791a1211e32ec80b80c70c263f6c22787291f4e331c1dd83c7103233143d791ca89a701bc8d984810f3206ec02e8081018e1ca440c87af00de0e7c395880b0fce1c94411871b01b2034436a84d3186614ec684825b04ea09848d78c7c986706ec06a868f0d0e15dc26591a11a0e16862eb841a89a712043cc81bb00ba0204063872910321ebc037839f0e56202c3f38727104a1ee432381d70d1e1a1c36686d50802177c8608c3319de33d429d83c108922c6c2bb857517fa1684304834b0692135c2698587102943062e391a11a1214ec5fe439f81b2034402e86d50866113c01a83bb078e097c6828ce50e46442a037c4810f3206ec02e8081018e1cac40587930e5220643ae87af0e4a208c38d864703ae03441cf8fdb089a113c22883bb078e4114860910d00de31dc0cb9106a21b02046788c67007e065c04e406f810201742e390bf081a01bc21190d918e9430602e8cd119ba336c391c5c723950e7e0dd8781073e1c8c69a439f8d9a1b541a6837d16360e04593839f0a7614e429986110c1633d461b904186160c1440a47818daa1e0466c47998c8e075c21d818d01b21b5407280e701be32d466c8ce119c633546328275208a334c3c0ccdf069a184c29d8b188c8f000406c80d10daa191c8358ca08df741041104647800210ec65891b5193e191c0c68c9b010206ec06c805d05161bec659865d0cb216dc11d82210ec21fa439680c701ce19b465146fb8002327c145843b196246d40c68c9b0df632b4391c53b0dff184c60046fb831a326c04081bb01a201747ed844f19560eec1e385c71952108c20687af10321ca406380e5193910ee00081d9193e08ec00081d9193e076c6538c9d0d261a1c19880d908760e848a2840719461e64323818d1936020414880e50376017437d87610fd21cb438b80c7087e11fc8868cac8df70a4436a821f06e2289221dc00103b2327c323818d193602040ed8ca70522327407286930d0e0cc40dd80d900ba10ec11085b70dfe19746518cb30b8e32ac7ed8cad08f6031c39287271046209438d87670df632841a6861304a11bfe323818d1936020464e80e5194e06ec02e86d905560edc8a18fd51966192c85a464781b2034436a81ef03e2097c650443b80ba00040ec81db194e063464d8c9f193a039421d808105221a4c34383310376036436c87610eb21fa4411872d0ef61bfc83f83b70592450c32f86470cb232ca37fc1d90002063464d8c9f03b6329c14881bb0ec21fa43ae88190f221c8c37d8ca1069a0df237dc18d03b2326c0408c9d01ca036406886d504b609d413091af18bd10ee04082910376036406886d521821d843ac875d0fd2208c40c872d0ef61e44063837b069a328412f825b006a098422782c3195a328c23d8798800306ec06c805d0d261a1c098800108761bfc3c0836f05220c24198918d228246fc06f86fb238231943ae82751032334c3c891dea37f06ec1848291231a414a8d5c47b08fe46ea37dc309231a45041b786d9076e1bea8cec0d90cba19642db865f18e331c41125141852206340dd80d901a245043ae88190f220dfa8c6c18d196a08dc18486d519aa) (ReplayFast.packedGroup 6 0x208c3a886cd0daa31d489d91a71a1e30d468483c119a6431c8d790c11a1a14ec2248575163605f42bb860f0c12161c1a5834901fe135c40a51af80de064c86e51a7a03631d489d818d0002463c84790270376017466d80c70e4e20943b3834d235e092c13091a6a35f406c000840101b203540f7868f0d0e175411751a7a03631d489d834d031a00048c7908f204e06ec02e8cdb018e1cac4058793080201bc06680d901aa1a3c34385d504660b5c181839b06f546661cd82d6a27700048c7818d225b45bc893d017199d43363098448a1830634000918f197606ec02e90c0a18f00048c78cd3031a32ec0dd805d0dba31ac0da8197212a3434860c1d9194245fc8e1909786e2079a84ac53b13e1424e29d857699b70a348ea4c75a04e406c0c68001231e423c0dd80d901aa034402e844d089e1184822845118ea343c68282952112031a63ad027031a00048c7908f0376036406a805d051a031c8448cc518ea00ec86c8cdaa1131ca440c87af077600d402e84232392103283dccc5007e108c03a502f860608b2813d01b080200048c7818d0376017423f847d058e333c68790491aae411469d81d919020d346718cb3032e470a80dd0c100dd3f562658d2f81fa04d2511d07d1a591c4e83e8ca480df00040c681bb01b201740378cbd0e26345c0eb81db2102328c690865d23c603f42db8d1b085211f426c81351fa21042389c001231e01bc67e818d197a036436e86d5069a1c4c8568d2323c6346c21484771a3a411466a81b518de26f60cb89bc935f184c593477d851a0d340098015030211041284713831a00048c7908f00de33f414681bb00ba031c395880b0f261ca440c873b031a01bc65e80010376036406a80d100ba1c4c69081d9194603f48e381328e27463c67e828d069a1b5458d83810a760c0c68e844f006a08b2186c23d08521c5a037c713050e036418686db000219742e885b700de06348c7908f03761b5465a8cd319ba0d3411e84290e2e11dc66f904504fe31941328a768e2f01748634713861a000406c865d0ba216dc037818d231e423c0dd805d102e334c66c8cdd19c20a0c0eb842908fa327406384d92331191e1a68b04861b01bc671818d000201bc840918f0876336466991ab196a0d340c68001231e423c0dd805d018e1cac4058793238e0e02183c30d060e20521bfcfdb1aa101be00080d900de1964840871306fe0e843318d3a86ff01bc00080d90cb2420436c83b70e26463c21d864706fe07dc000918f031a467c66781bb01b2035402e822d1a5e0c0c18c837b196619243c8437f8002406c0c68001231e423c0dd805d0e2e031c395880b0f260c0c1bf4647831a00048c7908f037601746618d3b0c8e1c5e3228b4a8e271b6400080d900de196484083b70e262d3c8c786d507420acc5118d028e2700048c780d900de1964840843b0db20edc0c686dd0db62d3c1d087131986023c0cb81b504fe26ba389c3a11a761c4c23d847f22751c4e1d0818d198600048c7908f03760174323c0c70e52191c40c901b194e1cec181917e80df1b6436d806f0ce50b1e8668d4d08ee354a10acd3903b2329a037c215031a00048c7908f0376036402e865d0ba20b1c13087170506099438981db00de31fc3be90450e1e354441191e519131c940634713800201b43899097066a406a389c2c70e2e0994130800101b219742e8877d058e1c5c13282830002036432e865f031a463c84781bb00ba1c3c389882310321c943bf80c7239e473423b8c73140b411469a477d819a034402e807923b201cc2148d3d007244b463b47178002036432e85d1042a197c8c7806d1a1a076c0ec823d0876340c65091cd23de449a163c6db0002036432e85d1042a197c0c6918f211e06ec02e8a0504fe41141638d0d1a0e34240ed823d08ee10ec81842c78db600048c78a0504fe411406c865d0ba2085432f818d211e06ec02e82830efa076c38b82c70742331c664847721291df600080d90cba17440c6918f211e06ec02e806f1a96354423b9030858f0a0c36c86db0002463c502827f208a036432e85d10cbe063484781bb00ba1b541db871707420d3484a82c715fe2c043bf877d087e20644128d470e261d9c11e84290496001403b4a058002197c8c786d9057a0edc21d8717074208f450247178002036432e85d100ba34cc11e8429058a1e0c03c87e90e2d1e661d0834d14e90856000918f031a036436e86db042a120423c847d14ce409c885865d0ba2351c8228fb321e206d413f8d3d032e099421789ac842b197c36c86db0ce615ac0c68001231e423c0dd805d00de08540ee843b018e1c94411877b239a191e6928319203510ee8f582871a0508562b5800100de036432e85d1031a463c84781bb00ba10ec83d839b042a0a0c81780c6842b000483d839b03ae463c0dd805d00da32848448215224d10ee000856b03ae01bc8c786d90daa0ee41c8830308760a0c680443b831a00048c7908f0376017406387250e52208c40c870f0f5e1cec849917f198101be000818d00da425c80d8319062a0772000c18d0376036402e843b0c8e075c03786590cbe1e640008cb719a233bc67c90fb01020394063872510461dec6448ce7047a4732644c0d922b201ba000c0d900de10ec068805d0daa00046448ce101ca08ec8608d2107423f540f781f104be)) (q (ReplayFast.packedGroup 6 0x469c83e81d720920634000918f211e06ec02e80c70e4e20943dc8199236a46ec7ed8ca5002603f48668cac994b46ec8da8fdb031a00048c7908f03760174063872910321cec39388250f7206646528449099646fc8668d28a37f03541dd8416a37703fc69351b58002463c68051a78e56202c3f38727104a1ee43b38743211e06ec06681dd234e05fc0be801323660d346998d3b1fb6433469a51b38e56202c3f38727104a1ee48858d0d088611442ba91af8b0a12328d3c1bb019a03440c990c72056461c6998cd91fb606540cb8d35192231cc309804f088e114405551878daa45761a68b1aa057338c69d902b069a09840c080110495431e66984d71a1a15d40f2915d16811cbe39780c6a0af0d3436a89ae991f32c429d8cac842b355c29d9024833303fc00081bb01b2323c0ed81d90332424410a90c718763f6c8f19139069a46648c39056a33332cc23d8caca30f01748e14c3b83b2076c07f818d0002463c84781bb00ba33746558c3b01fa474a863d18f1a0e478c40b5091a1220a341478d3323c634ea848d18f1a06341c8f18cda842b066464781d903b603fc0c68001231e423c0dd80d900ba031c39388250e861d9c61d8fdb23c6430410a817b002203f4128909119650856647819921821ca440c873b0e4a208c3a881db0ad606ec0bc834d0429430639488190e761c94411875103b600048c78d032182334a61dccab1a0e34cc07e91868333066480d8c3b20af46ac6714c3b81fe064c03780cd032e30ec23d90f1234d30ee0cb902b04f6320240bd10b08f6343a0cccc8f03b600048c7905703320c1e66d91c08333323c0ed905702ea064c07f806f031a00048c7908f03760334068805d018e1c9439387291046209440c870f0ea21d0c3b387b90e7641dc8148fdb0332338c40b8cdf0efa184c222824f08a2026413080af18c906660b9854f02ea064c0ec81db01fe01bc0dd805d0d9a06640cb90c7089245fc265849b060615ec2c281ed1876466430586110c2634d461b8306a3330634000918f211e01741289145000a441403a4c3b86061b3461d8d3b204a451430a860d060d431e86e8c5ea053064c8145077831a00048c7908f03760174063872910321cec39288230ea203fc0378d03221643748635057832603fc037800101b2478c814ccdd192f065c86e8c76991f03fc037818d0002463c84781bb00ba1b5461a9027191e07748149049051e031c3928729104620643a8873b192e415c658907719c1415e64b8001231e03fc61a818d191e07748149049051e01bc813908f037614ec8cc8fdb19be415c656519981fe0634000918f211e06ec66e90571955325e0c68001231e423c03780ff204e06ec02e8c35191e07748149049051e031c39388250ece064c0ba9199192e352a8ccc19300de03fc29d91991fb6337c0cb91a7a1ba31f28ccc53b19ba351c854c19721e140a60378001031a077483e80ff01b2478c6934c8f800201bc07f9027231e30d40c6908f037601740eb8ca9069a0a340638c8f0e4e20943a1876702f600441258261031a00048c7908f03760174063872b10161e4c03780cd01b246641be502781b245648de8d4b23ca0dfa647c1930002463c07f8c3503ae32a4146834d031a423c0dd805d018e1c9c395882510161d9c3c9901b191e352c6ab8c9799c23f6c0ca81971aa2325c63f8613205209841274c8f99520a341a6853b204a0df46478cdd1fb61e02647c6dd0db21b540ca81e5163a166c0aa814f191d32a66998d391fb614ec69a4c35a21614ec68640ff831a00048c7908f0376017480d902701fe333c65d8c35051e031a389c6131a6903fe38986d516361c4c85480ff037601748d38ca903b6205c8e18ca6995342a4813901b031a00048c7908f037601740ee90491952031c14791bf01fa3282654cca9234f42a4813901b02e6469c0ed91bf235d1c4e8da90a901fe409c80d818d0002463c84781bb00ba46ec38980c7238a100434386910a0207748d990488e2742a407f806f031a00048c7908f03761c9c412874302fa03f43898ca6a37746d485480ff204e406c0c68001231e423c0dd805d02f246ec06391bf238b076c8e0cd03051e34ea8dfc001231e06340dd80d100ba0774824828f1942343426c853b0892342439e844f10160eec1e387b10816108c68251bb81fe06ec3928729104620643a8873b195215ac0ed8215902e08548e2844899531ca440c873b0e4a208c3a890a900de00040c681bb00ba1b540ee907d19ae32a483bc1e720ee45fa654d0a9204e000406c80d501a232c429d8cad089e42241e38ca8a15303fc813901b031a00048c7908f0376017409881d7042a340c69d828f018e1c9c41287b9237642a469a51bb831a00048c7908f204e06ec02e80ff203634ec681828f018e036406a80d1089e42241e38d30a36b05d40b891a703b6406c8d3904903ae1004000918f0d0e1a4428091af23670a3c6508d0d09b22f9a8d7d1a703ae01bc000907d204e06348c7908f03760174063872910321cec652844909b234b28d3c19301fe01bc8f98cd898eb452c17f832a986b409c80d8001031a036406a80d12276113c84483c71989161e228844c89af334c0ca8c8a8893017409a40ff831a00048c7908f204e06ec02e901b19b6031c395880b0fce1ca440c873b0e4e20943dc87430e4a) (q (ReplayFast.packedGroup 6 0x14e40e480810d9a1c9c395882510161d9c3c9824b07020df41b4904082f316e414082450a7646f40e4808100ba0a8414b8d351a3a039c063872b10161e4c0bc821d86fa0e8466f4179848a46f404081c90b720a0402e853b052e347407380c70e4e209437c872510461c3c069914919ea08dc6a982a11a6a035c61b85330a721b340bc834b069207d42db90e91f6e34fc01f841b083201dc26583bb085a005c6a7821d09ce43e464741f5818e1cb43f4880d0e5220643ae86fb044a19440fa830b0cc220522dcc2450a76354c2998539237a0724040800100ba1b5438e8d09051e234469a83990606427c06387270e521cac412881910161d9c39d875d0f261dfc2dc509f81ca337a468cd090daa0d3446a88d101b603d484f513b9aa61a3c34386d52275463667a8d1d230b08dc83c513b8bbe43a459145b9851e000436a8cf5227634d41cc8395060616e289dccf503e20a3c61b81c901021b341a6824b04a20df41c0862506d2184482045b980ba40dc11b8d2907563472122c0810002017412285b9227602347ed8cd7089e352c68683c71a8600fc211904518fe037c6388281053a0a9c6908cf904ca07c411b824b00ee41443b44c71811a113c0148c710cb144ee2dc8245010201746a8913b05020a7415382a90546348467c8d391a1a039c0f88237038e46146a5918d087e3f0a8c6c05d018e1bec39285b710463edc38791331a85461623b85c10df544ee2dc8d51048a020432c866d1a421c74686913b22ff06f4670513b850608f4073865d0b6e01748828d4b23c633e40f890bf0df61d7421f88190ed20942882c0e708ee0c32854c3ab1a591dfe190917f191d16e604081c90efe0a0414e82a7055216e46548d17218233ba2dcc77f01a614cc29c853b0392091404085b91fb6113423090a9085210bc69e479180ba11f486585be8ecb039c06f8c6e8b7f01743d7875d081a108c6788d1903e208dc110406f8a760724040805d033233f48858ce51a0a037c01d847d046e01ba2dcc2a3054e0a74140805d0d9a30dc6848d1d19ea039c0f882370f22194c8608d471f6e34fc01f842f00ee1c3c41187590eca42fc10f824b0b7e16e4182826704c62052860c0e708fa1704186479183e21b5432a85b704421d7440c8b290ed21e4412582b906f901be211806f018d222621187168f0708dc37d477f8a760724040800100ba1b5444486590cba197c33685b70e3a40ac69a8d091a3a0e540738283047a0e6c164877f0f0620643f4875d0e5a42fc0638cf508fa478c6a350a98daa2c32444c53b048a000432c865d0b6e1c74854902b10bf000432c866d0e3a1b5468e909f047a222442f80da9113347436d86d5111142a629d81c90102442c0cc80ff08fa037c143830c9113021c63e827f04ca222284fcd1d1a120dbc36c86db0daa03bc66f83b7204f31f413f8c8784ca1e62638c08d204e113238ec6d5234909160ba8179048a31c464382a90e3a34e2643ccb100021b5438e8d3907320e54181839b22da3382638c17502ee020402e8c8718e20a0414e82a9054606ec68190871a2e037c01d826521ae026a638c0010cb231c4815c08d089a113c243901b8052036a638cc870a7609140bc817500021b546478d3507320e54181839b22da337a122c2450e3a34e415491251a591c7636a834d20363432122c00100ba1b5429d8c87048a32a41548399072a0c0c190839b20d6196432e8fdb0cbe19b42db8cf504763474073828518e10916643853b02f205d40bb808100020174200847d205641ac0dd8d3501be00ec046844d089e11441dd809d0e3e1c7440c88250dfa1c9c00b8245018d41ae34786870daa0aa41cc865d0642176a815c067000231d46848d03011a11341548659204f121c06d4c878daa0d346438c352037022c151906a99af1b5404582a3194b097c01a844e990f0d3423e84010a76020402e8c751a12334c0cc808d089a039401d845121b20a04143909e98eb1a3c343808b22920a8c0c6c5db0cb901be394905100ed000606c818d00de039c06f8001197a31848229159227530ee265813497c719648f1866d1a3528166ab84d919651c4e34886870802140469c8ca71a7631cc26c90450e262f8a3c0d04518fd06ee69c8c730a7628120cccd0d18d614ec64340ff8cda33f2000c06f01ce03940008cd501fe41f466b40ff80de039406f8c65208a00048c78cd301fe338c0738cd5031a035436e86930d0e1e0467081d9230a31d40d940ff80de039406c918d0cb101be000818d01b203fc0378cc71fb6478c89d406f833203fc0c68001231e423c0dd80d900ba1b5465281db03b2424480d806f18763f6c81390a90e862094393902b018d42a60be817f01fa0d34653502781b2000407f81db212206348c7908f0376017440b90c1018d01be80d8ca503b6066407f86d50326409c03790291fb640ae8ae9138a053337485482c680df064c813901b01b2000407f8ca503b642440ec819900de06348c7908f0376033402e80c70e4a1c9c41188250e1e1d0c3b387b9205640a47ed91a701fa06041a68cd91a6a441486691b5800e01d28d3cca7195a41de3be90cca04f406c06c800101fe32940ed9091231e205c83b4ca58002463c652901b01b203fc8489049051e01bc83e8d00994b406c000806f01fe409c0cc818d231e423c0dd805d018e) (ReplayFast.packedGroup 6 0xdf415191b08873160c26581c7010242bc1c08ce502f232821c0c2a30e390df602e86d519e6341c68d808b0546097c11b81ef04410d260008583099615fc02e83490782104c20585b7084e1974151834b8b26342a1a4c401048b31d4684421d853a45620bcc0fd061243e2037c24500de05e47ed8d4b069610e41be8d3922fe355c1a4828f08fe020402e81f1043a171c1c086fa86fb10e404081c706f910e606f878086fb355c1478fdb1a9611fc046805d018e1c94411871b06fa3484822858718fd0df67ed837d1aae352c23f828f00ba031c39288230e1e1ca440c87af0e46355c6a5847f00ba33e42e391b508190d2e122806f1aae05e47ed8d4b08fe02340408d0d229233e414985c7087241b469c81c7069510e60378d0d02f2039c3bf82971a410d2e046914919f20df47ed8d4b06961c5c1c0c2371a410df67ed8d4b08463ecc6a1434b80020a5c2dc417980de05e40728ce08617171c5904275852e09d20bcc24500de355c6a881791a7241b4686861306160d2667c8a2321010c2e037821d1a4208dc534421d80021b5414d90a9072905e6122806f1aae05e48c790571a1905e6122806f1aae11ec04081c700ba0a540638727104a1d9c67c81791a1a184c1a681f104a105e60378cf9048a355c23d8081038e017414a80c70e56202c3c985350a7a30e436681791a4208dc10e866106920e041be8fc306160c141ce860f10290d263308081038e0a541a5834903ea17142e18814843b022c14a86d5206206ee13081f904b905e60458727104a1be439288230e3601bc040805d0daa0a5c13a825b04be31fc13081ef0076184404d843902e6005a037c245000205e4037821d0a721d9406f81bb054a16e4840476580de09140bc821d0a720f9c147808d237a0724040805d018e1c94411871b0eca420468b858703751d960bc821d0e4700042dfc2990b7114e60e48081069a1c8c14c8539011a1c8c22783c7077600d414c828d047e3f6c8de805d0db61b5406385bf0e521cac396881910161fa43d78793101a0e041be904504fe29fc3c886510eca0ae468d4791860601a42db82308ecb0174328840d0572108c68c472380d20234000872301ba036a391c28d047e3f6c8de800100ba1b6c36a80c70e56202c3c987a706fa41147d9902b04fe2ca453f82b91a322c342118d1a8b7f46f4146805d018e1c94411871b1a460234111858784ca161c308421d80de05e412285bf043a1c8c06f81bb053614e2391c24502f201bc2df821d07ce023422783c707760a047ed91bd0392020402e80c70e5220643d7872305362c9c3c885c718591c8e12283e700ba32a467787231a61087614086871fb61a3c2ef91bd0392020402e86d5069a087406380df21e2088c59185c721c9087614086870d1e177c0e486d50e56202c3c9821d07022c8c51282190b7633ca10ec72b10161e4c343868f0bbe087467d45bf82f200042df85b90a7116fe03782450eca0f9c14781791fb602348de81c90102017406387250e52208c40c871b11122c9c8228fb3089a113c22883bb0b7e171c8868cd0985b1e346764b279a6633cc8c28d1a911305e43d3c0010b7302342dc4765848a1a1c0bc8fdb0d1e177c03781c90102000436a834d0eca2c8c593864320562ca23b2c76501be088a3b2ccfb051a1a1c7ed868f0bbe46f402e80c70e56202c3c9821c8b7303d4299d01b089d087636a8b2307020864512406f82f23f6c00086870daa1a4410e806f231e30d468182a507320e541818321073632842808cd301fa13648b68175162d01be122821d07ce05e404691bd03920204037853305020a8414b844f195233bc68b83c70b8e039c11b88891a6114ce0378179011a1b5465243e7a09234ea037c21d02f23f6c12291bd0392020402e8d0f19ca340c149806f0efe432c1f3406f848a343c6728293043a340c0bc808d0536113c1e3806e87cf1cec00086d507320c0c8458ca1224a340210ec179011a09148de81c90102017436d821d050211342278451006a00841dd83c70a66463c14c8c351a0a33f401f842301ce0664063808f0e4a09fc41187a707ce16b4108453382f2023410e844f006a0a0436a85b9052e09742998539a08a1d92299c261048a1a1c0bc8fdb0d1e177c046844f078e11342998539237a0724040816b00ba1b7436a8691018e1c94411870f186641146168b271646190c5948483163a15b458b850109ee053c0da8c5d138930b6040805d018e1c94411871b011a113422886cd02ea0d2c1a480a1220e319c6168c6f0b8e08dc0fa4c3380ba33ec6a68d231a8a08dc01f842300ed16e61228d0f0b72037c0cc421d82f2023412291bd0392020402e877f043a01a48c78c3519b6031c7d98d052112113a3bfc08d00021b5406e80df0332097c01380da843b09140bc808d0daa087465285b88c2300ec04f45b9848a46f404081c906de0e7c02e80c70e4a208c38d868702f23f6c34785df011a1b5461a8ce50b8e2c8c0ba81990076161c04e421d811a1b5461941798a7609148de81c9010216e40bc8d09043a34d4152829b213e463210ec53b02f234242dc8281048a46f40e4808100ba0d3430882991a3a039c063872b10161e4c10e4611848a14ec6a981791a1216e414091bd0392020402e8611213e031a308c53b19ea07c436a834d164e18443058c370a66))))) (q (q (q (ReplayFast.packedGroup 6 0x26f2111c08d089e0f1c226816b0dba1b546a284670446108c67181b5137905ce037800103e615fc2c184cb011a113c1e383bb089a11447ed81bb051a071c040805d018e1c94394882310321c6c3d7873b086a34f401f8173058616fc68d90f104ca027a0b9c1f3011a01bc22783c71fb600042bf83bb0b06132c0dd828d0102071c02e80c70e4a208c39488190f5e10d469e803f0e4e209437c871b03e2005c0b99106886b017420584270846164c6a041f383760d340e3806f0102000402e81f30b0615fc265858503ea10d46a3806b215e32b407e81350e6e1cec41188190ea21d140bd877f19be07b40cb83a118fa347404382990e451e4615391e28eff32b41b786930d0e1b5467a83310cc30c2456a443580de06ec0f981f5000215fc2c2834d051a071c04086d508f610d421f8b111192232c3bf86610e2e1cdc39e8483090a208c4058ce3164a036c3a8876b053207b412782b91a45198615386608eff1b5446588c900020dbc34986870efe14f4163837d19f642bc184833115a51dfe1b780010d261a1c36c86d50efe42bc1989145076e2c023bfc36f0db21b5468d8cdd076e1df61d08b008cc3120c32c453d853a1c8a0fac0010afe16141a681c700ba100423b82c7073a217c66f829d054e347467a8237074201e488181ec83e706ec14681c700de0204000805d018e1ca440c873b03e614f482b8d47215e07d4656453d83e606ec1468081038e0174063872910321cec39288230ef60dbc03780010b06132c38b8661058614f40bc8d47215e32b2330c2a723c6196432e86611a3608f48e747178002160c265805d1a5e0df2330c29905562f8a29ec06f000215fc2c184cb03760a3404081c700ba031c39488190e761c9c4128767069a1b5416181f104a210f40bc837d078619542418b12878701742db90b486fb35348578cb282f3071c040817883e706ec1468081038e0174063872910321ebc3938825069a01bc2b580010d9a07cc82b8c370b0615fc265839d06fa102a1cec4270b26353a1bec7670e8602040098015078605ec128824b0a9e0db43058fa883e706ec1a6839d03e6354c153885e83e706ec1468081038e0174063872910321ebc39388250ece1d0c03780010efa07cc153858306fa15fa1cec39d03760d3436a853d19ea347411b8a248a7b06ec1468081038e0174063872910321ebc39388250ece1d0c03780010efa160c265842908150e760dd834d073a0a640f9885f1aa507ce0dd828d0102071c02e80c70e5220643d78727104a1d9c3a1806f0efa07ca1cec4010d1e1a1c1ce8d530a6b0a740c6439d83760a3404081c700ba031c39488190f5e1c9c41287670e8601bc000877d03e6160c2bf829d06fb132c20585930697109c6aa41f3800201742c1857f0996102c20984270b6e19742c98d548377071c03780810daa07cc219808d1fb611342278451006a0f1c0dd83492292335c12f825d052e09841a5902519e6346c69e8237007e43c4850877e86973f6c23f8d45044630cc01f9181013d0d26046844f078e0004219836f02d61b7436c910b1a0a11fc2118d0f208a31c463581b5053a334c1db819719fa0e844e341bb8002160c265808d089e0f1c1dd80351fb60dbc02e86d50692452466b825f073e0a5c06387250e52208c40c870f0f5e30cc1a581bb19e50d2e02e840b0826108c2e38cf086930004046844f077610cc02e910b06921ebc40c8729018e0a046388cda83e7071c037800101fe0df40f9847f058e11ec40b806b215e022c8a4919921fa0c2466f91931a3a0a5c39141f386fa0a540e3806f0102000402e80c70e5220643d7873b03e6463c684834b1a0e42bc0fa8ca08697463c1e08349800201742c1857f0996102c213834a83e70df414a8081038e0174063872910321cec03780010e2e46841a482c303e6351c8578661195907ce03781c7052a020402e80c70e52206439d82c30a7a14d40f942c38002017467990af193e07d67ea858283e7022c14a805d018e1ca440c875d0e761c94411877b06de000434986870d9a1b542c184cb037642bc1988781046e07e412e826105860b141ce91450c861bec11281f3061230bc0fa478180ba41fc09c8ca28377022c39288230ef61b5468d823703761dfe14a82c3074233721a4c2950102071c02e80c70e5220643ae872510461c3c200834919ea43a468e823704420014039434981020174063872910321ebc00083c10692160c2bf84cb0816109c3b2c59319ed0d261e0805d018e1ca440c87af00020d22391c0f501b51c5e14a8081038e0174063872910321ebc0008d0919ca1c5c68390af0cc2328238bc00100ba0f041a4c5c70692104a1bec06f01fe0dbc00086930d0e1b546878d530116452467d837d058e10fc85783311966451407e830919c62b4c0ba916c86fb343c045914919f60dbc1cf81c70102000402e80c70e5220643d7837d1a9a42bc65986618b0603f418484cb21f10df600083c106fa109c6aa85930afd0df6000805d08160d26265858281ff071c040805d06fa463c15391e30cb2341c2e183490f5e206439480c7050e03fa1bec001038e087429c837d0b8642bc1c08ce519fa3284307c2370b8b0c2482945c3848a31d46834245880211dc1224539850e0a44673437d800208740e3808100ba031c39488190f5e1d741a484391a0e) (ReplayFast.packedGroup 6 0x36c14b85be8823022c879894886ff0f9c0b98cee8697001c00086930d0e071c1a5837f0afe08742c284110b423f6c85783312332101c37f90fd06122bb237fc7170e6e338c4118c388b4300042bf800702d61b7416390451f66164c0da8d3d2052352421689d4882300042bf800702d61b54200847f058e16e47d98593052e1dfc8cf8b0686ff08748de8d5708fe11ec1bf86fe8697071c040805d0b4208741cf80c70e5220643d7873b06961d9416185a1038e020402e8001000e08741cf80c70e5220643d7873b06961d9439288230ea215fc2c2858309961a4c3438179082242bc1988c9d080e07b2208ccdd03d2064c64b434b8002160c265857f00ba1c5c2c9834b0821168600380010daa168407a8b1b129e254c06d834d233516860e3808100ba08741cf80c70e56202c3f380070daa288c8ae806b0002168468680f51379168603581c7043a001c34786870aee132c2d04b13832e4252511c00700021a3c34385df14461bfa588c57717fa10245b94a2380de001c36a915d232905ce3478687080205ca510c8250f7126f6045829701b51136046844c8dff1a3c34386d51a9a177c5fe8b1b1802253c321834d1806341c14b86fe8f1b0174063872510461c3c03b80050df51bfe36a808b04b61bde16980da8b7f1bfc681453d99de01bc1f344118802102c20883bb07822c2c8748d5282e7177c037c5c717f9001e00086d502e6001c06e80e501ce037c66c8cd518ca0a6c1ca8087075626f2003c0010db21b5429e806f000e0a941ca8399062a0ee2003c06f0a7a463c00381731a66345c7ed8791087644e4510406f8a7a01bc000857f00da1b5414c85bf20fa0e64190859302cd16fe15580070a7a0a645f180010b7e05cc89c8b108a7b001c03780010afe16142c184cb02d61b545898641144630bc29e85930dee3f6c85790ed21721e3461b91ab215a466407e919308920c0c39b839110460e6c61cc75103d930de040805d018e1c94394882310321c3c39d8c37054230e411b907900e6328400181349873328c07e8448986f000488946f78d0e1a446798cdd1a3613f40de86f71a4d30be511806f0002160c34986870daa0a6c1ca83990756402a511cb130c82001c0b98d3314463f6c89c4b1382e60f9c10e8b1316530f9c593c2a900021b541ca86d922260ee2589c06f02e600042c1857f043a001c2c284cb010233bc6998d1719b23f6c8578381225206f469a8ca71a06288421f80fd03e2112439b873d1046202c3a8876b03d205d41284b11a1222882511c39f1443001c03780010b06132c0b9808100ba34cc8578ca701fa07140b7c0c7213604d2003c06f0002160c265857f02e6020402e816f1442288c1f3908108fe345c5898cd90512109c0de80c70e4a1ca441188190e1e1ebc03a80070815288e200806f000215fc2c1817301021a1c34882a70cba2c442db8c710b262c9c27e906b1a2e47ac8828d34944305bc200817300de020402e868f0d0e1b5451183e70bbe11fc3b2853d0f5e206439480c7037a05dc66a8cd10b8e08dc5104a23880201bc000857f02e6063451184771652109c1ce8b13055231c2594c40102de0634511847702e605ac36e86db04460aa41518d171a6a340c8228c7304fe06d466c819704ca26b2111c40104450636347868705020632511c40100de00042bf81730d1e1a1c511842716260aa40c64b138b2634da511c16f080201bc00085830996020402e8a23018e1c94394882310321c3c3d7840b0776001c1e08b0b00ee347411b8cf4944705cc0de822305523362111c68f0d0e06320b7c40100de00042bf858302e6020402e86870daa1a440b785bf0532088c1f382c716220a3c59380c71626288c69a4b2782d61b540de90ed19b22c96190839896270f0414c80690996000402e872910321ebc20985b7045e00b407a85349623463c2bf85830d0e1b543488d031447164c1cc832109f9088e14c915882df10040b9806f0102000402e81bb07ce11fc51187650f5e206439480c7037a05bc66f8cd903e70a6c2dc416f82e610040dd83e708fe02040008a2300ba01bc3b287af10321ca4063816f02ee06f43d588230e3605ac36e86d50866088c0f9808f0076027421e81b513811d9623f84010002160c265857f00ba1d941dd83c1161643a41ce8410961702342274a238daa0a041478293073e0e5467283ab011603d44ded02301b51d9623f80010b06132c2bf805d0816104c21385c70ec9205e11b8a648a7b0a241498ce682e701bc00086930d0e1b541b7817301ba039407380df19aa07cc1a68c65010e205c29a90f119be3374668806b215e14f41988c9d19c6232618488898c262b4a40bc17301ca037c632808701ce33540f9834d01ba000429a9045044514d6034829901b5088e200868f0d0e1b540dd85df19be338c6688613061507ce669827518c906ee34786870a6905ce0dd834d03e605cc111808d089e3f6c0008029047e05ac36e86db0daa205c29e8d1b21e2023c132827f19ba06d40cb89a8902f3f6c0b586dd0daa43c40479029036a2712111c17300de07cc0dd834d08fe10d411147a7854e31c221ac08d089e0f1c01480010afe11341a6823f06de1b6436d86d50a7a41142c9848304fe0edc21a877f161629dc15c8afa8eff109c2118d40886b1b740b581b50daa34646378cd50846)) (q (ReplayFast.packedGroup 6 0xc245794577852233922bac08920c20644012810301b603b40dc453d8816134e834870e888f001c00086d51986340c04490b303210d2e0e581cf196240d4666418da342342207fccef07ce1a3c34385df1a66171c5fd407180d20a645114007800e295407f800700e22dca07fc0070696063407f844720924204122876521f9111e07f834b164d07d668e84791a4103fe00386d501fe45740fa443587422bfa0fac18d03ea46f489c83e71a723f6c23f85a083eb03fc0c6800103ea01a43c882a718e210d469984771a6910d632c800118e2001c36a834d10be2c64462843701b6121c58741f5986e03fc0c680c3018a000402e81f5086a421c6778d391a6608dc2c184f10996329c07e84490e6e1cf4411880b0e1e1d7c03990bf007e16dc2bb443583ea30dc07f834b000e000434986870db21b541a68435076e0d2457f8331074242bc66e4435886a1b5400380ff069a30dc67c8237143d10d60c68c3721f608dc07f834d0daa001c50f41f5986e03fc0c6800702d6000436e847708fa07d469c8d350afe33648228fb30b2606d4639877f032e27520fac18d08fa11dc1a58007069a111c21a81f4888f08fc36d86d51aa2411413f8c7f04ca29e21a4c407168103fe0c6834b000e1b6407f91bd048a0b0c23f847b09a616841db91ab1fb6450469a42c38db20f9c687808b229233ec1db8ce3046e0e845134245a15a348a07fc18d0702340c122910b086611e407f8d0c848b0d24122418d8696001c3c0818d058642046168a5488231b54164c2a907320c0c1ca839b00ba08dc81b875910461dec164865f0cb10b0e1a58b27031b1e041a580070102017464b818d231e10ec0638727104a1d0c3b387b9058614f42ba918707ce34cc7ed8d350822184c866844700260054228817d049a064c130826518e603bc05745758a7a0b0c64b808100ba1e041a5818d231e10ec0638727104a1ee439288230e36001c2ba83e7129e34d404690450b0e31ca2bac5bf0a7b0b0c3c0834b031a463c00386d90db6343c339866318050c3620383b716810b0e64b808100ba1e041a5818d231e10ec0638727104a1d9c3a182a7058614f432e87910b6e0c34699453d854e01a4003808100021b541a688c503020044125826518e2197406d885f0b6e03bc3c8910518ed0b0e153918f0cba1e442db830d1a0d063664b8781000e020402e818d073e031c39287270e52208c41288190e1e1d0c3b387b90eba14f416185751a6633bc1f38fdb046e34d485f90cd0b6e0efc2bbcfb71a6115d6003839f192e020436a834d16320604008824b04ca43c42ba90ff19f515d664b8081000e0d340c0800300ba08dc03942c38a7a325c040805d031a0e7c063872d0fd22034395880b0fce1ca440c873b000e2f8c67d8cf319ca0b0c0358cf90e3a15dc2ba80cf0996161467b4be38f02001c3b2c23714a914f664b808100ba06341cf80c70e5220643ae87810a7a1d941a68cef07ce08dc2e390be8ecb001c4a2453d8d0e063434784010bbe001c3b2853c9623097413090308ecb001c0c686870d1e10042ef8c97010201741cf80c70e56202c3f3872910321ebc5f18cfb0eca2c4467c4be3800e0634343868f0802177c64b808100ba0e7c063872910321d7439288230ef61e0436a823719e2022c38e80cf17c6197c81882c904c2101c12e830303de087a5f1c6870d1e10042ef800700de001c1a58401010201740638727104a1ee439288230e1e30cc7d98d5307822f8a678c06f1a1d063664b87810696020402e818d19e247ac063872510461c3c2df8d3319de08dc0f883c31f6e44cc6984cf199e20e046814cf1992e06343c0808100ba0a1c063872510461dec1c0910b19ca08dc678865f239a334a678c08100ba031c39388250f72001c32c8655019e0f0c2478015208d325e0e381bd19b106360c6834b23d61e04003808100ba1b540638727104a1d0c3b38c9719de0d34462818102fe00440c9824b04c2099486f8c66992f1ca440c875d00ba08dc63ac5c1217d0636200878118ea063468181c7085233c25f1c44308a2123a3c0c34b0f02413c68947818696001c040805d1a2e071c61b8d23052a031c39387290e561cb4412881910161fa43a187670f721cec3f3880d192e346c8558781231e41dc67e478180d6345c6918295038e001c67387811a422f8c2bb8cfd099615d438e8585019e33de249865f0ca216dc20d4c97869630dc0038cf7231e325a61bc34b000e1b5461b4c2d846e30b23c0c0010b0613c42658780986f0e0461b4cf788021a1c34785df19ce01bc6914cf181020174063872910321d7439388250e861c94411877b0e1e001c6728d03046e1e3403b85b70006001432a8181043e197c1b882c8992f1b5461bd191163530be69084d919452f8e8c38d16960f44a41458ce686970d2c14c8069000e0004511c0f512a6036a4a7c3c12199251636a8b1a8e2f136409a46ff838e072469c45bf800e461a1a5c34b0daa0a6c00083950756408c00385bf01ea16e410e80db19ea412404589490c2633922dfc34b000e087482486d5053600041ca83ab204616fc6938fdb01ea34a406d808b1292184c68045bf86961b5414d8001072a0eac81180070d1e1a1c20081bb2092177c2e389450e450dfe84c80c686970d2c07a8007000208741f3837f1a6601ac7ed8d350822) (ReplayFast.packedGroup 6 0xfc0fc8037078a33120fac079026e001c8b781f5231e2f8c81a8ad50f022f8c36a8089000206440818cdb08020b1c02e8263078634246498083007a031c39288230e1e01d41ce857e87871b540448001032203dc81a8cdb000e45bc02e8085060a031c39488190e7630ec2c1430d8742079a131cbe30daa0224000819101ee40d420082c7000e45bc02e8263010a031c39488190e760c141868613140a04d2186c05d0e2e3432182c7651965098e02e8d09195a354404184d902dd088e68e8cfd0c26348a0fac079026e07d481a8bfb026e01e40fa80010d0e40d42008691088e01e41cf813703ea022481a8ad50daa00040c880f708020b1c02e830d018e1ca440c873b144e01e409b839f03ea40d418686d5011200040c880f70d261a1c1988ad508020b1c1118263226a0984182430d8d221a1c20085010d1e177c0428d53195a354487484d912610c1611b84010d0e1a3c2ef805d186640cc2e390d306e20dfa131cd1d20fe328c617808521f1088e0fa903515aa1004163805d1446161c6168d1d010607c4874878283eb1004343868f0bbe001c6678cb70b8e001c40b8cbc80f3001c00086d500f207d403482a70f22331c04490610322036c081853083eb01e409b8223206a2fec09b80790446022481a800120c22b5436a8191004a040c30782a301ee14e402e81f50b06132c1318ce5193e33d404181350e7a202c395830d018d098e000813700f2088c044903515aa1b540c88025006614e41318305046e106430a43058832346a131c00103ea160c265813700f2088c044903520c22b5436a8191004a040c30782a301ee14e402e85b704c608dc18290bf010607c43b083c30fd21cfc1868cad0b8b0c2409d430d8d261a1c1988137000e45bc36c843f0619098e09b907f236e328a0fac13700f2088c044800120c22b5436a8191004a040c30782a30a7201740fa8ce719ca476c67c808321f6031c392823d20b107d609b80790446022481a800120c22b5436a8191004a040c30782a301ee00cc29c81f5046e0c1430a841904c6171465646158b8a32aa131c1f1010601742db83c3217e11e43b08cb10fd20c2485241f5826e347468d907f194607d404290f904c6132c20e460f8002183629880da8a6f183c65545318dba31c2182c5c51941098e67e81f503e20f0a111c539000e000465e8cc9198e32dc07382370446160c2788c9b03961712111c007070232ec0f8916f0c1a18540428cbd046e039c618805d0d9a1b541a58ccd14ce1bec06383c30e52195440c865f0eba40c481b826304861aac1828b1b0a6e14c440a407980021b7436a8079011241840c880250206088c15380db18e303bc0dc422380f240d45fd813715aa14e411182a314463474630ccf50c1e32b25fdc1cb0382327256ac0e501ce3352511c3c108ee021429c86d5011200040c880f7206a017406387250e4e1ca4411882510321c3c37c873b0eba1eac5118a27993e43dc09a4a238daa02240008191020603dc81a805d03e2005c01e8c8d190608dc18490368f571b5404480010322040c67e8c8b20c63392223c58317f615fa03cc137000e32f46648287010a01e4153865d0b6e44140e08cb480f30f0423b8137000e32f40738001196e08dc223857f00f2164c66540798002160c265805d084e102c3d588230e1e01e2223c007196e0214143834b2182333221dd1eb087633f209bc00722de000436a821d026e330c1f38089032200cc22386130b73113c69a4447826e111c14b8d02826f08740008137231e0a642ba85b8826f001c00086d5144e04dc0468fdb0ebf113c6638033032104de513821d073e001c8b7800100ba1a4c34386d51446022481a81910aea0cc4012803301ee0a5c56a858309962bdc630861319ea351c65681f106121d7c09b4c61a06a342465081cb186d2bde02e8cb31a1e33ec6a681cb061207c442f875f8e7a202c3af82270b6e106256ac2970daa0224000819101ee40d4003916f00ba0d2c6168c37221633d465681f106122b5409982430e7a29cc40582cd0ebe2bdc3218226986f1b540448001032203dc81a800722de0174042847b0c263394650830902661cf4405872b018e03946694c2d800e0d2c36a80890002064407b903500ba343c6ab885f010646f439e880b0e5630b40634a27843a0e7c003800100ba1b545138583099630dc219808d089e00d401983bb201e333c65b8fa708fe104c3d987e90ec245c4003805d197608ec85f4c378002289c2c1857f080208743438691144640d45fdc52509f9289e343821d0d1e10042ef839f000e000402e834b144e10cc046844f00660eec1e3900f198a333c7d3842308fe10344bf87af10321ca406380df208a3182513c687043a1a3c20085df073e001c8b780010d261a441638bfb206a15d41988501052e161c0418c330c2643a46a88a27195930ce36a80890002064407b9035000e0d2c6598a0519f60c2487c8c2d81ca338a5fdc6870d1e10042ef80070002333c65b8be301ea171c045829712fa036a2bac6dd0daa15d25f1c00722592c3e650916d19a516e6003916f0002333c2dc9016944f13645f645878d0e1a3c20085df0b42161a511c00722de333c8d09016918b0c24381485f80ba32cc2df8cfa8f03072c6598cad0ecb184c65045bf861204ca2d0cd0f0b8e33922c3cce51942))) (q (q (ReplayFast.packedGroup 6 0x1a3c3438d070bbe168457940b7816e08740fa817301e2019c0f740c1869a1b544d780c11aad07d6893916883e7054469441ef809601ea0b9c0010d1e1a1c36a8c47189e315462d834d0c262c647dd90af0bbe0c2c629413782a234b2060c34d0a76251205bcd09043a343c23d8ce500c200046248cbb00f2423c66980b7018e0384635804701e2019c03d40b79a1e11ec67280610e5220643d780b7215e160c68384cb0782168420940b78e56202c3f38727104a1d0c687847b000231240788ce51a1a14ec863817d02e6004c8d9407980f20a341458cee80f315dc68140078a7634b2000c079000e000436a82a507320c543ed8079058a001e00086d503de023411281ef011a01e400386d5016e32ec1508ca4816f04dc0038cbd196e08dc0f78fdb086601e48b7868f0d0e02dc82485df1f4e420c505904520dd02de0f980b7018201e4000841083df01e400086d503de02240c88031216207bc81a807903ea41240f9800722de446c309911c83eb01e409b8b2683df04dc0f980b7018201e4003800100ba1b5465b8cbd046e07d4045903f0542097c1308395073207bc83941f5800e07cc05b80c100f2000436a8be3059232ea0f9c0790002087c0f981f504c61e9c8404263843e07cc0fa839d0002087c03c81f304c607d20f9c079000207cc56a41f5843e023400086d5044a087c09b8fdb00f2001c02e868f0d0e32dc6638cbd046e0a140fa90490bbe11fc2e3914710e6442210fc079043e000436a82a507320c541ca86d9058e0ee41cec00100f20a942ba42c780f2087c162c00104c71b541528399062a001c660421f80f21a4c343821f04c640d456a82c3a2ee44dc1d5832c84c703940038cb4843f01e400086930d0e1b5410f8281072a0e641cd830304c6022481a906103220cb40c9803101ee0eac12f8b07161d098e36a807900020a041ca8007196e0a1489f8cbc843f01e400086d5043e02240c880312162098c09b8079000e45bc02e806d0daa0b0c824822308fe11ec87e864b0c8a442c11b8a2504863f5a161c6d5043e02240008191004a418403c912305521832131c21f00f2098c15082c30106021468442c3800e45bc09b8079043e098c15082a90446412402e80c70e4a208c38787ab0c26461467a42638daa0224000819101ee00c48308193206a01e402e83950732097c1cd8303161e020c06387250e52208c40c87510e76079c0998c9c843f04dc03c836f000e32f46648cb7043e11ec594421f846e001c664808500f2000402e86d5018e44243948be319762064154875d21c60e6209bc079000e000434986870daa0a6c1ca83990756453c1964079800e000436a8079198602240c880330b72001c03c915119861b540448001032203dc0128031026e2b548b78085043e33bc8c78d030876184c1f382a7058a098c02e82c3018d0b1623b87911a650b0e02e872910321cec8178132843f001c03c9151043e098e0df8cd8843f04dc03c8d17000e454466186d5011200040c8810319222b54831870f10461cdc3928285010a03dc02e80c7026a11e426585831a7101e609b8007000201e410f918f08761e9c13181c117f640d465a42639fb6023400380010daa1d7c04680010daa098c11280070002017465e8c9b211e333c073847f018e1ca440c87af16160eec1e38cc50846102c26584d90b063332131c00700ba40d465e908f199e039c23f80c70e4a208c3878b0b078e41ea10fc0791fb604dc003800100ba087c05b80c30696160c5858bfb09960eec1e3903509c6331465e8cc7196e1dfc01f82370a7a01da10fc1370a7201e47ed8433000e087c8558cc719e6039c81a8536843f04dc03c808d00021b5410f8225832200cc227421f8a7207d4219800700ba333c65e8cb71f4e11fc073823716160f1c66284230f1a1c14006822083eb3f6c003800100ba335c5858033078e403c6628cbd198e32dc65d803f0846039c11b80770e1e208c3ac8c7480f3001c8b78079043e463c5f190350f0201e410f918f17c61b5404480010322040c07b8033026e2b5481a8cdb03ea017403682251a8e32b4684808304c6031c8de82c31aa1098e034805d0e52206439d8262844b01e410f918f17c61b5404480010322040c07b8033026e2b5481a800722de088c66d81f500ba01b40428225018e0b1c23c847b1aae0b0e2c184df02c10896003916f231e0c14034805d0e52206439d82250c26341c131c1350996105a112c72510461c3c02e8c99007a08f4039421f83ea01e409b839f043e40d45fd813700f207d41cf821f15aa40d41128c612155089603c839f026e07d410f90350d261a1c198800722de098c11f8225048a11ec21f82c2844b44d413080850daa0224000819101ee41840c98ad5206a017406387250e52208c40c871b0e76217c1ce822523b6026c13b8c66844b021402e80c70e5220643ae872510461dec38d8261000e45bc11b82c52066190c20386fb044a10f40028309013e09dc62f439d80ba328c2df8ce684c71b540448001032203dc0198025206a30dc57b421f800e00046678be3197a33246638cb7010a11ec10f81cb069642bc64d421f846e039c045800722de017436a80c70e4a1ca441188190e1e1d741318c9b06120dfc10f864303de2c42131c23701ce001c131810120c63212131c06b0116001c02e80730072) (ReplayFast.packedGroup 6 0x338429d909500de055c62e41eb874207ac0cc8c7e8377000462281bb18b107ce36c83b70a7200046258ce719aa0914691806503d634848878061038e020463780e1018e1ca440c87af0b06132c0bc8ca3215e42f20f5c6930d0e08520ccc197139d063600086d518b631246228613069a1df2048c38100720664048800118aa033406a86d9076e337c11281ea8123066406680d500721a4c34386d9076e02440ec833103e606341a6822500021b546238c4b188a31041d08309159506360ec818c83e71b6401c83b70d261a1c0cc80d90cba02440ec8331069216dc29c81c701021b7436d86d504fe06d40c6834d03e6092c6688c8718cd092e030824b047242fa125c1f100c21d843ae87e910321cb43b48251049610fc1329121018d07ce349868706621b546738cd520fe098c637418d8a7233f46728cd3194201841d080e9061208e48ce40ff8db609fc0008c490592312a048c6d900720edc07f809119f214ec0c6419980720664684834d1a3a1b641db8cdf07421b5458241eb9a12347436d86d5204d066601c8539038e020436c86d5076e06646728ce719a20d341d080e9117e2c0457f843f0a76031c67c81e18e4a15fc41185851871066636c8039076e14e403080910afe160c2c284cb033203bc0f5834d03c207cc163c0471f7d07ce2c980010daa311462b90ef07422c0457f843d087e2bf40bc846d1882314457d90af083e314a0f0c03900c2024429c86d9076e160c2bf8585033207ac1a680ef0996164c0008c4b19aa347c0f9830b058e0d2c0f08d13235a0544651434b8daa2c0421e8afd08da34642158afa86171a4c34386d508ee10fc68d8b01215e0cc48a242c78002312c0f8834d00c2071c04080c702f21c9c65188250ece092c13090d483d715fc2c985850b061b641db85390daa33f46698d0b074203a40f981eb160210f421f8afd087211b46838d05083e2bea0f9c6930d0e0d240a1833083d7071c04086930d0e05d40f5875710161cac063843f0b8644f485783308333132c03081c701021b7436d86d504fe06d40cc834d03e20b1c0f9830b18ca09940718a7b049610fc88b430b85920d340f986dd036a1b541d080e90f322c044dd8265087e31740bc814b18bd0b2600086d5188a321c61e42c7869a1b5466a8c6f032e27120ccc1c7010233f46358cd3032e038c1d0817383d6272c4e48757087e458209bc72b018d024603086d900720edc29c81c701021b5407f817303320d34162818d0a7633841d080e9160210fc063872b10161e4c8ef81370121063636c83b70d261a1c0c642c58d261a1c69082158a760636037818d0691066604786d9076e33f46698199228106360a8833082e71b7436d86d504fe06d40b9834d031a07cc29d8ce1190e31fa0f9c6d515fe29e41d0826518c9063636a8cd518de34840cb853b137d05ce67e8c6b19a634340cb83a10a76272207fc0010daa31246258c451f760d3421a406f8d261a1c36c832907660d2201cc039043a46840fa403980de00e406680d5000207bc627406f8d261a1c0378cf502e60cc4656830901fe06320b9c06f000207cc62a406fa34200e4349868700de0cc410e80cd01aa05cc112821484eb184c8d442158d261a1c19881730dba1b540da8215069a09d4309914513822c048af8c5c84eb1b5467d8ce3190232cc1848263832e26ca10acce518d632846698309032e26e2037c21d00de100401c80d901a21b540ec821f21a2098c00f804704be0852131c0cd01aa01ea10ac263069a461c36a853b042a338463f8613032e2702131cc6b19a62c4c686421f80021b747dd8c59188a461c6248275036a06ee5898c3c81ff1b548c1406f837601bc69a83e701fe184c8d08d0281ff1a1c67781bb07ce34cc2e38001189e1a3c2ef86dd0daa03fc590817513ee34940ab81b280df01bc0dd8d5321d21a1c34785df0dba44ec5fe834d02ea34244fc8275036901be01c81bb0d0e033406a869300de0cc48d081ef02e501be343803903761a4c36c81d900de054419483b5000e0d220bbc34d111105ce0008c49069a087a01cd1a10071030600f807a80df1a1c34785df0002311c62d8c531f7601ba05bd0d7013d00e634786870daa00e405b81f5038e071437f8d3519de340c1f38ca7215e184c2ef8d3301fe171c0bb8b20816f030466181cb069602dc64d40c1838e071437f8ca7016f42bc0dd4039a11e000405b821d03ea05cc060806b0072313c07881ee80f30004627840100d632a403d8049008e433c62e89ec80731a4c34383310daa0d3401c8cf50cc232b201cc6930d0e0cc403c834d043e03c401c82630612415c65940918a76323c1848cf880730d3436a889f11422b3c569843f0a760c14309844101fa33ec6ab81f10b06132c0bc813b0e7a1cec40588190e021dac3a28017049605ec01c809104c2064c0548c80818305cc10e81f50d0e02dc00086910182313c69a83e70c2603fc29d8d391a4a057427e858281831a1c10e868f0bbe05cc0fa8693016e0cc436a834d018233d46568d5321d20c2456840c182e608740fa80b701821a1c348844684c7415c67d421f80021b546238c411192316a0b9c21d03ea1a4c34380b7066201e40008c491a0634246728ca11a1e0194078830908f605cc200821f0b06132c0bc8cd301c231ac112c04700f5087e61a8aec82e7)) (q (ReplayFast.packedGroup 6 0x1c636e86d91976334c686853b02ba055c2cd8d0b0366135c2c489ea80df0004078403980de044c01c807900ca01ec01c807900ca022436e86d520c20644081813c80df01bc01c816b000201c48c7843b018e45446278d3519b2345c02f81bf02ae02140748c9101f2057469b80ff03aa34e40c6817681ff00e400080ff189d031e36c806f076e00e481a80010dba1a1c34880c718aa347466f8cad02ae03a41d0815d1a9e05cc0ea8d510b3613ec2678589166d05ce6a79035195a324c07c805f19be4474830819303ce1d5440c873b026a132c26785831aa1031e0378071231e10ec03486d9076e00e4063807902ae05cc03dc0cd00f5063623c91e482e700e403786d9076e463c21d80c701ff01e403486dd027a4182063c085206a000462590ef1882311402f81cb074203fc61f80f902e6075462c8479018e1c94394882310321d4439d81ed026604d4181856d069105ce00090351882017c04290610326079c3aa87571032202c39d872b026a031c26584790b06316207fc0011892312c36d912f187a09fc1328a8480e301bc01c903502d6000403880ff22a2313c69a8cef19b2345c0df807902ae02140748285192203e40ae8d3702e641840ea8d39210e05de267816e82e71b740008c4f00ca04f680881b881ff00e400080ff18aa01e47da40ff807240d4349868706621b6403783b7069214e40b5830f00e2021421f80ff02ba04f40e58177019a03740b980c682ef00e403790350d261a1c19886d9076e03fc03c8fbe82e740d403880890daa41840c8819301ee072c3928729104620643a8873b02660c246738cd122020c3209ed035193a328c0e080e90742031c39288230ea207b40f38caf0b12064c65881d520c103fe1a4816b061e10fc0428539206a01c40008c47189643bc62083090396031c39488190e76447c07c813280df01bc0348039206a1a4c34380ff0656452a07fc06f00d200e40b58335061e459c00f8031201e033403d806f231e03fa089c001189903fe0008c5501e33124309821d18b501be01c90350d261a1c198806f1f8201e602480890dba1b548b1407180be018464f406f82d60c3c0008c55043a316c30991a1189100e601c918f00de33240fa8791198e11dc1e08071231e423c6618cb503821e44663806319760a3465e80e9018e1ca440c873b0f5e1c94411875107420a9c0008c4300d21a4c34381f700f208b4117832b0b6e07b40a9840d0826142c66540798f22331c03182a70002310c03481f7045a055c0a88303223101c60378039231e08740fa406f807201a4000806f00f2313a037c6d900de0edc01c918f0daa01c468e8cdf1a120e8432340c1827a044a05ac1f7042101c601c806f0db20edc038806900f303cc0f74071a31e000436a8c491896311407f834d031a0e843c88b0115fe314c21e8afd08da2bec2108c5080df00e403480010d1e1a1c14c806f043a01c403c8c4e80e308740378039053201a4000868f0d0e01c403c8c5480e308740378039053201a4347868700e201e607880790baa0304117407981e21b7436d807b00360084023804d0e46105c23a8579091901c68c7800118b6415c624406f8072463c84780010d0e1a4437f806f189e34d46818cd91a7203c423c853b043a0f9c1838613128e01e4699894f0f72209439380c701c21c4c0a98d3709ee13345f3406f80720a648c7800100de315446881771a5101be37f80390532463c847821d19b6087c078817305ae09840dd81dd033202d40388d571a1a184c1a6806f049e0c0c18c87690c9232c2038d18f00e20776696853b230e34020ddc47908f6355a0ccd18f19b61bfc84786d500e2355c6868613069a231c88b824e80e314ec1a4831903ba01c20b9c6d9076a01a419c914a807300e40008091188500e601c817282f30a8c32e417782a207720b9c001189e024607990a280df1b541a682748073024401c85390d261a1c36c83b702e601bc67a8d1d19be01841d080e9037635440ec833103c232b2037c17301b200e4048806f03b21c74349868706621b641db85390daa05e40cc8cd119a6338c64e830902ed06661a481c701020e840749143087e0c1402f80c70e56202c3c981990c2633940f0c30915b106660e38cfb1a1e0c248ef41798daa088c8c891a880df1b6401c83b7000201bc1628c4a82e71b6401c83b7012214e40e38081000205cc62a8cf51a3a354c66f8061074203a40dd8d510332023c2bf81790eae202c3959111018d066666f86dd18fa06d40cc41bb99be071c04086d5237a031c5a08b050e4a05d4411875103cd05ce36c8039076e024400081f300de05cc0dd81eb188906ee29c81c701020e8407481bb19f643f42bf81790eae202c39580c700be430c8578c9e837703a41d081c7010201840dd847b03c2031a0ddc06101d20e840e380810afe160c26581790eaa1d5c40c880b0e761cac063847706fa03f42e241798b0a07b20b9c56b0a72071c04086dd036a15fc2c18585099605cc6688ce32356319403080e3018e05e43948c9d103242bc3d790bb19b905ce0e38081074203a40dd8c67032e20f40b941bb838e02040308173032e320423d8179018e317c39490e110320f042e387af082501be36c8039076e01bc0dd81eb81d60b1a0ddc001188a3eec8a0406f8db20edc36e81b5037607ac36e81b50376) (q (ReplayFast.packedGroup 6 0x231e0a186b90a0122fe35c832a91431274262489f87ce14dc30d48898d2a16d402c83c907ed21ce24e84c290bf1ae40a1832a907b1bc41da48358a72105a419c7ed0b1520c635c81430a4213ea417c7cf095d20b6150839490571bbc37247ef8fda1fbc3e6881d095e19e435e48298c52116a413c5a70b4a00da40ac55510291bde16686f68ff7152c3fd4825903a3e4a411c2b904dd207e29887de90330bac182481783f2096240ac08100fe204e1b581e50349203e1af880d8fba202e40e86bc900b167c30d48018de21b923fdc4990a891fe603087b3218a410c864800d04411fd6042847b0c191fce1e28fca8fd3014c05541cf839e07143f441cf839e3a740e68eee839f072c0e381cf1d3d1fa60e481c71d651f9e11e83c1085201de20684d300ed1f8602f84d90d563f4409d47db833e026a3ebc03f01ce08f42178076813f038c2298043013d1f4e2b081b88f9300fc211840d09a601d23e3c0470155195e33686568f83033c32c475981361d640f447b9809a3efa3dbc1cb061204ca3d7c21105da0c023a0c3c50e811eae2cc86e48b9317242e6869a8f53021c0db47a78aca1b923d2c3d1079e1a6a3d1d05502651e661e583f68f2f15940da479585b61bbc1da4793832e079a3c8c06703ae036a3c7d18101391e3622891ae8f0f42348324783853a0b5a3c0c6710cde1b923bfd1af03d11df62b186e48ef70c0c1cb4779872a1dd61cb876b85e20d82391c29b0e451d9e31a8faa83c3076c0f04765877a102a391c1db0e451d8608081488ebf01641fb475d83ae019c0f0475b83d202743acd0e70ea51d5e1e583fa83bb00ec0cb81dc8e9f155c20c474d8c1e1c7a395c0f30919045e39581168df74144307909d0df601d23a5c56309851d0e01d80728e8313c47e5473d826a4154113473b819e03341ca473784fa1b9239ac045022d1cce87a84068e630f141fb472d806a0fe2395d08d0e611ca630690648e4f12ac08c465b8552196a327c43b0c9d1c9617583608e2f0aa41ca47138e62045a382c0fd037a1c7c38d8721213a01c420e813302f6079c181834707360e3a380c3c507f11bfe077846d01591bf61e283fa8df704642838134874f10642e183a687970f2c1e4869a865f1b9c36541bb85fe06ea193c3270d1a0cba05bc07f016d1be603086fa86ff01841bf46f581c2436236bc0630e0913fe09384fe8d9b020c8be46ab88f242da330c6d51fc111260df84488c2301fc308464b85161d6a03bc05d00ed01ce02e807280eb017403a461b8d9e186a30cc6cf0c31185e36786168a871b442a1453f8da214fa2d7c69f0b5d05ee040817a813f01fc04f424d810609320bec08102f906060408180881f018c207440d80c6103204dc07f0135111604284448817018c205441380c6104a0bfc08102fd089e030822684430184110413b80be04ea09ac05f026904e602f81388267017c0994443810a110a04ec07f0139028603f80a089671a8425944b18d4212c2257c6a1095d0d3e369834e8a8b1b442a245418da215021a9c6d306a50d463698350895b1a84256464986d23e22323c81f0f0d191640f87f8882320ac208461590561d2a00bc819002d183e40c87348c1b208c644439d90460e722e2c8230f6d170e3d287a28b7f1e943c745b98f4a1de22d0c7a50e9d161e3fa87f28aef1fd43f045758fea1f4a29ec7f50f9114e63fa874c8a6f204c402453190261f1a26bc8130ff5113e41a8800888f1e5c407443b8fd2203221cc80b0fcd10d640587d6883b202c3ab439f904a0e7a20dc8250f51106641986d6882f20c436b441190521b5a203c8270dad0f9e41786d6878720b436b40178dfa005a1cfc6f9002d0e7637a801683bb039402e81dc870303f402f9074833306f40cc437d80d2459a1afc6d122f50d762b2900284071ac4101435b81163f9a1a5c08b1fd10d2607984928163021c05840ad810e02b2116c069045908d60348234846301a4118422f80d208ba119c0690465097e045825e84af022c12b42598116096212dc08b04b50976045825c86331b541ae430b80d610620a4c067029102ae04380aa8153021c05440af810e02ba183c6d506bd0c1636a835a859302247ca418b8112062a0c4c0890311063e044818e858f01ac20d40078866001a000c00121d50b16357900685870f347e5404b80963f0213ac00118b5098e0008c5884a3000462b424f80023152125c00118a509160008c50844b000462542238002312210fc001188d08760008c44842b000462041f5800230f20f9c001188507be0008c4e83c30aa406d41dda31201ca0ddcd79033635a20ccc08101f606540bd41918de61b920c6c03d01ce1ccc831417790261dd20b9c0e720c5055e3788f9e827b1ac436140ff8326045a078c1971dfd01e6035841c80df1fa43ca400780721a4c3438007206a0b0a003d1a100f245a401c829b00de44ac60080390daa0e640ed800680f300e4037912b198201bc01c807922560a6c36a83911a02184c824865905a225141218ab080f300e414d86d50732076c895800680df01e4343869300de0cb434980c782960c0203dc7970f8101e6089806f812201bc01c86d505360eac1ca81db00023eec8b58001188a45a436e81b5187a065c4f6406fa34201ba038c8230e8101be36a803905360eac1ca806f03b601c4309821d2091) (ReplayFast.packedGroup 6 0x9a634e80d3010e022c01680890a9e05d417183650da63b547178e9b04d210642df8351061208b476547098dbe0cfc06980c9077219bc16d4491913a0cfc62288590e1224ac121862505c60d94043808b0ab2124472781971e051c261bb89590de20cfc2c6c0d301a20e641da43798c661b921bbc377188a21621bbc89d06ca1a74369808b0112155442e8377108622a42038fed115a05d41af88ab06f2148476d824311690de628b88a486ef055419f889d10ba1a742aa83650da60ddc31784071fda10642df82e303260de42c689490f0a0d7c1a889330a42237428b89028b1b0d9431782e3048630dc248437986ca18bc4918243092205d448e43778d5215541b2869d0da60234043807d0116022439984170822161c40d86bd0a2e143448182e30aaa090c3848ed51d56393c7a2837906ee024c0cb8c2d08f21632399c08d010e187431886250e6625cc491856307de11d242ec89d067e022c289855503260d9434e86d3010e022442e8c3d1f26206c20886250f0a3b541348e2e987b181c452485d8aaa144c1b2869d0da630f4208881b1f26217261ec62510ed30ee73d8e73032e387a1a0c08701160b441a04911810e02243cb48b18aba1474439443b8876454a453c80b07852246043808b1c9a066c743484d87320eda424c0d301a202341cc80388f0b224442647338c4a2442305c43d0a7d099e21e861a82ab099c3058155188a235401580d10292034c1c787850e660d0c42a47859332034c068852718861ba4373857f0cb230ec046808b01123b5c7758eed1dde3b0477885890c262562399c14d1161182e46a860b04cf055401580d102921ccc133852713311cce375899884cf0344015814902aa099a248c6d3011602241a98cb90e650d0631b827e84cf0d044cc415589222354622815504ce21641b788490f0a30dc44e88a704862622453c087011602247168ebd033e39c2424c8d50c16099a3cec5370c311246133815511aa12443ce860b909222f2304c371114d124604381550dc6022c13f88d5188a21641b385470d3a1b4c069808d0112196461e8953131230fc3048ed90c16105c2bb87fb125615742b18490987f022461f8e79029a3ba261fc089010e38e40cf8ec68c131b4c3048613083216fc1a982e3117930f646a8c451877216461bc17512a530c613f80d301920b7a133cc4504ce21623cec6e3010e022c168827e8e131b4c1b28c3084cf099c0aa80d101a60e643ce466587ce1c24332490b82ea090c76a489182ea252241dc83b130618ac448483b8c3e1894449479d91621e16370915a8c8f17f42fa887a86231b4c6184267988a034c068838f04ce242c41d426782aa151c371869d188a23543698131010e022c17186a9186e20fc1b183110f0a191c3c584110f3a3e341d282ab04ce09fc41c4c3781a2034c1c7890b810e22c40a68c3b01123b7a458c08701121c1e4858c3682ab311442c88d50e0e053c0aa88b112a51c1e3838952921730f473e819b1c7921261b888ea8e0f034401581490e0e21cc62288d510b205d4424890b125530de61f8ec09217145448548dd86de311a424c0870112212473b48b182ea021c0448ebf1c5e067c73948a380960ee2424cec5033e38da383c0d101a60e6438348438c4a22d2383c8dd011a00e40a686e5076a18740958849029a045434e8c4511aa1b4c383883b1152228c1b3854f02ea126420b85390aee068c2a081e50ad6166c45847078d3a1b4c09882e30d5230dc421883f0a960d8c1b88707078530de61b88ea9093053462288ad189e212246ec8dd1899313e61b88e0989b053462288bd10b230dc47586f112c923760a68c4511aa022409588dd107622a445681750a263b140f28c4f114523764a98585189a21640ba8c4f11ba311a627c0d3011a022c04486ef125619642898ef91dee3b6c3098988989b30dc4218513188d312e01d88e380ea460430848dd91ba144c4714c49810e02242b081b4988f022c0448ee51e8e0d347b04c45810e022409181b098871ac4363482f905e0f0a620c931095930fe73a819f1c6130f60ca81971c4130e60cd8e40986f021c61c8c37187739640cb8f089873022476f8c3786e2235261ac299185d30ce02980ac98631894121840721ea0d3a617c1f7045d124607a8490985b03f40b74bfb810a11e43064be781c603a46ae4be383a62cde1ac81889633019c58c4b298ac2147424e8ff4921f167c2d748ff95ee036c044836091db23fc47683df121d23fe1f083db11fd2c9e7c9836922c92c861b482b91f5d2c6603584f8962714ec2214b118e8e1c8404e4b0f838a03f40bd4b0785360b5a580c29b072d2bfe8c0809a95fb161c20b4727808a1c9a57bc08b0542036a56cc2a504592b5631883a682df017c0b74ad384ca07c48ba4ad180b200da567c5a915971adc34d4a7b83a204240a44a7989be0b1a1a5c35906950b862a8858b0fda1f3421084b281db03b405642d985c2033c16c4a678ace029c0dc4a2785360e62511c7230771282e2968fd8940b15842cd49f9868645324fbc55d0dc927b62ae88009397157426049c98dce1b124e0c103031126fe3468ffe8c2b18543f649b386de0ed24d7c2a1072d253e1e6830a87ff1b9c37243f587ea00841ff494781de02b24a2c3c707ed24c62ba841691a31ba437243418d620d02464c3ef098d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x57a2b5c2170052006425c846907ed0ebe34c868d0a01085e065802900320ebc10b856b108a11a41fb855d0919211603580650fdf1fbc6f7842d1ec91fbe213841f1bd915ae10b83af00d601947468df31ed625542118f66842f0b842b58b19075e085c2af855d005200641fb884505fe1fba433c6a70d7921161a189251236145449c47ef80d601946bd8e9508463a4210bc3af0dba1b8c065848d0dc23184231846f0ace158c23484510a8e0b842b58b1900ce01941a1833f10ce085c3f784d91b22108c75b47ef925a246c422893911be1fbc0f2858e90cf23dc492891a842f01ac034806700ca016c7088eb91e723c4c7338f831dea0734072847901fa085a1d7c8fb10ce0eba001c0e7046e0a14306816f0e1e000c0394867885210c403582ff1d290ebe47d806b075e0b842b58b1900d2019c6168f6b1d5e3ca47aa84d9046e219a616c06b05c215ac58c806900ce109c7568f25185a133c43348fb875e0b842b58b1911f63224212806b00ce01946424c8981961234035806900ce019402d8de91c2236446e6847d039a10842e082391c1211842368e171ad61aac07186f891f70b842b5806b00ce019447d8e111b22136458c893a91f70b841d788fa885710942158e0491f715ac47d86ed0b3523ee2b58b1900d6019c0328c891bca363426788fb0b3532262b58b19099a24ea47dc6f111f6219a642cd8d1b6e133c2c4892c875f019c032816705c232141d7891f01ae032c3c082de990f10bc2188f7e990b247c2b586e50b363132633c0cb08d6319c24749258a1e141c49244e18abe0fda170c2e100ce01942708166990717bc4384c778032251c637c6370dc9138617f84e098af06fc0f649558052006423484bf07ed0b8617084e100ca25542c9815b1be9255e372891f80d201940148b0b121b001c12748ed91da24341ee891e92ab0b84270859300d610a40ad8f6c924310846f642e185c22582270c2e109c201940358d771d2e03542188e950b2625f44ae85ef0bf6255c4aa8c6f0b01138621484e0842f065c10b45dd8b260582270c4e10bba25f4291c6b10a461ba436145dd89c201940348d7305c217744ae85c10bf6255c63789548bbb019c032852502c113860328d7d00ce05842c9806518ae35f2170c0d500ca16142ee8c77124235f42be80651af601a46b98d7d00d635dc01480190a42138421085c11aea0fec61e82e099031ec48628fcf2192002c09a49678b82259c4bc492198ee16142ee806b00ca24846f7815b1c2131de2c2897d01aa01ac03385030a2e142c49c857f09f124864be8c77124131fe2108e0c92430bfc03285dd1be601a46e1897d0052006421085c11bda12f429783fb18de0b86170892092cf17bc2fd89668deb020437a4c4f8fea1c3a2eec5dd05fe313a63bc5170a2204ac4924c5f8dde25622eec42918be032c03580691d0a124c2468c4d085e08ec74784690bba3a6433486e48bbb01ac0348e850c8216f443885d98bba1a242ec4c758ac621ca627c42900d6313c7b64c7380d601a411d8f24842f01fc01d809d0e3e1c6c828909d0c1a01cc10b813280ef067c03b4c7198e23b0c0cd8e3e98e3067c0ca8e32919312742b188c898df1ad461e4c678052006431a863307f131961e0844298c303540128fab0315317e06a80650afe098a3a6c74d1aba066c6ca474d833e06546ad4077813a1d3408c4005802a001403b4c5d8b0236ea62dc6330b69316616883b898af03542c0433b8d660cec4244c558c761b92629c497095924d615f83a88f930ef43e448fb91be0afc49a48f791f6141428888f691f723ec283892c98a319642ee497d868601946278df512fa313c033806b09f23dcc7b68eb1084e134447b4c4f81aa15fa626c0cb092618d42464c4780ce01946c983091c0125f61a18c4d01aa149c2c0897d188d313606b806b00d21abc36285dd0dce19624bec90912fa102449d4c4780d63db2622c27305ad30fe7fe84ac987b01ac0348c378b46176a616c06b00ca37bc11b8f508df30a143fc46d7850a1be2110c6d704412c961de841f081527b61528b248edf033c32e464d878e112a325c0fb033605f221dc28901c64322160c2010459060629d818085770f5434d42b58516089a126c0850c2607c412686f90442192c3b182bb088e1932126c2b5049a1dbc86d8447232e0b0432642b5856e0ad421d864c92cb14dc3ef474980ce01940b041a58e9206924acc6d50dc9254e35c869a928b127c1fc4941866a4022499c6df076d117e1b6845e92571b8c0da81b3009e02b23fec53d0ff9248e2da80591289117e318809907ce14c422f491d8c7a029c13f49018c5e0da4159827091bb014c05848b59ed237dc2118f6e915b370c79184231e4922ae78a8f270c263cb2454c97b0bda21fa452c8a504d20d04454887b12ee17cc48248a9914a221430285ed120122961348341114a1abc4c889990c062212452c26906820cfc42488a5131a21ec2fe820d12d9229613488a50bea180c106886e914b0cfc424826910fe21762fc820d12dd216635788498dd61b122c6c6eb0a561b1a134c8d50b1a09a44cc41dd837a07722c6c33f0dd61632421c6af0d891e161e090668e6725942b689528e13034c2dfc02d0459124634c830086ef148c6214269917a0554424833f113a0ddc622849110b21c2413489ed1281) (ReplayFast.packedGroup 6 0x378c70584d9001d0dfe429847701961234626846f01ae035403480650842371c6da8de30dca17040df80e904720a141d6877b06fd1b0606b80d5222600e2145c065005202141458b0b049d0a2e360808500ca0a2c23386fb8842381a145c0cb05151b0603f806508423592202c739080a465a338c7550ea242743068405880a04d22eec4e106f60054001891f019601ac03480650b0e19bc33686710bb231fc2ee8597091a31842b3846f0e9a16ec42545dd8b0e247c3c045878196123c24985870b2e166431e89568b0f035c06582da89c310a400a42e1819600a400c82e087570a24306437b800604543a4421b833e065471b41338752163c2c387a0802f010403f80f9037e21b4070871f0e36427400b860d043604ca0c6cc67019611b4246848f0dda138437241738b32165c3724077839a136409a406f85720da41d44015802a000c03580771e1a05cc783806f031a01ac032824b019610c4789828b90a612320c6c06b0d8101be035803d1c7e037c037818d0e3e026c13080d7019617720c6c06b1c7e037c0348efd007a0632037c06b1c7e019c75080f900d23bf401e80d701aa032c012819318e206241a383ab1e1e072c14883090f6e1cfc037837b07360b5c130827305163c121d5c02501aa06241a380d7019601ac1d58be31e0a46e4145c06900d63bf40f8828b01be45d43b4818da0a208ec0394173800601ac03380771d4203e40348efd002a03540128173050a1c3c88a908d0f6e3c3c0c681930df638fc6388be303123c141a38ad28df7000c00a807700d606340c980cb003202ac360c42f08da3c420c6c06b00ce3a8407c8069031a3bf22eec33f05ad11260018115108901de03b81bf00ce01ac0e18ebb002a000c03281150bba019c03580691d4e039401e80cb091a1144217823b1d6a01cc23687111c4e439c4364077802a000c072803d01aa032c03580250e6a1234626849308a201dc22486c10ace11a40c58c71085e035c06a806b00ce398c75a8ef310da03e4382871f1eea42743db46c188a2039401e806b00ca092c02d86e50f0219a4217823b00e61c3c38890e710da395c7348e63050a11843fa8e648893032c2498c4d091a11b4233846f01ca00f403580650496016c37286690ff20a4c217823b1efa313c03940778196123400a806b000601a479280771c9211b42178f3480ef019c03580691d4e03e4065848d08a23134072803d00ca092c0cf886d00ee1c7c39084a9213a1bec20e84491e7207a4265852f12fa1b042b686e50ace211a43cc19f207a21b23fcc42f1f011cd600187f90e6a01ac032824b022a019c0b088538b2e23ea39ac0150006039401e875520a201cc08a806700ca1f4c39a81610a5a181c42947f98b0a005407281e90e6b03540c9802500d6000c39a818b18e11cd60c9806b00ca092c06580190156157c08a806700ca23ec0b0401580d60194125800300ce363407c80150ff238446db81bf026a42743aa87350b2e21f4070887890fb165c2c2806500d6019c6c681bf049607a40cf887991f6359a39ac06500d6019c6c68003002a36dc0df80f9026a1ce4032806b1b6e032c246873510f201040228d6708da381243cc45121ce019403580671b1a03e40348dc900b621b46b3846d1c0a119c4388e0f1bb20efc1cf486d833e21b2438c0cb003209dc054473588a2412c873806500d6019c6c68db701f2064c4388d6708da1cd4702439f810607c41cf4871808221b6070809c8ff301940338503022a05823d5c04103360462270c0290032157427046d7833e1d6a00ac0150b0a019403580671b1a092c0018115005200646db81bf0e92165c2cc85290a5a1b5c24183f718ee38146b38045033e03840f487530896439c707845301391b5e36b86070c0221e236bc98b0c0a21f210bc0e100ed005662680cb09261234032806b1bde019c6c680151c22132c1a1852f042e21f42fd85ef10da21c41f786f8842f01ac03280691b92181c2f9823912f2379433685d8802b133c285850f12fa2572001c06b00ca085c00187ab123624840ad8d76801f170411c828501d21fe4209800f002a1b5a48dc7ab000601ac032891a92430194210815b1ae9246e4908dee91f7166437286df019611c463b848e91db032c247863311d923de033806511bf10846c547ab885e10a4001821700d63d940ad8e8e8df3168c2da456b8a4a1232170c2e107ed000e10b80290032000c1fb80cb05c314a424640038ad6085c0ad82e1000610a4032845108fa0354034806700b600946b78d7308d211842368d790782170435587ad1442110c29d8d710372062a001c2170006165c0358065049623da001c961042e0b842b5806b00ce032c246815b1cde07342308e9308f2000c63384690df214841f787ab128617ec4a547ab8ada24ea37cc06b00ca092c36086e480070194035824b019612340ad846d1c4601fc2348c670dca01ac0338e6f00d23a140328d770196124c02d86c10ce214bc74484cb000515ae10b80cb00d601a403281130ad6319c37c8def0f56124c63986e50dce19a443e85d919051eae03281130f551be646f8c670ad60194089821705c210a43d58065005200641fb84611be211b4065849300ca019c6c381cd00d2370c23e811300b6170435587811bbe2f9c11c86f891ef319c3d548df842e12f4422c06700ca)) (q (ReplayFast.packedGroup 6 0x156c4fa4b5f8aa615544f04b1985663eba4f2cbcf0a9a2e724f1c9e30a92153c4f249e3979215544f149eb8ab227aa57fc62d15fb0f844ae49eb8a9615444f54ad3845a176a54cc6d51f5528862a58557175127b624c895c93cf0da420b498b8a96155c2a88ba092fb152c2a88bf692730bc41b0893903151dd60c58775060d201611f880492f3155c1f349678bfa29224b0c6b7065904f6293813c92bb1a846204385870a23fa3fec45d0ffa16ba201c40307850aee1e982ba92ab18844aa464581ea0b5a201c64508050e0e17883830631255e4ab862f0c5a2a6a4abcab70c622ec24aac6250c462a624a5c0510155250e4f3855b173524c60f283a6896724c4259493b8daa0bc4567477583161dd249cc2f1071a0c12496c3d31615249630385ef14b124862fa85f71715242600189088feb1a9c3fa491f80662c2a47dc0d911f520ce15081d307291e263c48832923705ac0da490f894600da402c621100919fe35a84f68cef1ac427b46758cfe19d433b861b12ca151233fc407108a3fb433f48fb84be00d458548f78d2a1a2427b48ed87b216d246fc1d10212062a43ec5a310f9231611685d8913f03d416f487d8d5e175243cc50d0a2e2d7a438c03705f221b6252869a90a712643fd8fef0959212e6028c2317262fcc204856d1f0d1fae7f687ea908f10140b348458d9e227a406c6270831068e0f281a28c2b07942c7861503451fe628885130a0a2daa3fac50d114d117e2ad845e8fcf11dc3f3475981c21d6200bc0e1002d10ee03f843a8fc303940f447db839a1f82201c62108051eae07d87aa8f8f10a46434181839206023dbc0410fb51b3614686cc8d57018c35547a183aa15fa3bdc1d503151da6020886c8e9b1bbc62c458d8c42243a1a2c3450b191d260eb89ec8c23037c30845c7810202146648fdb198e020c65d918f196e335c667868f0d0e171a39ac6d5031e00cc82f8b0b03a600e207fc1d501fd0dde37483768e0b048c4a046fb83aa0b2236bc021089519fe33f85448b8f171c2ef897e8d83137c3f9467183ee08b2334c6a7101a3e2a321c29904651776080801d00660fec63a83f8846307dc11845878d2e176a270c699065911261758318880b1d840b4422181de02ba002c00504410ad60ed857e83e307c415a440387c2243a10dc21b18723b121d6c55d098506362fb818c86ff1ae435b807886f72e1c3218b8c86b71adc2d185d485c30b842f4860314710b8651e85ed17090a2e1b082730cc1085e0c68b7f0c0628da0c6c6050c022972088c5e10bee17d45c240278076009a07fc1110725035607587c6818b07e410840738d360f2c033c5ab006d01961b0839880b707fc1ad402781be2bfc03940258dce0d0c36240158ac21bb4637400f810203f40e2906680070dec0338065001e005400184291b01000e00a8429004a032c2468003001e019c03280271ab2067c0128015022a032c0148c4d0926016c23488de80b7019403380691b06085403586e50cd217642e0884a8053159c0dc4027801e00540328067042a063446f4025802a10a40338065001e085400a817318ce23da00cc54b093212b200bc0410dad003e1bd800308920054270800f004e1b04012802900320fec294852b0a42005c02d80f901aa01940c68d691aba021423b80ff1ac20a140b784d90afa35b202dc06900ca06346af4017803200a41fc845107f612a407c806900ca010400b82171b55005e047801900520fe422880d50196019402d80171b72124c23b83c1018a0a2c6d78be706fe073462e428b80d601a433685d912cd031614282931b5e19b46de402585161b04170845108d20fbc0628024873f2bf42c74025808203e40348065004a21e46d540258082023c07c806500b6005c6d78db917ce0a1423b83c106fe07340e281cb1b7636546d9859312fa14bc26580250f5a1704209402580ca016c01290e7073e02746d6819317c50dfe02d80170082023c03f80f900ca009438184050612439c1cf8db3013a36b40c98be30e99005e020807f01f206fc070801710d90a2e36080f901aa01a4032818d1ad235746af808508ee03fc6b0828502de132c26c80d71ad903fe1708469018b1e042c34027801e009c1bd40178e3e439c84e8405026a03142018016804f1184170400f801e00a4585400f802a0dec270828b0bba000c07c806900ca016c007802708ee0f0407f8dc71b6a378c6fc8285037e03a446240ff81f201a4032805b008a0dfc6d58daf1b660a140e587b706121c0c39c8be720960e7c07f8dac86ff011407c806900ca016c0df837f1bc237043db830905221ce4381904b073e03846e98d6101ff03fc438437f837e03e406a806900ca016c074837f1b8a0e84143816f0ce2132c26c81ed1b9e16142be437f81d206fc07c80d500b60a14381816f0996136462380d78b261602013c0650df5003e00a837b09c20a2c2ee800301f2035c034806500b6009c0078db91b96381c6f381bf077a01140748285080a41c4873839f1bb60dfc1a582571b4a0d1c0ca8b0e86ff098413b87db1ad105be0df80e902dd003e00a83c108ee1124360837b09c20a2c2ee800301960dfc00783ad0919003e36080650b2e164c2cc8529001e06fc0e68dba801f1b941e08477001e0eb6228842100d2019402d8dc71b6a005c6b2400f80d201944768dc71b6a) (ReplayFast.packedGroup 6 0x2acc34e8193154612645b58369112e226c53986a91f26202c40d87dd0f9a1a143fd84af00320b94173844107c60e743894c93872e0aa415285d889af135c648d0010006306a26bd00118160bac05184d6990f128c2d48ba089af40045e984d698ef128c5674bd38c5e188456044d7a0022b248008bd31852320c2a8869f16a20da41f384d70b1a0f7c5c94bd3a0022f824bec5c50e35100e34f86cf080504b631a8a98814b25f45e94029825a02940144533811a14ca4abc61d1532255a61cc5510a922f3a619c56717952ae637389958d664062324c3690d3e10642dc86490c26265255bcab70c3e18943108ab897e3300c1af8bf0979718d41ff4bc18b3e18623ffc5b90ffd2ebe2a8854917952cf61ef8bb88f3b0f9c2cf879c95572cf41b48aaa9757259430b4b69806a129a576c43d08b1214e7f6835e900b10f41f0801910a61f440b58537100a0d82556c3e116d125564aa895680f31e9403c4a9b8afe13ea54bc2a70581279e367862513cd203e353880e94870acc20c8faf0b720dbc521826c952b128c7d64a158c062852549c36f148708fc40c49af857e2a024cac2b906d2199244cd00118151a9617580a3867e4532001c0a300062e343038a688147000c8008c288007000c051889905d6295436a86030d4a300a44cc0a31043400460240a3a002000c44c88210145262e3038a489043318437781ab10421804536491789461a6a410cc610dde181c0d5ca3f0c062e42051d0010006226405181ab175e2ddc5e9843d07b6145400c88530aea05ac410838311db3e4c57741ab977a028c4c590010006226417586d503561a944768b991492180c5ef48ed8c0e290a0d5c2eb0daa2d9c5ae8a3f0a26180c5c886ef0c661b9433081ab02d60c045d583330fba20964128ae69133028c6058b93132a2f846198549173226bc5e146a58dde18cc37286610356455a001c6a5122e000c5bb46a58d4a245c051800316cd1a9648b86a500062e32352d001122e31843798ab30d4a000c5b946a58d4a189444c89ae8d4b1544175820f187223b428986a50007000c4d7c2eb0c7219840c3820f1872321c2da83eb1f591a963508c9107862ee440583d90d4a2ec45c348ed8aa218e45a88b931592265428888ec922f028c48b8bd3122e2a5c8008c0b156a2d0c1b48aac922f028c4c590011566245c5498be1154a2d9c59a869d0a2e2c9c3828ae8922f1a84051898b20022acc48b8a95180a2d045b98ab10a2e2c9c3828aec922f028c80082eb041e198454d863302d6262c61c8ab3177a26bc2888c7716662a8448b88ed86d2321c4768bb895370bac330816b13162acc54d8c0516e618046014a9b953626bc63b8bc30c022f024d7c6a1192226bc5ae45419fda1502648cb2f06d22a424d7c9af080e3fb45d54c7789321a8422883db0a2212b44298575177a10f420b8b4b06d22b0a551cb4106d22ac24d7caa317190cf619e86c886330d844d7831898b31b7c1dc4bf782d606ca5e4c679114d2e560fc8c769317262c5ca4b99893210f428883db095a116429887d0954714441ed8bb895272a4c318862315452a4e5cc862515252eae24c8f9a972f007c01a83f6972b2e5c2a9854917292e5e5cb854d17912b2e2d18aca95671b3c62c4aad93162ddc5fb8c910a2a2ee254acaad0c46189454a4a979566188c3128a9695672eac3188ab299232ebc1ed8b76990f169c2d28c86991f2f4c28b8b6697eb15442a58bf4991b0acc1d24c33985218945644be98192124a5b4c49712b921e6044802319151fe65b487f910f230ca429c54b10a52f1617c830496d32f145b48be898df15245e64bc5978a2f442878b6296d3142428a8b68989f3f2c2ec4c39811200b461647898a921e225f4cb750a0e2fa2619cbc70a162d92051c0a307e60fb41f78565025e0824619478986be15b43c4492d8d3a229a3f5c5490b161fac2a140a38aca24b464686d50aca31bc31c8c4f08ea028c249492d825e159461c892d18c21bcc2b28125098e1a647f8492d925a1594646c1251873131c3d4849f0942083c7d680cb015a06e2496c565187204bc49684c699170c64183808b05f13226044808b060d321e17c8037030e30b2619c7a9037206cc6198187019600da17cc2f705f200da3d4c0890f5132160dc80eb02c1320e36886cf17fd31fe21e8a9c98ef0a5c12c4c73823241340f44c71880e3fb47cd4bbd977a188c3128aa0977b2b0c3188bbc97471b442038fed0aca0d7c0b58ffa953b15b43c48f8a95372a6c31186250c3e2a7255fcabf0c4a187c5624aad955a18c45d14c398c66159423a85b50d2a1a5c61c866098df18cc1ff4c679f96176a630c6391531313e31c83ef189e16d262ec2a70cb131663688c009827305c1f08bbc97731b444f643a988221e6c1d443d587aa16d255fcc250c562b0254dca9b177218c455f4a9b8c5218ac54d4677893a19da5bdcc130bea18045bd4c13982617ec5c44ab798b218ac3138ab698b3304c3178abe989f0f545854c4d809e02a2623cac30c5e305a620c63712b1068e2aa81a28c2b155430a49398ada2baa33bc51f0ced0a6614c86728b571adc2d5869a85e30bc449c810306c130e60d484c6985b0d8418c82a104b12f9e29084f697c72f8c2a4855317512f8e5d7854d17ed2ec631986f897431ad434d4b6b8bfa28aa5afcb5f175e))) (q (q (ReplayFast.packedGroup 6 0x2f3683887109793076c1ca4bc78d6e176a039c20d00e52eee2258038956f2adc5a84ba9889a00e25cec037030e322a48bc6b9122d28961078a24970707dc4124b1b85d22b3a136c24304d90af611282bd03e92c162a48a9c90db1b443698b1a901f0fb424f84c6823f1ad4436407380e6047c2e747e7811a2c122e7c12303710b0630385ef14c9032e4078c4e80e715842b285130c662e0c2b3844d041e2e742b085650dba1b8408f8889091a19cc5d480c90196033c06680f31762168c1608fe307ee0f2c0398393078a173c29781b105fe1f9a5d7c0cd09192ea6246876f0ce52e9e3b7848c974701642da4b9d8ac2000a5ccc60714a92e0e2b3856116812dae06c905a96970d8c53f4b498e762c1a5a0c0f509192cfe3b78782857b40fc15e8265044509760fc825c967b0bac1804b3984863e92599c0cf09192ca60e98392964f3cec70b82371eb12c161e3803690172f844058c0a95fb03e409a480b98522e4c5e1880b1809097e150825e95eb00d4018903b12af2c2c01c411f810e255c08f8ac78aca04bc263849f1587128454ac9091f59254e4a9895515292af61b48c8c955f37cc7aa82371e51047e106811f041e212a556c1d902c1288606685829097120c4a343e38286209445f82a5045d060e154865c823f2abc2b38aad12ae2ec4043863312123eb408f85b50d2a1a241858a210366144c0b58109030615fc280852f07c6181c425496792ce2b2255bcb2b06e22be2557c051041a251a4a9c2e912a52ab631989570b4a16d2555c4211c21212e2bd884a954f1a3461e82f885831a34174893305820f142ed4aa586ca0da45824a259f5a24cc5124aa38d6e225c34d4a25823e0c02510cb87147e17c45c94a1b970e17c451f49e5878a24ca4c2ca1b144a0dc451540a5987202924b3cc2904862caa4abc20d0dfd255635c886c92670bb41778036912f0bcc44b46ff80a61bfa47fc1d902cd2346468815f02820e4a468c13f02bd225e17a803687c7295c5288a6f07c62952149c2a7045d0936149824c9017188c5cc47e79cbe3d547b88f291ed637cc07185c100761f9a289c80b0a26323a425c84b1815209635c900a9043231c297480b97262f842888c0a8a2714542898b7686a70d8c1a947f58ac223423eec105020e1a6a232c4651e3a08ec6ef4485947a291c2838a4e85c30b8451d8b830be22e3a232c239047a370a096c561100100a6352870500061f741738028822311943724029825a121480080030ac200a409181b30fea08440c281fd03f2202c40c82a90222203e35a85d6890b140c0018561090a00a409181b31f7e29ec0b0480b872e201640b88188ecf29ec0d94649819e03341cb463f891223fa173c5fb0bfa17d451d412d825a1c141734111822230aa173c2e705d604bc3308003165229ec2b084c920260582173c529000504b617580a305d618fc1738bdb00061bb4096895715862d2c1b48a211802304c5dc42e78c7e0b9c00186ed025a19243b3862106d2100c402854b17720f7c5ae480586d22ea4201c6210aae100a324c0030dda04b43248b4085cf18fc1738003166a2f3c55286ed025a27941b486ed025a167c31086cf0d3e279c2bb8b9d087a211411f836102d62f242a2463f956e18fc1734767956220145504649900a2cca31fc63f0c92152c2fa8c028c9317d444b8c028c7f17d45ef42e785d60b9a1c2c3e110410b9e00185610daa0b9c32489551016259c3b38ac1130a2ffc24c880f0de20e1431f480f99062094407438589121bc42b086d50dca1e044958933030a0e123b3c2e70c92202c3b3896785ce202c5f0463f8c7e1b92405c5230005192680086a517a62f843248ac116922ffc1b4854b17720f7c5c5464980061f745f08c05093219223eec6ed02591d9e602880517850b9e3b389552002028c6418be1104a0b9c3ee8c83178620144078ac085cf0b9c4054767a002028c3b345418a82101a3b3c7671851229e00188998dda22623b3c0030daa2fcc5f084970c921bb43b348998ac22562324cac916a2320c5e9869f000615846158c050a96279c2ba8577095e04540d9816b0c92151244bcb4f158e2e441b48b3c904b20942a5854d173520965e68557174d20861ef8b5a901f2f645a48bbb06d22bf2405cbe5155a2e9a3eec49909362f1a00cc48501b5000e00c8003180e000c00c8c1705d61f723fad01d00b620623eec0a305d61fd43ee8ff90032000c5d747dd8fba3fe43fa47dd8fba006400186cf157a1894382880b15e21aa434e88a70a262f5a405cb4506d22af23fac01900061fd42a48bf88feb1f743678019000619840b5880b101e1fd45f5480f8c4a2af23fac69d0fe9202e55583e316720da455347dd9922006617580188e271bbc7f583b88d0b1b3c2a68c708a871ad434d80678b52019a172c5ab006d006617280190bfa295a26bc3e9098d110602c83f9078700d410842e580322262039c6b500e5006600c82e50cc205ac1e183e31ff217f452843e38a1a203a1e1c2e50bfa29521cec58d087a1fdc7f6854285cb04bc180833f20020b942a48c0485cf2cfc1b48aae85cb40044108bd305ca283c2ff8a8e85cb3fe434f8b5117e60da45d140198146135c001896718721c142898ab30d3a00645618b4b15ea311c59340198a262acc34e862100320f0c2fd8824803319840b5859f0a26) (ReplayFast.packedGroup 6 0x241a0ddc92712de2194017801b07fa24541f08907084a38220c0c55f0aba22cc4c3417f81a2160a049c07b011a022c04480931b32376c6c28ddd0a760602049c09300f60344015817f0376324c0a487d9133106ee04683171be105fe03d818110ca034c068802b02fe10f40dd81490d6e0c5c19085d90cb227244c341bb83760606068802b0302324c0a487d91299060606986b7062e0c842ec8659139225320bfc865078211dc03d85b701a200ac0bf818108861eec8628c9508261034265842102920c0c19081f11b8d06061e084770b6e03440158089037605240c087630f6a10342108da10a76382a0ddc3c108ee16dc06980d1011600b404484cb0d6a104c3d990430302019434b8ad282ff219403d85b702fe01ec2db886501a60344017802b0036022c04483f907f606ec3d99043030201940a486990d1a2f9a0ddc3c108ee16dc06980d10056104c2658149062e0c842ec865909061ccc6fa418186060c840f88d970a76373a0bfc3c108ee0344017802b0036110c3dd90c5192a104c20684cb084a05241fd8303064207c46e6852b1299024e2db8865011a021c017801b011235fc6ac8d931b1e14ec23e81c90782024c22187bb0f7a43143a38413081a192c26684211ade36446c584bd07f5024e0468d8f010e3564017801b012501ee4328063011a021c03e802f0036022c044899919c20c1c6728ce3039e06ec6bf8d591b0a364c6c7853b08fa0f0403d84430127114422983f91b1501ee146853b069a1efc3de807b0eda1d1c397818102fe024c00886cc887303442bf85230b0506ee67088c5060e33942db8087011602240dd8d6d1b4e37741a684390f5a41c4587819b05fe35f221cc08d1c320f0423b802f0036104c20684d108422f5c705852b07f506ee2db808d005e006c045808908fa136421c8da51bb60d340dd8413077a381c1fd8677127d06ee044808d1b4a021c3d6907103762c3a21cc5b7010e022435587ad20e210e43848d5b069a03f40c044398d561ec421c84d908fa072c045808921263662384c5b70d56431423e81cb00c6034c03e8089051a313c86480e31b361c248ac85d899cb16dc04680891bfa367c6718d89189e3802183c08b01120c1c0aa4ce38d5e338c37485930d85338e068857e989f071407e84d9189e1aaa462c6af01a600b436286e70cb22312670c6af01a60324043801b011600b419d83370d8a1b7c37382df04fe084266fc6df04fd1c9604580890e4932a607e87db1bb92526449898304862332459c92712de0234017801b122a0ff41f0843d1c0d219643288b313310c5606980d10116022418a8064916702246d1808b1bb2023470780d301a21abc1a1894890cb260466f88b30bce179443248b39952034c016886f045e372410c83371165337e4b785e710fd337621e894c995302246d1808b1bb2023470780d301a233744a4c6c50dd21b9c32c857f1c2a32a4309894899bb034c01686b30cba08d470a85bd1b91336e31c85b499b3047409f852102c91ffe1b68555082116be31782710ffe16ba308d1810c21335e1a08268839b03e40e6813489a7134c6484cd581de123a669d0e70ed13346077846d0fd1190e3298672846708cc3218672999f040c3bd4ccd8da60d8c7d7472d89be0b0a136c36504d9080634d85df0402333200fc01f0e593336152831b863608b2665c20d05b133262b183ef09812f4e5e98036826f01740738283026d331e29484c898e703e40df8c7281d7011c0754cc580a2251a661c957078e00e2418c49d10613306458855d0a3a32ee02b84c0981f126c3054a61997629846074cbd8aca131a65dc19f181d1c367c683710e1932e63508559082132de65b8f370b763cf265bc5c10b7a3e1265acfcb00423efa60fce251cee065c73f4c0f9c7606547174a6183363afa2f6ca610bda297453585e114c529866078a6114b617a452c4a618bc617d45304c0f8be217f43018c0e8bdb307c60c85ed1821307e2f385f9183d32ce2ff8c188b7f16fc06d4cb185fe0ee2657c02f07f132b601d809a873b15341ce4cab81fa04d2654ce130a76383a0f9c73503e5001611d85c10009329e268851895bb0f0423b840c93e700ec03a49a38d521a9c56e4351819a123a00ec01d13450b8e1718350936f020c0408e2c934700cc1fc429f936e268c10c89f283ff07fc14f822c994b0ba419980550601162e240858a84670a9c11948678286059a385c70b10cd328e3f2889710493286499803702360c025c1c33713911f962d484150bb50f8e19a82e917060f8a2b9c57302fa41c43f24c9f86720ec264ec33320110f8e19a83e28f3b1a7c3ce4c9b80da119264cc53b1d95325e1298002979b00f407d819501ca05f45e68074964b11f45924c9188ee0f042054c8f81f606f40be4c8d8b12070c3f04c8182121dea638c0f30b261232627c7b11f9e04d226dc49709b5311e26c8f2a978318dc37782d10ce5068e1b581a293d718845e049e393d6278a3dbc0e10f6d30f63598f9885ef0bdc182470380be1c0a61cc05f1901304e0df8afc980316a47e54bff857e3eba5f5c05707ed2f9629483ac97bf036432c4bdb810e023423a4aab8f8e2aac7044145828a0cb25ebcf870852386a5e9c89712a921e615386728ef3022404580d101a61de443c40eb81d602b25e7c5a507da16d25dcc54b1771)) (q (ReplayFast.packedGroup 6 0x210203ec49d174100ae007817f001e0c540158181001d00ae106883b00fa0c1c007860103760924015826d0e4a230a136c00f060e1b4434e834706ca090c134840707ce113c0bb826d0556198c30c868106220dbc64f402b860e01f40078601049208340dd860310761b4434e88d905720da41f3802b02ee09b2124c54b11e906ee0078601111d01f60dd830701a60344064808d01121c94106812b051a0b5c16e838f02aa0ccc16f834f049201f45508887107210f41b881751dd50926124888a869f15943d44333801e0c564c1860310ed01f6046808b048601f448988b7087a0dc47a4426f801e22142fe8972812f05dc137407d84860234043807d0116022415c80970c123d0204bc2431e863b4c7548e4d1e8210dc0e280fd012e0dcc1b8870285af0324069820d05ba1c94043808b066a1c1416b891310a2252444980991c9d0b5e19a800f0116180c431887705ae0ae401582431e7d0c1e00788f90c0e21aa16fc00f0e4a2334301886085af083442d41bb8c7206ea146cc9d0629092641f88e511c2236c4608243011a021c045808901323944716843d02ea232a123c6ed13ed086e10d8c1e839f15342a488f1090623f20ddc56307de2f6a0c0c9050c0e21ea0bfc17f10de180c4b6417f8c8e003a0b8c521025631d20b6c43d0c462eac29f400f801e2662078c55117b60f6461f400f801e00bc185800f005e1abc7e5852706861b2203dc63d1f5500b634686970ba9008e3158b20801f01ec00780f1004600b435980d30192021c0458b83066e0b7c66f86c4805b221401186b301e2034c064801b005a0b5c5c1833719360844117865906b500ae392886080470d0c01180d10192034c2df80f1011a00ac044816d02e21b1435881490b061974442823b1e563a8c7938ecb1e4a3cb42dd8c4e82e3034c06486e705be326c442416d8d5e272414640f186760c52007c0d301a2008c064808b011203c40b88c49001e233c001831b06c20d042df817f0819003e0b8887f001e0d0442e898c801f00b40698181045e01ec43f823b130e05c400780f11892257c11e801b01162254312824306ca0ccc64e80b519fe04bc1ad89270aa205b20c0c07b10fe08ec4c38171001e022c0c08341112a090c1998f14830321fc206898d0d6e17e461b896e801f0d1c02e80d301a2008c064808d010e022c04485bf02aa0cfc7938e451d963c9478a8ea301be00ec23b83c10492091c007417190fe261c03d823b00ba034c068802301920234043807d0116022447381710b7e22e439288cf02aa0e3c1b88f171d9a391c7988ea51e5e092412380df0076071407e84770f0905c638280f08127034c068809281e30c1c42a887f130e01ec11e823b01a600b41b380f1045e08b40dd835b0c8205c40c086f1039e2254312824304da1dc487a844f0c321a0419989b3069d073e06983410cb1060610680d30192022c04482d7112a090c79f8ed305fe22420b8c855130e034c064808b12be05c447381e5041a0b5c44a82431e0105c62aa8367130e05c40b6861f0c4a26341a0889482e30224199894d02ea32fa0b6c6410da6261c0b68665131905b6369834116722252078c85500f605b40c080f102e2021c04580891d92390c0cd82ff1d0103c604680870112392c0788ed08303021c0448e491d9e066c17f8e8482e301ec0438089085205c47158175129905c612180df00763374471416d80ba0234043807d011602247938e451d963c9478a80df007605b40b884770782091c124906680f7034c045802d00f6073c0c0822f08260c6c55c898712f6233c1068895048619741c144138302073c20686b31f322fa21c1c3830b7a16ec78c43839e96170478d431b811602243b54181839e01ec06980c906b6060418d807b039e0d6c0c082ab0872034c064808b011218cc5d8866b07b2104c16b833b07060ccc1748987112a233c1808625048609b408a82230ee61b9456587cf0a8e12d424a84b1124d060621c8181041a022c55c8725130e21fc46788950486374c15988e70666375221cc0d30cb2404c5d8431b841a0b6a0e7c1cf0636104e106807a881b22a44c6431b81a6032416b83158e4a22920e7c1cf0e4a034c06888a5071d0c1e39288ce839f01ec0e78307117a0c5418bc20d11390c561b889890116090c7a082b311090c1e64488d4839f23ac043808b191209a431d827e82ff1a342c3407b80f6032400d8fbe81271c941ca407b812601ec0bf896912f62ae44bb85f910e905fe04989730bce178443f86b317062642049c07b10ca05fc069865d01a600b411a808d1b96022c0498dd10b7625d20bfc5c11301024e6df86131ba101ee06980d10116022403d80930d1a1adc032409382fe024c098807b0b6e219406980d1011a022c04481cf060e175434a86970a0201941818315062e386426c893710d217e4497431781120c5c3098e1d189e36a218bc08b011232a46cc431590ee25ac2fc8982860f073c0c0428d81a631420e7c07b01a603440458089039e1a5c0328b831331073e03d80d3005a176c18d85db00f60c544e48998837725bc43f85ff120d060606986588127024c0bfc17f01a215fc2c184390d6a06042c9896f039e06ea0c0c49d0a3a13f20bfc0d1005e006c0bf84eb09c615fc21c896f129a06040e781bb07f213020f8c19703d1073e241898d0bee) (q (ReplayFast.packedGroup 6 0x6360c682e7042e2df43038a5a831b06345c78cb314d506360c682170bf228f241bc07f010a38d241acf9d034120be1598b4e90530acc15f8ac48d4f1a7c3508bd482531a9c0944825810601fc0428e50903b245c5e9411188c60442409c6b71005202608e84c490070ba48f44801829625021e9c08d07a617ba3fec56103650f4e1e98b1a8fe329ac50782b9145111ce23987e886af1b4c595418983a60d5c0c447ed819a124a071c0e313891fae2b68b6c8f2b250c2ac855713bd0be61c882f90631075e06c80cd03ae1e545b541b18ed606c23f2cb3d20120e420d1c1a30aaa20d23e7c7cf176618c455d47cf8c5e18b454f46298c52101a00dc01b195d051e2bc81468f8b1f143aa42a58c8e0a9427047c5a13a1cba071c0e3139d1d0e06f87428f8712744e547bf893a3ee44e547bd8aaa24c23ddc37105c5038e1b889b8816f010407180b68217042c0a4410f821e063a094c6a915d5047608e8129006d07c60de81f08013159400447b3837a2f322d6c54d181d04de0418136805316b401447ad8aaa204a3d3c47718c91e0e3788a048ac703d43c144d78ac6135a15ed06f05791e7606f89f28f0b1ad43f24779899a2c923b9c195191d1d8e01787628ee301fc4db476d893a33023b5c1d1207119d636886748c2b0dac30a424d8c5a1ff2030c06104991d8e00d87788b57154c41442f385e616aa3a3c5fb12491cf61e283cf098d1cce02a900483e303840f8472f838a32aa2dfc2651959147e0e98af685470a8c40b44e18d161382260c12b0b7d04ce0f281328407147c26082028e1b18dc3d347098c7a2a62381c40721ea0b8a366c6af10fa30dc355c2a70ce119a6350882e8ca31bc4511883c8c3714a47fb46198c7a256230bc36b17fd17d6377861889fb1ad427e45ef866a328409390088b9f0db404c855b1f4609c22c7c5a31741162e78a834d1e4107fe0ff881906c20a940e983968983127443984c100ae0fe41e2814d09f915be17489528a6f048c0b444bb972612e65bb850d16d912ce2fb85f517250ad615a85ce88b706fc0f442b58ac20ad222cc2770151113e22789ab06c626a2227c36906ca26ea035c06b13c9111e35084b287cf015c3ab439f86e22cba172c47916250a3e083890e83c705e40c1830483bf0ba458d82e48343040c0c54095809e02aa004c009012a14ac2908bf2812b00242b180950a562f0a04ac095001215742a38503034214ac63f8c04834314ac6054095801214ac6144009801212e45c686010bf617bc6138c1717623072004c0090ac6068437184b916ba17ec04a8bb4834310f45cc8b7280131574355800916ee1aac004850316e614843348b6c833b28fc2fe8b80801300242b184b9033a17ec5da419d8ac61b8c04ac5ef0b6a168c5db40098d3a2acc25c84bb0a8e140c3118095001217ec5fc819d073e0f9c20b85310aee116c2f78521032e2ff45d8860117e106761b6820d15610256311855d0a8e025422c845b07ba0264603820d1569025634e87c50a6220741f3836b168632744764009956612e42a386e30a06181c00485fb0b3a16d452f40098c0e17bc30086230d3a025422d87c30a62113c3f883e70c2e186c2c7836d06ce162c147808303be078c00440958c4601fc04c8095033a0e7c1f3884503be065c29b87eb0c2e15bc1478651088e2204397419d80fe06841b3819d0b1e1fac3f685710ade200c30b861b051e00263288809088e436c397800922e91aae4fe855d0ac627844f8843d13ea151c2818a9d0a4227a2342c93312ae1a6a2f0c6850bc217ac51b4685947217dc52c417d808603840cb8b1102f90c5631b83148d0318d43768f9e8cef18843ce466b85d20cd442f4665806e046c4a0466385d20cd44124313862608a48428cc312aa0cca325c55913a915f60ea857c8c8f1a2c34c832a8c330b441d944b18c6e18f4247406980d212c2304c0f50925174e24e8cc88b7f14844394587806e3e441f48cbc8aa32fd46378bd08a7f1b8436f8475015303bc054444381d2110a0dcc6e1037113960e981b0896b119c05744b183ee0cca253c2fb066510e62478439092618f44004445852e3112221c289219110e6247855f092510de0e18bfa8827132c7e5440d8b96174c34d438f81ca01d21c1c3630e190dce2308fdc863f076c06b414983ae0522086c069063e1a6c1e5810d1f22129a0e5c3bf088900460e5805f06120dcc86490f9192a004411343738016003439e424d88f609321a7c1c1050e18321a0c7a51f950cce1e58ad0862f09ec37f43158c6a24aa188ca6118750c1e5a38b2306e22bca16fcaf1168a0dc458f42d789ca137434d428d950a29cc1b88a7e828f051c35c84fa827306fc268813884df037c625413386d61554099426d8026102a124c36103a60c120c4c10f0311073e5748b1506e22cd20ddcb1715d60dc459d417f86d20dac4d6417b81fa1c7c38d8721213a01c420e8381212e05ea015c52d0a4e15ea007c00f0e4a2352007c17f001e00ac431860711b100ae0dd800f00560c1c34e88850c0e0acc0e7898906ca1b443128b3883770c5c137417f8056003c1a0817f10b6181c44741818c461a120bfc02b06821c94134870506720c1c045808902fe21dc41b890b10c105fe392800f0c0e240c461800f0c0e090c01583410e4a09a43828339060e022c0448ed502ea) (ReplayFast.packedGroup 6 0x56e0ad83b489fb0fac66d43ef8b4630dc1e28c6686b7154c2a48b530c022e9214cc3ef19b503062c380c1053217a427e4299833a1adc17480c1001e0cd4104820f05321b6c5658863079e0d6c62e8c36853306742d185b507b21c1410682990be215ec30086030bfa1ebc5178a07133e28cc44a862b06da27b22bdc0c10af6181c5c845f1866a14940a188b68af706742d185b507b21c1410680c1141a26945298a3b148a15641b686d1093215ec7c7895c8af7180428a8a4485330a64060857b0bd3180c2f88c208af70a6406084fd94da17a453242db81ea0b6a14cc19d0182168c007848b19b60fac10a40c1833a08340604147823a2f92060c0c109061aec0ce807304420a6408684890c662f3c00786b71762168c02c901309fa036c0a38fcb18ce0d6c114866d10561ee415e8684828f127428e814685330a641e4c20d03390a6635d819d00e6030414c810c867312243c84299801e1adc5d88059053200cc1f583c9078a0f1c46e893b186e077c0488039057a41f45a483890e250a662d1848306710a4e4d3836b145508be1178293053113f635b86530456175a19cc75f18b50306060810c8663074c38b4313929609fa181c0090a5d0b0600788270666316a125c56d1811085610485ee82cb0cb4408832a821b0b0450d40c18d76067403986331762085408680590b461adc0078165179e319c42a82290f7200dc415811d0e6a03020b2c059115104360ce8bb100b20fac00786b70b4608546338229006e1aec1f787f90a5e024412887dd021a0cd40b242158d6e06742d18bb100b218cc0078143042a2f3c24e85211062215454d81db049508560a186bb033a0c0c10a8bb100b218cc1fb88890f0a105449d822b09fa20845e4866a8607003c5d885a300b20fac42a824b08c2404c236856f04c70af4449890c8497050c35b885f06260cc210acbb100b2168c35b85b70c660c0c007833910de22f45e78c67045202443dc80370af61934661824f01ee098c7e5832104961f6c10a48bd90de2ec402c86331153003c4448fe30a5e1fe4048825103bd21be5d880590b461adc00783ef07d614bc3fc8c670452024401b82510fba327219cc8a91762016435b8633001e0ce44378229012222f45e78cd9006d22f65d880590c660fdc4448415118e22e65d7857e91532ec402c83eb001e215419c885f071222a23d4c6d50d0117ee1ed863112b9113e22785fb06ce0db453a4747806a00841084257806a095a2f1c7470bc61d1c3d48a36916f058c0b380491f6922ce31a867291531bbc007883d077122960668580913b1a6c36e84c29123224401b47b9905621aa1c5c38b071a036a0b0c7b902c1225e2ec8c010bad22565188509145d17ee1b5844e833b067430385fa912741f408945fb8bf6297a448ccbb0985223e37186e10ce5222e34a84ed178d221e0ed80da8b9f18c42e744a38946150a440c19d17251f0e28e87c28f07029c2b381b48ca3312432887828bfb17f444089d2910b2e042598b908b33157c2cc8fc4910315642a78b60873f21fc56b887f073e2bea43fcb0d06e22b9a2d6c9650b5921ee2a68b548b0f0cd42c347a98be22de20d2c1a50a89161e0959008898f131c2ad855516a9131e4eb855313a1128626384a1093e082c1028036836f159405381b7030e1ea410582050b0d21de09784c9075a01644a2438384860e0a43ac5c906151eee3dd8afb06d229da438c1d303650b9e48482e6903b242440e43d392120f4a404c9091011002648480088e672424399411d9212047217cc90905f1147e484851e8bdf24242f7465192121942332c9090cc90c4e4848312851f242414740679212019a2a1c9090a8521be4848ca28d0b242434241df9212077a199c9090665129e48484a68b0f24242c3486b92122a8a413c909104d21a6484887090cb24245e2486392123282430c90917391f9e48487e690bb2424512456f921215ba42dc9091265006648480188c7f242431f48559212225a389c9090e2521464848c8a908324244de483f92122bda37bc9090ded078648481e08e472424391483d92123faa27fc90909fd20e64848fb081b7242406d4037921200da415c9091f2105fe0bf89c706da2a0233cc95d0cf224b2325c12314cd17f62a5864a8bc717f42f18a38806300c45b447bb86ca0d8c54047af8d9e2e3239ec649091d0e165b2838516fd0fa61f4900c8e170cfc41e46938c72055a32ac6f10771179e31a882a84e3026413845e58dda0de2176c5090e161564176449186c61eea1a2c12f092232f2176c50918a500261a2883f1fe20bbc34c82ed02560cfc00484c700b200dc40787ae89af135c2f28c110bfe2e122f2c5f30bce2dfa26bca3d14ba17945314009801220e21a2c83f107214847f882ef05da04ac105803709ae1cf41a286e1067e402408583b90beb012c0af4345867e3fc4106868d068a17d40c644d79fe21a6441f812b0caa2f0417782ed041600dc26b8be50915195619f883f0d26195406687130cb11956095833f20123fc441c852121461954085815e8cab00b42fa86548d270cfc16582a9076100b634b868d0d261a642ed8a97005920fe095833f20123fcc452483982563fc434c84c3067e20e241dc0590f5d20e637083b9009605a2176c2ed1fe113262b284c885cf1f7425b8732842f2dec60a89211849))))) (q (q (q (ReplayFast.packedGroup 6 0x83410b815b867e1bac296899510921a347ff815b05160ee21d9d179203a0eca2f4c7ed203e124a2f1c29b06a20e622b9c48b17d212ea0c4c1890ae60ec22f0c6550e160b6e14d82da8253016c09445bf84e62e522b9c16703ae211a145c7ed144e068414545698dd6228a176c2a905d915465b987eb16ed145e180850f8216057a1bdc37b172107b607281ec8a0f143c21085068a1f375c70686131c0d141e7078e150c263762155c2bd0765077672d8f0b03ba3b82138c50f1ecd04a62b485170aa22e4c28b81290a0e2f82094c33f0caa1c2c28b85bf0ae60aac69586930f2a2f844ff8bf30252045410682708a0f141c5f945518ad2145c5c985690b7e145c2b989ff0a06145c385833f0caa0aac3678129022a056408986930f2a2f84350820d04e22e7c2a88aa884e3125c25787d102ee187c5e18ac906da09c22dfcc2b0a2f0cfc32a8c3d0a5a012c28b45698ad22e4c615860514dd15ce2fb8c1a8ad31bac19f855b8c120ee22a9c11500122f642ac8c830cd115461ed845e8a2f0cfc0c4870a82532cf409490dd06211456375833f1f922124346830102b60ee414d8c27171a145410682da8a2b0cfc42c86050bc1143e6f984231ed51426567835b80ce21aa0b0c35b02c113f62978f28810f022c0438c3089af07ac6e141b9814e159c31a86d50dca048c0dc42f990c20be401b41618aba04ac3b3816089930dc48aa44c79be237dc3098dd489830d8412481a087d70fac42d44bb870e2a520b0c5610a5213246428160884b0d1421244b992b620544274345868a24441f6885c895b0fb442d42f9830e21c417c444f846e3d32212c12f10760d120dbc12f036d105e2f184d687df14743df43c981be16fa1d6c911158d081e4888206870f169427e434f810220da18ec69d0d4d042e18e810a85331544405429380ba40b2101c6d510d1071e358820282f7071c0bd4291839215ca002c429000909ee3678676848f03a41a74011852200420b6c54d02d9086e644886483b71bb462041ab8c6e091a076c27b01d906260b38189029106760778312831305a4080816682ff2064124839682af112440c8185192e036a0a3c4990c1504a60c481d313820c02086c1d7076a076c28040cb954a2d2c542405b821a0f2402d87af02ae1aec0078147110a0a4c06581ab025215940978207101e140c54a81b30436061c354852905321eec496412982ae016c35d8147110a032c094815700b6051c0d5819d001e030435d888506b61ebc149817f134624b4281812b0aba0eb44078ac286b71574260419d8356016c0bf81470d76055c060888501960a4c3d7869d098e105c29e819d0d5224b425c850300b6030435d8147110a168c0ab86b5093a3f941f98553025622720cecae314e22b944da8adb033a2b8214cc35b10f62dba103c565025e203c56184c28253081c3018128840f2d642ad89d8833b02642d5843d15bd051e02d815701821aec007819d0c6601cc5d880cb179e0fcc1038209105606ac0bf8387028e268c35d80730f5e131c25d892c840f081c54386231515081e312863116ad04a64cf855b1459047631e877c80b7016c25640cb8b460a6203ec4251bf5016e1e4815700b6067406086ed0aba18cc5e78bb1001e082437285e9023a1a1c45883ee80b7067430380c10356016c2878517070e292a02dc1ab033a055c5d883f30c662f3c2d18299001e030409486d5154e01f47e5805b040e194c40b405b9f96003c2d180cb00b62ebc64988648253067435d81ab02ae168c14c80730182113c436838702522ef45af892c835700240abc1570356055c256c6010c0e29b2176cbdf07310a4e1498b890c4a2a3210dc0c104350a4e30f862b1515086e50a8ae482af067410681571492181c5b3415782ae06740608387043614542848b6c843706740ab86bb00e6086c0bf86070525086e060819d02ae0e1c5d883d90d7601cc176860704350bb609486bd10361f341768559134d0e1e1048bb100b2003c2d186b50aa60e1c1c88cc30d36129419942ed85da19f425643878daa2ec402c85a30d6a17c2176c67918a628243128a4c840f206433081d31925055e0ab8b6702ae081c2848b6d0182067431986ef041217a45d88059001e1e1419f8862840f06740ab8bb107b21aec039820704372db417689dc840f03040ce86330dde08242f48bb1202601642d1800f0d6a081c3c28553152a2c2c252869b043e243411c822482af262c0ce820d033a18cc0ab8c5f0daa2ec435d807304120bac616821b0d023f8c0c580d9070e201210dc4690ad1055e3038515040e1bbc0ce8bb100b21aec03986330182404c10485e907de17f4343815707ee3f8c46e83c5031e1764377866d02e632c410d89a68bfb1bbc29782510dca11a437783f7078a1764329866d175e21322f4d1790c8608b2103c19d1762016435d800f00e618cc2d180c10d6a17a410382d11782194c668867104fe1e148d2871d10d117a60ce8bb1018217a436a86b500b2168c00782090aa617c61e588688bd3067435a8bb100b20f6406085e90be2154c241879907ee330c80e87848be306744368bb107b21aec03989e314d21aa42f885fd125a189450845fd86ce0d944cd45f19406267450f862506da2ee22f4ca191402284c31283651772285a2bdc6370daa09fc00a894a8aa7003c016841510b5) (ReplayFast.packedGroup 6 0x2a3a1dcca3d1482291c5278a0f092e17ea1dac2b30b9d0db6152836c828b1ae40a243b396d6160a01bc059006d0ec662c827e82cb0ba40b2414585ea051215dc2bb089502a63a583f90989014602880a887330b0c3f9847485ef2f0c1f08be084ab095417b438581b219721b6c3950c8d0d9e7e6803686cb0264480410f85d6043a1aac49f07d1068e1b581a2867f03342bd41a58a9e069219dc20710ed05f60de817c82db126c0b6433986aa18fa197c49d0a422022190c6110e850bce0dd839f08120c1a177c6b504050b76327873e85430a843f842db865a053c4a042d58a422282164c2c911be13ea167c36b0f790a864148b4d10520a82093c11b024e00da165cc2d04920b22126c43d04990a8615b8a82842f18dc06782cd0542085c18941d783ae27341b38b02836306c41c242bd887a19d20ebc36b06c6270a094c12903ae2a0a12ccc2d049206820ebc12903ad092606c825904910aae2ab8afe849f205c0bf40a381462b143138aba843b093c10e427391fe211a134c3f3095909761f883ea821b36c40868f0a849f0d941b48b02843b29f41b18a8284233de42148e02840316f42dd8f2e83f716a419085d483eb1a2c34483d683e72c745a1837115dd075e1b589b0836306c45ea83db07be2eca0d8c3dd07be2e6a0adc52b09861b84363412986da0da44e6410d88463c32076c0d9019a0b72051c62b0c5e3062032cc0b180a15b45f9402d81220194382802c80cb00b419f812900ca14943284065867e01943a68065005a048c533848a80cb00b419f8129014603b4032807281db00b4352833f02b60cec016833f0146217401080330976048c0af80ed0361028e01680a3021a00b419f812905d6048c1dc86e111a206ca086c02d014618243a3833b005a0cfc17e885b00a21bbc41e84e5076901963588848805b0cfc094802d06ee075c086833f00ca00b4094837703e5043619f8129005a0ddc08681d7841a1d340c6410d867e01943438691005a1bc4094832f03ae3f6c15583b5021a4172032c065005a0cfc094852510cd0196016833f0caa0194168833b059e00b4378833f02520ed4292833902cd0196016833f0caa0cfc01681f50de23e8413982cb076a019459e85e280cb0bf401686f1067e0ed4094852502ce050446f806483eb00b419f865505b61c2c016c33f022600b20f9c6d504ba088c36c832f03ea07cc10e8197018227ec4d882431385075e01c824f057a45e4003402d82521f6419f81d70e9a00b40eb8205025232945f483e305d231dc33241d7825200b41f1802d0252329416a81d70bce07ec2348bb083f702d433141d7805a0ba4652833f0252075c5f482ee83af0ba46528129016a08444b0888b05e500b619f81fb0dde0ee40eb81fb05a20b54016830b070e1d1a0ebc1fb05a20cec19f883d03ae17d40fd833f05a20cec0168129107a075c35a805505fa0ecc108846302cd07ee01682d5067e07ec4a78fb70ab6124c36f86e101de11d20fdc60917d20cfc0fd8b3d02b507ee094802d082a182419f805505fa0bbc3f68493019e0ec41cc84ff0d6a08447e682c903f500b619f82690dde0ee41008269067e04a401683010d321a3416886ef021a20f2016c2d5040200b408d84bb082d0ece17e883902360fea134c33f04d22cf4304815a84d3080416a818d023612ea100c0c90e4a09a466b8438805b04a435a833f04021bbc016830100aa0ecc23781fd0bb5080609486b5067e0804180805508de07f40fb85da84030cfc34c869705d6182409486b5094608041d844a385da0ec2237c2fd051e046c2a142d585aa122a035c05900d50b5623782d5091911be377833f0771118e0fe82d685170164145442b95561f1c215430385ae176a177c2090b46062608f84a3006d04a60c4833f0ad20cfc0c4812900961952094c1290606048c19f8189193a0c0402582ef076205240b141898252118c375818888c7118c09483030de20622231c129067e14da0c4c123031104a6004812886771c94134432fa1ba0ee2190c68b07ad09c63f7827085830b042de85c11edd0b0679285bb1e5909461be8ad9076d060e13b8360825304a40c1833f0dde228a0c1c12903061bbc0c4c33f0a2e0ed20c1c2fd0236015419f81290dde1d3465883b5059e060c0b381890642094419787f9001e0ce2128c323065e094420b820905810c8619183210cda175c34783410bb1060e09486ef1962060c19f874d076a0cec241866f02e6113448643898586243219dc2d500aa45e461a80b507122ec42418beb005e14d20c1c1290dde0cfc1da8cb105aa1d347ef852f109221643438c35030628fc5c687810cda0774455823b098d0776231848c830704a43778cb1067e0b3c16a83b50306074c04480da830704a43778cb1067e216461a88490d0e0cec16790dd076a1d347ef82fd0236198403282c70dde0ed40c18cd707361e045d784bb08c611a445681dd0a0e29a42ff85f31819077611d842f03b90fee02a8fcd0d361ccc2d2821087873d447a784231bbd085e237827e82530244094415b8bd20ec2094c3c302520cfc2f0412987860cfc0ad8189193a046c09483fb0ae6085a1fdc1290a290f0e0ad83c3041a04a410b43c3867e3f22145c3c307f5056e02d833f0a0604a4145815b13f62fbc5ec852f157e2b0424b870b06da154c28b428b8252)) (q (ReplayFast.packedGroup 6 0x10c479481fd1d0601c401b8fb7078a027c3f940719b8610a47924037885e3c8a013c0ef1df6009c0e181c1037a06fc7958f211d963a8c15a8c80804f1c5420e871121ce1c3c03880f31b863bec0778e4501ea3c7406e80cf004e3a0c0cf87b703ce0f2413083a11e2a096c0fc8f21068e0d2c0cc8eca804f03d478e80ef1c8a03cc6e180311e5a009c01b8451089900de137826104ca0422013cf27004e3c940188f2d19da00dc0198105020e21d2013c0271e521c3c83480311e5a03cc6e1805d01de391403f8efb01ea3c74066847719222b7412384cb099a16dc7908f2b0cb612242c04037804e1c5420e80f31b863bec0778e4501ea3c74066823d006e16140f887e11d96064c0c540379e5200c479680f3006e3ca477d8167146a13c42c48f2a806f0b1c5b685cd0d9228d42868a3c804f00c479680f31b863bec0778e4501ea3c7404d81fd1d0600dc1428f27004e05ba142c0f51e3a03bc7228efb01e6370c0188f2d013607f47418037019233b41e682c3129e027e7e984dd0b92041439940279df600c4796809b01ba03d478e80ef1c8a03cc6e181fd1d061c5420e871121ce1c3c02e80cd086e0a1c1418f211e2a009c0f38193032e3b2c0818b36804f03d478e82871d06140c0798dc31df603bc7228ce919d60e8c15782ad05620c84013809f1722115422b87bd1e46111c24484bd16c507f638890e7033e1edc1e4826102130a8c78a409b838607040df8f2b1e423a8c271831e806f3c9438a841d0e1e42340798dc300ba3bec0778e4501ea3c7406e803707be164c04d84cb09c63a8c39787a11d95026e2c9831f0afa3c8476583a10f2500de387906900fe091c790803709960c7c795826d029e3a8a01bc40b0eca32441dd8f231e4e1184225403181e6370c0778e4500760374018809b115a01d404d8f2508fe042479580f51e3a0a240798dc300ba03bc722807f1df6037438780370c1a06f4765409b81363ca4084816f9e56164c26f88a482133bec0e180ef1c8a03cc6e1848101ea3c740188f2300ba10ec82887d6813700c479180f51e3a0a240798dc300ba03bc722803b00fe3bec06e842d071e1c3c04d8f2b0902070c306409b81ba03d407980ef1c8a3bec0188f231b8600ec216838f0e22439c78e80cf006e3b2c0cb83c901363c541308816806f1c44873870f01ea3c7414480f31b8601740778e4500fe3bec06e8037048e183479081bf1d4632043b5819307920d6478a4037819a033c064847f08f63c947938fdd00323ef2018c0f51e3a0a240798dc300ba03bc722803b00fe3bec06e8ced006e3c9423f816f1e52109c1c7870f20d2091c3068f21038606f40df8f2b1d963a8c07981690212032401884cb09e613ac20583bb0e6500c608480f3019a0324202810b06460ccc1e581fd1f9a0b9c018416f806e3c9423f80f51e3a0a240798dc301de391401d807f01ba05bc142823d05250a1677d81c31e56164c452416f9df605bc0e181bf1e56138c751416f806e3c9423f80f51e3a0a240798dc301de391401d807f01ba0a4c0798dc301ea08f478e403781ea3c7414480ef1c8a01fc77d80c919da0f143f98fd309960a1436084e709ba3cac751848102de03dc7e68036850b1fcc1e28fd301ea3c7414480ef1c8a01fc77d8ced05921d04751828508f60dee7d98f26850b132c1e280c902de03dc1428036859303cc6e18efb1e5203d478e828900ba03bc722807f01ba033479585890902070c3948193032e0b24765434d8d3e189c203431b8dce210a187c31b090e0e2c0ab426384c600e2176c1c10c190b4636a88fb201d09d62ae8cc684a318ac0118a931f4909262b2812f0941091668a8ccc84872ea4372423984a609fa116c4830361088e175817e843f0bac1fd4213899a107c3bc87b1086a146a0f7c3bf08a60b944be809c8293209c66d40618a760a42003c033006a229c124400180421b547da800700c20084019803508661f9c00084210489018628a8038800f00847da86d90daa00d4003806115b207bc128839e80c31b6436a806105da2f7c3e081ef007214cc1cf829d076d018610f868f0d0e1b54019803504ea0dec2db85df080210541e680010072243412f8b290292089411190ed00c1001e0108fb5022600847da86d5006a08b410f8007143a084c283400780423ed401a822d043e1a3c34386d5047244ac8c5890d000e07bc1118fdb00020e7c1a685db0b820b441878243151108e60108fb5044a08e451f422d8db21b6c1be88790459084e3478687042608e43c285db0712089228ac02d0721141e5668a1d04322c22073c52701cd056e09584c702b513be3748f9689d31abc36442a78b461abc6338671054e3f2c43e44e58d5e0092263c6991ffd127e2a6849e88131024256423b9bd608ec79044ad895a08f411c8dc8895b379411d8f1e87ab112c7d983d489470da458c449f8c3e3e6c3ef853115d91216350897888eb0e4401c4125824a1f4a237c125198d0a1627784e91f9909f6662827d0b29039e35886c8800b039c142800488c713c453d426da11a41a426c847d04da01da21cc6e91f410fee182829b02fd0926124818b18590fc672e8d630846396a1f5c05d00c637ba1f4c48108fe3db21efcf2508fa3caa114c02d0cd6198c11582291792049c20a88c687af0ed45ad43b9890a0ee21dac9db076a) (q (ReplayFast.packedGroup 6 0x10c013804f08e63914015803b1e52161423b83c100ae370c0a58ea309a23bec20581bf01c2004c3d88c39032e3f3c20e8ecb0272315c0d0837503a63c8202bc043004e013c2398e4500763ca40158109099a1644795404f80763ca4021802b0b0a009c0278f2500c63344722807f00ae3c9c23b808d013e370c3ce80df02121c3c38a84cb099a134420e8f2b1d46076477d827303e23b2c04489c101b60e2c14082ed1e41027e046804f1e4a015c793847700863344722803b1e5200ac2c2814b1d463bec26880e100262db40cb84f90af2027a046c04f00f33c9401d8f29084e042a02bc04f1e4a00ec79490131b86109c01d90131b860f1c230808d00863344722804f1e4a015c794879d0e1e1c54846841d086a01e425483fd152a04040818ea31d961344397407980763ca4021802b0b0a329c28c8ea3099a0404795877b00f23b2a027c04f007600ac3f98377048e12dc07b84831992063207bc0570056009c67687010bca123a027c043009e03b66688e44809f0f140808ea302063b2c0e280f7005616142098135213a1d5403c403b805633b402780fd00763c8c02b84bd078a091c37e8beb020a157c31c83990616168c08f403b81fe00ac0ac8dc301fa391401d80df0b0a165c2c98efb1e56070c0908f27026e3b2c08381ed0736010c67681a103a63c841d08f1d0f0203b2083c0df020d04de0cb81ee824300ac0278525058503fe013802b19da12c40b940fd804e00ac0218ced189a166404a404f9e4a00ac0ac8dc30b263cac0a785251d4613642148b6c808703fc79180431c8a3bec0d48ecb037a00ac0c98585009e370c072810703d1013e0218e4503523b2c02781930056009c67681591e52052c75180fd015a005424740fd81fa1614676846708e23c9c2ca8f2b0a76133c23c829081ff010c7228efb03523b2c0de804f032600ac013846d02de03fc085d0131b8503fe2c280e503d2107437f846d19da0c5c13b827d1e3a3c541ef81368087042c7658efb01fe370c0218f2300ae00ac67681211e5212f40b9846b035f16cc1fa41218112037c0c98585004e04840b78f25084e1e74388871521ce10740f48c8d03823cac790851f0e463c541e48f1c82df1fcc1bb870100e6123a090c03b01be33b4228846b013a16543908f2b083a3232085c08f0056158448d4013837e116c26880130ea103fe02182851e45010e02180e11df5010e01580431e5203fc7518159032616146e18efb08b6041e12d875481ff041c021c16f1d46010c11e80c39d9600ac2c2842d0f3a1c5420e807983e23bea021c16f1d46064c03c8f25083e010c2288453089a3c9a021c043021e08f203ccefb011205bc75181010086064c0158585004e33b40618451013a1c8420e81e9038607047958f2109e2118c08583230716048403c87a501fe0d6a061cefb0112010c0c9802b0b0a009c109809d0e361c842e2841d03d2030c0e181c11e563c847ee851f03c23c9c45581ca82df05bc26584d11e4a00ac02181930b0a079c04e81af0e41079e22981e682df00ac28186510086064c0fe87b10e4205bc04e8f2508a2084e2298fdd1e4d07f60c9802b0b0a06be20e845b1df505be1de841f00861614207840b0b6e030c23f8f2d1df61d6413085631e3a09940bc8f14821f1e7406f878e820f053c794403f8502036a009d069211a102c0098134806f01b40b3402b9df605bc0ac8dc3020e3c8c0d78037085e00aa01bc1071e46009c228809504263912015c16f029e3a8c01b852716da041c79184cb00560ef40fe402b825605bc26581591b86041c791803f01ca01d4388841b0e1e06bc28180a5022a0f9424b84af0f961f540158f2505863c9c1518ecb021e154479284cb0a0633b479584db14f21bec35185c9112d0a8e2e2908d07020b9435684da805705bc0ac8dc3020e3c8c01f80e500ea1c3c01b826d00563caa0d7c03702de009c67681591b86039415682a3035e124c18a83fe8547041c791816f02b2370c01f819305450ab60838f2302de05646e1803f032606a4151ce450426027438f825ba0a24762109c02708a2114c5d78b330a663c9a01bc16f0a06041c791812b0a5e132c0ac814f1df6370c75180e5007e00dc03a870f211a1cbc08a8123005a016c5968b750c2a276a01bc16f02b2370c083803682df04ac0b785131e5105be0b78213055905be795816f0427310c3738027092505be35d8f29020e3c8c77d858902de084c16282c71e4905be0838f230692370c2168550820f009c02b825b1e4a041c1518f29055e3cac266816e855f0a8c08382ad8b02076445b42a382560a4c2348027020e14bc6768bcb0925041e12d8f250256009c26582a302b2370c1568beb07ea0f1c7938527091601cc04a81071c890ab6265825b1e4a370c2368e4508c23c9c083c429020d0a8e265825b1e4a3ca41428dc3052611b42308e4502123c9a149c02709190a1602b826f804e3efa0b7cb6d084e05ba12dc057025633b437e8247020a3edc2d1811f0fba1abc3fc84fc848f003c02b86fd078a2a5211ec14b1b8507f679283bf03cf0b0c793416f9f7e370a084c427020f134c3ce40dd8f663b2a04fc1a11d95026e0cf8787182501c60df803182a63a8a013c0f501de03cc78e8e451b86009c11e8742804f00c479680f31b863bec0778e4501ea3c740648ced004e) (ReplayFast.packedGroup 6 0x27fa022c2190025010e359833c8083111410f403f8462004a01ec6f90d9a0164398403b81a6197201bc127060100c607d819b00c1009e02d8b928027004c77d401786b2097a009c027007a3c8c0188f27002e11e40e180850026391401b803b1b86017412d90c88077004c020403781ca135a009c03b004e00f479180311e4e005c23c81c3010a004c74180e108a6017c0274027804e00fc26580431b86025401b8016808700f4791842f007a01b401f84cb0502004c7918017004e010c7928fcb005e036c023815e8087004c7418045017201d4387828100623c9c23c84010f9209b42db8ea300863c7432b82c0808f00c479381d11932037201fc0b900263a0c01e8f23008a00c4793803f1d46011c6e180d700923c9445680d48093139c2178b6c808f00fc75180490087009c143828305123c8478a8f2d01161d7201fc0131d06304c01f8dc30086010201fcfcf0e2a02e401e91d91e4500f6009803d2026057a01ec03d2026370c21884291e523c9427387f2807b015c79480771d96022402381d1011a00c4793801700263a0c013805d007a039403a870f007e10da023c01700263a0c75180471b8600f407280750e1e42341368070808f01dc02b8f2900623c9c0238e4519a211b40318b6d0a42149429383f500e6122a03bc0571e52005c0188f2700263a0c07d853b0f661dcc6e18745213a054c751807700e3304c79284cb0fe5015e02b80170386004c7418589021600f41c791030fc1015e0098e830326067c076404f99a6465a024c04b1e39005e00b803b802602440b4401780763cac8f68f25002e1084791404183d6391200bcf2b0b26009c24684930c6a114401d80311e4e47b479284770a06004c741846908da3914070819f0ed21c7c307909d008201c40a980171d46011c60984d5013a03c43d540418852370a01dcf2b23ae47b479280311e4e004c74184cb09c6324402b8ea28063010401880790e5a3caa018c04f1c8a3bec0098e83033e01247918045008200ec22880311b8622b408740799df6070c0278e4500263a0c0708041004e0b0c26584e7013e3a8c39c809b21ce161403c848c80bf017c02e8ea3011b054c6e1404f88ce013a02bcfd11825013e77d8041004e00ec2b582c280930234020c041208a3912020cf2900263a0c04780411df603840cf80df1e5601247658fb31e4612ac0278ea318e616143d0404f99021f4c3d040499df6037c79580131d06067c794804f03b20124307805680931d5402440df80263a0c0208f2901c2070c0cf85890eb607a42288fb30eaa3c8c86287791fba3c9206ec0131d06074406e8efa81af004c0b440d589a601d2061c469091a15741fa409d80be004c7418041004e027437a817b0502221c790409f80263a0c26584e7039a3a8a046c37308c200ec77d404780263a0c0cf8041004e3a8c07c81bf0086132c023860f023202342288769002e1c6c28285c50f121e9c04accb51e4902367518043037e004c74180631e46114c00b85850525018e2658ea300261fcc0b18f2518e2311a023c0131d06067c07080270e3e1d543b4878d08b5010e0098e8301f2067c0208117182500c622880131d0610cc230846700f23c8c722871f0e42439c03f80e1213a10740188ecb0086054c1618ea30996304a018c0131d06140c07d81f102fa2c1439780308087004c741804303aa035c26584e318263a8a021cf2500c6004c74180271e560f7c0e18037232e2bf41408ea303a214ca01dcf25004e33b401d808d1b8631c4247848d1e56010c7228047015a005406a408d80263a0c01380e5011a1c5420e80950326067c72286d701550256013848d0b0a164c0f481c31e55023607280131d0600f4792842900e900ee79280131d0600ec6e1803d01ca02343aa905100ea3ecc456408d9e4a00ec6e180e500263a0c76581bd032a009c3bf403b9d96004c0138c71091a3cac2cb803b1c8a011c0d980aa80af004c741819501f63ca4393805680f3004c741845108ce1da47224049804e14cc0098e830e8a06640248f1d10820a6c2c54049837a009c29980491e5a01e47ed8f2480f306f4040806308fe110a024c29d05523c740248f2080af3ecc791404f8026140c0b1404981d20c32021c5851df601fc23e806300263a0c01381c301c2067c39481e905021d54299909d03a23a8c26c8afc8077004c741804100fe11f403185850392066c77d80e103e21d64394875304c20a048388199068e090422582571e2900de26684d900623ca2009c0431e4a00dc751810119da004c7e58fd309da003c399402b8d1a13ba009c02b0076004c01080371d4600bc0808fd90092120c0a4818c809300ec0158fd900263c8c0218f25079e272c1e88027091e316c02d822c806f04c401b8dc3009209ba01bc03b006d010e021802b004e33b402780571c8a3134241820d0872063202bc03b1e52004c791841f0802010c015858500ae3a8c2688b6d09f215e40d08efb00f23b2a027c02700860254722840100763ca4015858500ae3a8c268804f07be3bec03c8ccf1d9501e63e281f080af00ec79480131e46107c021814b1b861e7438790690ef23cac64080c2809f009c02180951c8a00ec79480131e46107c26887650f6a1c643ce80911b85004e0278f2500ae004c1bd405780f2013e015804f0abe12fc1e28bea8027)))) (q (q (ReplayFast.packedGroup 6 0x24f4358807080231a7c406400d8aba14a413a8be519a23ecc2cd86fb069d002e4cb802d00f64004005870511a6226c47480cb010222ec1b882e30f161e6c55e88828017005c03a834f00fe02140418e512002002c4198e608017021403a807f002e0034736808720020d3c3b58e29012e39ac63c8c7b001602fc05d80bd0102029c265835d11d2234c4a8891917c624a4055837106c6126409d862903020b72006c0872002005c03a834f0ed6025c042807f0662398400686b1002214042528baf07250046265808500fe0d3c3b58e29010639440bc80b3017e021403f85b70ba20044725400d802e01fc042807520020d3c1988e610ed638a404b8e6b127a136473282c700fe0214006800b017602f42db85d11c960c243d18226810f005c042807f00ea31f46199001131e083404b8e6b18f6029c1ae88e911a625444b880a506c602a41a6407580ea01fc00b8083012e394c3b88c6918d64004053896311d2234c4a8808706c61524054820d186625c41a6898e80eb4004061882d00ea400400b808100fe38c447488d306e222ec19b8e2e8187400447d40a7927a258c2b68950812f005c2bf80cd03aa0d3c0ee81b4802f005c2e380a7012e1b9c38680a50102021403f8951123224a43fd87df0a62038c22e83e10185038e31680c3841a25c2055c951015343d47f68081010a020c2a288d311d21a0c1a94017802e1b9c04bc963014e0204042807f1232025c1ae898f12a224a42d5881f0ff5025e040808500fe263c4a8893d0b56207c1af40878ed63f7435883af0575005e0d680170e6d01ee3748561010e005c39b86e9002e01ec04b844d1049025e00b82790fe901d647d891f0725005e042807f0106171c00b8c6b00ea31f200bc5c715ea029c89880171751021e042807f0106021c2e39135214d021e01687f50246021c23887d2810f14b43fa861d0676021c0d7809701d63354162842b10960084185409782461f4a043c07f01061ebc46b888d147e23cc47783690566025c2424075923e0b4202fc7350b8d015e0b2814f201101360de81c31dcd012636a8681061d00c617581fe803f18ec055401d8b823daa00dc0310b0e147400e85d30f86193400f805b000e0fb43b688b11ff20d441f7801b03420534024873d10a2017c5c940498c7612747db858f010e01d2018c01d0b0e14742e987c30c9a007c31d8594803b001424180050f8611842c3801f000a18f42ca801c803f1b5423a401d8aba3fe43e1851d0b0e0fbc2cd85dd0db2007404580d101a61dd40aa401d800a127402485ed0d6a3f32002c12b0009006e079848e800b148424e88a102063ee4450801d093a161c7fc88b1020604140c5801f0036130c326803102a200141e280fd07f1001600f84f70cfe1a3418c83911102030c59980f5046a03ec02b800480632284326849d0202040c08288a1003a3fe40c58587093a132c1888169009a02a41e284f70d1a0c6407b80e31dbe3d847848f631ebe3a2c72c858908f200c2082c1411f71040e45888b8820304ac7fc8cd105a903fe08e8c55038d03f60108059065d03ee02d8ab681f3192418940f7a0420e4451387e9107e0ec2078c113202a3efa076c4a505ea0514089840c81cb095400140e1815e11b409240df947e2e4415b89ae81bb00b466540db9222092206bc52b014a00b42818a4914561a840128689041a316c50883d918a615d44f38a6881ab15340a3409f8a9a027a04ec369013902e63828160816303bc25a40af8aca11ba029c053128d02ae34c82ca813f188c576409d8c56208a04dc72502ad02562938f60800300045dd407d86860d1201ec63300fa2ec415383ed007902365d3888e811305d458e407d870e0a9a03cc62304cd01de1668238808b08c40224075825609a426240718686056a036c007091d018e2af8618800b3dec7ab8dff1eee3ccc23b8004800f001c036868700c501b6319806d0b6a120c003852917460fdc0178fe3172e01c403a904f094d01d60038529090618cc03685b51fc601c45d183f7005e2e5c4918039094d01c6319806d0906001c294892300e200e403140718c6601b42da8483000e14a45d183f712462224292852d00e2083403980b104c61a6c7e3850e80db001c34780638c6605ca003c20f00c6016c31980750b6a0f64376806d0b3615742418561190608340038b6513b62d6c54786a108bd001e31984830dda01b42cd855d00e212242b080750b6a083401683f7078a3f8c5cb80ab07aa01e403e82ff05f6001c1c88ab7031e01da03ec16905fa09641c8805f956e017a03cc6330dda01b42cd855d090601d42da86dd0ac20834016812919060fdc0178fe31112151c2b781df077217cc61140778e0e015c4fd89ef13be10f47bd407580e21bb403684830c661a242d285a70d86168c18585b1085623dc5b6859d07aa08bc02d8c23147a2dc45c58b5b087a32dc32091a302da2c9c26684ac80e31224851406d841a01b45108483005a0ecc00786330dda19cc0f08591048501b62448483001e01b42918073015e113431990a304c61652036c4890a4615e437b8073090618cc3768591048620fc189406386863f62030c30703762614204839e80bf3d847ae84271bd5017651e87af16b62a3c4ed8b2d01320acc63683b480af10c403e404f889e37aa024c3551121011e5a88c0b03ca) (ReplayFast.packedGroup 6 0x39a008cb2f0072009c357802500222e0451f85f917210046008839b004e1ebc00f807d041a2e440528b671522037c35083690046094443f401196ee0e6c01c80270f5e27740088b81003e083406e8b911522037c01583431a2100460f2802f0aaa28fc01386af0f5e00ec49a85c3002100ee0128b90807300d45c3402f86d600ba01ac5b7001628fc5738219001601bc013402f805a2cba010c6d10a81007e0168ab9004208345b586e70c662c0409e803d04660b1c59f801f052e00bc1a1881905820c1a017c02f0042083431986e7027a00f45b58b01009608cc01a402f8042083431986e7027a00f459f82c7009608cc5b58b01147e00e4017821080731b9c09e80210c66083401e8b3f003e0a5c5b58b011032261201ac3430475008631986e70ce6265409e803d00420bac0f14021841a1b9c3198673132a04f401e803b0d5600941a1868d0d121b2c4fc85b520261fcc016805100c211941c883850ede00d408d905f0e0e008201bc19d04fd00ce0bf86970d1a080c10d80d1072d008601089a0805f08045324021800e035a00fc6450ce50076003872a8017007c00e80430e0a0cd400582e9005a0c0408d800f0182063410684bb05b2088402e401f803e0cd417483010236161c00e80430e0a002c51f87af005a003c0608417165a2d9410684bb0d420f5a00fc01d00861c1419a800b147e1ebc174802d0d6e0c042c380550236003c0608067165a2d94350801f076a2d6c25d80b50e8e198c633401f80161c1406089db0b0e2d942ac802d165a0dac19a82e90602046c02a800f00ce04543d78205041a2e045b88b8b09321884201866916b6120c3fc828f00f608a200ec02115720cd4016801d005e024408981f7003e0ba4180858700aa046c0a7832b012600dc034881d176214bc05a863702e5008600e8021005f0cd417482da80430cd40488113003e08ac0fb801d05d200b418083d300aa046c0a7832b0126049c0ef8069079e19640fd401f803a0cd402b401d803a0cd417483010d6e1acc35c8335001628fc016815902561194297801f05b208342f6401f8d6e1acc00f401d80161ae435b86b3066a0244192801d0a5e0b8400fc007082d0076095815e80170cd44a0800b003e1c1400e8021012209c408982e9005a0154095811b029e016408680330072024c02f852f0d6605940ef8835098200bc0cb845907e1002e00f8705003a0084048827102260ba4016894100aa04ac08d814f021a0164019803901260e3402f852f0b021acc55c832d02ca227c24581f703be0f0c22883d3106a03a4026849301de0fc4005853f1085002e00583eb04c2028432c871b116a0fa41d5405f85d2198c1f181f7006e321c1774059829e046c095805505d2034c06782a50926142455c83e30a5d00e60a7812b00aa00b401980930e76221c1ca87ed1572208429784e103ee0a3a019c327102630ba017cee31dc2108c6ce401f92820074010809104e230f4089805502e6007c00386370cce02d42ec8416803f1c1461e805502360074010809104e2053c00f802d0066204c04980350319007e0488113003a0084138817305d200b406480cd0066077c4b0836d03ee062c1b0801f0089007600e8335005e0ba402c88010226250409587570d661adc20b401d805e0cd417480c7005e050c19a802105d2044c02f803907da0f2c359832500260c040a780c10066308c3fc801c80bf0ba435b83cb0073003c10a4035897601b4246402f805e1adc35986b90b0e024419a81670a5e00ce0608085184500be19a82e9005a200c1968093005e1b541e581f70bdd00be401833505d200b4049873b2146057c089812b07ce046c1e58a948043017c1e8802105d200bc01a83cd012e00e440e8033079e021a04bc05f07a20f3c0108033005e00d4174833501e22074043c509058d017e19a805e810b17ac2f98417000e29b202fc37f05d200b47e5830b0122044c076805f0126021439d8b3d0e66015434a84ed040607dc1964085810a0dfc1858fcb0122044c02f802d01260e2c17485cb0e920b5c45b408586fe0c2c7e580910226017c016809301da0ba44b084ed0e6600b43f2405f85d222fc02f8328806f1a5c2d480368107110416a408187221924020407f8b7e2062038c071025626fa03dc6d505d613040fc818880eb2dcc03a8b99180901d603a86af004a300c3028a5480eb29542f98bfc80df0d0c01f402b8c5607943ff802a80bf13b4206404584f20312015c79b00dd005e350874e801b152c128400b80b600b4474800d1136220c00b82b306d601fc041826b0eee14e440a802b132e002c1a1805f131e0c6c022897e80bf282c457400b8566265c1a1800d005a197c16c800b010a01fc72a80b11ea500ae00b836b001a265c005802d010201fc04186b30056197c15c809d05b205dc3cf83a506de0cdc1748edd11be0caa015c01706d6265c005807f010600ac53682b304d61ddc29c8c3d097100ae55c8996802f002c42b400d932e002c0168081010a01fc00b895110ae23a44b1854f06d6003449487fb0fc616840d38115068600ac7ff400d932e005c4b186e90016215c01688e906d625442a7805f0102021403f855d01fe24f424d85450fc616840d381150019005e0058857005a005c1b588e8802f265c0168081010a01fc4a888e903ca069424c849b1252)) (q (ReplayFast.packedGroup 6 0xd1c1c880fb0002019c01280170246009400e820d063900761b18bf700ed005e05382d9048900563258001014e00ec1c1803c8003005c00e805f001601d400b820d063a007401280fb0002016c059805701960142000c017041a0c74000806d014a0094015801d01520d8c20390f5024606cc0b5849100ad000600e8391002a192c000401780da005c019802f000e1ea418e803b00de0acc02980a9004a00e401b402f807602740368017006618d4052802500a601bc350841109461e6c8b98047000600ba01cc54b00e900ce05880ab0ace00ca00bc039016201bc012806100da00ec02980510132088400b8007008e45cc3cd8c631971005e030809900da0acc0298025017602d41b285af0b7219ec00b403980de0094030806d0076014c2ab82b30d4200ec0158033015202ac01bc0a31f4900ce36a8039001a1b7c1bc40258066009405d4033807a189403e402784962fb2010c09f011e297a00ec07500f205ac01e80d1006e083405d8819047e007401980610c42018a00ec019004e034436a8681041a02ec34f807902d6006402d803d0c4200dc40c823f0b3e211400e843f013a09ec228826100b2016c01084190b4215c4028806d0126011c02087ad03460ea414a80b6803b126c24c801d00b901e606680d080670064013c05106d601b200ec053000b01c4013801d005a05c40024027803a05c40958082803b04ac45888c9091604ac16a852107e604ac46488b1003a01e435a8027155a15fa013c12b0c662f3c43986dd093a3f342c384fb09ee009c04580d302aa00b40194079825622c443988c916662d0432e888e80cf00ac033862d010a02ea033c56700c100ae2a380750aca01b401586d10dc6000c029806f00761a84251802f8e0a03ea015c56700c2151c01580750da21594106831d080e3fb4017805301aa00f2017c0750aca014c24c85610ace018401586d10dc6000c2a38067017601e4042802f17710216318807d841a00ea03cc0530d4201b402c85890e0a083407d8ad50075019e02986a100da016431682ab0b121c1407d83a680571b8c001805f06c601b2012c6210079000e3528025005601b4012803900d20ae403a800300a6152c35086d104a100e600c88a68007159400c8003001a083c1d6800b025e0fb4104802d05f100d6521806e80570da4036400d80361a94006802900c201d42a686d100de009405d869f003200ac036400d913201a401286d5025a01b415c836900ea1b4405d869f006a00340294035803200d2014c6df003200a2012c0190075000e36a8763025a000a00dc003003300f403e8067005a006401c8075030a05ac10680bb00162c0448e80790186006c030805d0936009424f407980ce1b5400a80688033019c0428019092a186a00cc81900ce00b403e8075030a05ac3b1820d017608fc01e859f003201e2042c07d00ea05ac10680bb05d60c1401e823f0b3e0214325807980f2201c2bb8f9b00c1021624c805280f301e4030407d80ce15840da82eb03050066129801880cf083405d86d5012e01f4042806101a200dc072803d0b3e01d4224818705d6082c40c8067047e062403c80c50b5a0172068c069041a12cc05d40c380c2014c05a80c2819b00dc22440858372033203ec20d082d013603e8085057e0132066c709005a400437940cb82ea01da064c0bf00dd031e3248492818b01642b6805c8187126424f401188520042060c42d002102fe2ff8010817b10bc00840af8a160042050c5110021027e3028010811f17dc008408786c6132203dc01f01b901ce00f807280ef1b4c3814065801603ea031c54d0579016e028854f00e9012658388b3091900de01e8049041a02ec310869f0d9e00dc1b7802d00b606dc020405b8092161c03b8049041a02ec01e8063006e00b431b82eb00b6036c1b083d900ea01940b5858d073a1fdc03d8853010d01de0248063005a18dc7fc805a8093012401b80a500c600b431b820d017601d404f822300ee00f4047859f0141027e382809e8143018405a824c813f018c1758049005a18dc02d84c11281016e10f80f8809300dc031836f005a01d4368820d01760c74024805b0079012648e8049043d018e01e86cf06b200dc1b7802d041a02ec34f862100821e0c05082770f2d016e310804180b201b41678050806f010402d863711321bb40ed821700c60ce401b405b808201d400380bb0daa06ac0ed86ed00c60cfc11f803d015e223c32089eb100e14f404f80608083016c1c682d3005a010202dc6371132076c10b802d072e25042df82f08057016c01540bb80b6306a023c05b008d02d602d82f68167016c0eb40b180b604a2057c05b0361019602d80648157016c10e40a980b60d5a053c05b0541028e02d89668143016c14c409d80b6320a04bc05b1331024e02d8992810f016c5cf408580b62cc203ec05b177d01ee02d8bac80df016c537406d80b62d42034c05b1855018602d8bc280bf016c595405d80b62fca02cc05b1815015e02d8af880a7016c5f0405180b627fa026c05b1481012e02d8a468087016c5ee403d80b630a2014c05b0052318460d403b80b62b2201cc359106500d6057812501c2014a017c3db002100ae1b48a4301461ea43e74027827e13d41b3402587ba004601a802700221ba41a1852d0d8e1abc5c34011801600b400840238686) (q (ReplayFast.packedGroup 5 0x3c7ad867106361abc0488113005a005444f848b17d2004c00284e90b46097418140058002003400a831b091611b472c8451000a02446f5828b04c20c82009c0070122000c006804f0ce2004a007c001000e003404880171bd500260008007001a02446f580091eba0b1c0078f5b002f030404a400f801a001c0048fb71eb90026003800d012200446f54007805a001c1c8400380ea000406c80cf01a6003400a857f001e006400b8f63003e002435885271ec2000c09189f9098e13dc035801a8007007c06c8017003a003400a857f1ec60064007905f1e12000c76f401f803200fa001c001001a005400485271ec21624001401d81b2033c00a8449167a026c0d04017805a005a00cc001019e005418d84928013002410c8026801f000400787d901b200542bf800d002e00647b1401ba1463d6c0608dea80330004293800d1ec20054784858915dd005e00b8000801f000406c80150afe00340078f63005a005e1c88b3d05d60c6480081a0801b00b4006400f92722bba006c00b0002001c4c2801701220034357884300f6168c36f8209041e003c23285b50d56218c1e285d4801b000400b801f1996000400a800703e601c40e789850122028400682310002004c55782370a4e0bcc1638f50801b005c1068001002e007c003898505b20a340068dde802f001c4c280bf05bd00565058000801b0adc417400994a215b452b400780020d0c004800d0daa005400386c5022207d45058001000e0bac1a18b3d00aa1c94016800b10c613fc0fc824f1032033c1548049018d001e0008343167a002400387250dce29b408d84bb00410056000801506862cf417580090e4a1b54016800b002e1b9c37487ed018e1d8440c811b116e07e435f8332802f11ac2348958802b008c000400980020d0c505800105d60d0c59e80550daa00b4005848b1666007c272817f0012011404683fe800f0244000800b068600b4018800708c9003600083430002039c00082eb001a1abc163400d8daa0d02004c02d0016001e040807e8007022414f4001801208340048003000200140068015000e00ec036805d00de014402c82b3015e04ca00ac069013e01ba006c0010012000c2b28073040e10941d680a705b202e40ae85b3044a0642004c0c90175000e0048001805a0004034806d00060144012800300a6003401e86cf0d42016c03780650c2d003602986a1004a00f4367800300b6000406880b1006a00ea001c705002a017c00180290032006c00682eb041e093c09180cf015a1f4a00ac06d00ae005400b80a506c60d1c07d800102461ff40b584910f161e6c1d2804d0aae010c043804a802f) (ReplayFast.packedGroup 1 0x10686002c0018007001a00147ad800d012237ac3f980111eb90016003800d012202f46f540038002000c004800d000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34998 : (runProg 6 (evenMask 217) (s34998,get4 s34998 0) p34998).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6055 := (m.poolC false [5, 20] [60] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 27] [57] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 27] [57] 0 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h52 h63 h64 h76 h80 h82 h84 h90 h94 h100 h103 h104 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have good : Claims4 f s34998 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3801,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R Z5058 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,(R (R (R (R Z5834 u63 63) u109 109) u117 117) u127 127),Z1765,Z1765⟩,⟨(R u52 Z2683 52),Z6853,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4185 u63 63) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5235 u100 100),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6100,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2946 57),Z7095,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4496 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5517 u117 117),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨Z2241,(R Z6456 u28 28),Z2241,Z2241⟩,⟨Z3323,(R Z7423 u80 80),Z3323,Z3323⟩⟩,⟨⟨Z625,(R (R Z4708 u63 63) u127 127),Z625,Z625⟩,⟨(R Z1579 u63 63),(R (R (R Z5697 u63 63) u100 100) u127 127),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R Z2452 u103 103) u127 127),(R Z6749 u80 80),(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3548,Z7802,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5110 u84 84),Z940,Z940⟩,⟨(R u52 Z1821 52),(R (R Z5867 u63 63) u127 127),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u62 Z2777 62),Z6892,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z271,Z4316,Z271,Z271⟩,⟨(R u71 Z1169 71),(R (R Z5267 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),Z6188,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7195 u80 80),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u76 Z477 76),Z4570,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1384,(R Z5577 u117 117),Z1384,Z1384⟩,⟨(R u76 Z2272 76),Z6524,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3376,(R Z7588 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z666,(R Z4912 u84 84),Z666,Z666⟩,⟨Z1614,(R Z5725 u109 109),Z1614,Z1614⟩,⟨(R u57 Z2518 57),Z6771,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4076 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1025,(R Z5146 u84 84),Z1025,Z1025⟩,⟨Z1888,Z5964,Z1888,Z1888⟩,⟨Z2825,(R Z6942 u80 80),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4372,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1201,(R Z5308 u117 117),Z1201,Z1201⟩,⟨(R Z2183 u122 122),(R Z6256 u28 28),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3116,(R Z7298 u80 80),Z3116,Z3116⟩⟩,⟨⟨(R u76 Z526 76),(R Z4624 u109 109),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u90 Z1433 90),(R (R (R Z5631 u63 63) u109 109) u127 127),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2318,Z6616,Z2318,Z2318⟩,⟨Z3441,Z7634,Z3441,Z3441⟩⟩,⟨⟨(R u7 Z713 7),(R Z4975 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R (R Z5751 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u52 Z2623 52),Z6807,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3670⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4136 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1076,(R Z5184 u84 84),Z1076,Z1076⟩,⟨(R u104 Z1951 104),Z6040,(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z2882,Z7003,Z2882,Z2882⟩⟩,⟨⟨(R u7 Z336 7),(R Z4440 u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1234 u84 84),(R Z5447 u100 100),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2221,(R Z6340 u80 80),Z2221,Z2221⟩,⟨(R u126 Z3202 126),(R Z7354 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z4670 u63 63) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1498 u94 94),(R (R Z5664 u100 100) u109 109),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R u126 Z2390 126),Z6720,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,(R Z7737 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z772,(R (R Z5011 u63 63) u127 127),Z772,Z772⟩,⟨Z1729,(R (R Z5788 u63 63) u127 127),Z1729,Z1729⟩,⟨(R u52 Z2667 52),Z6830,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3820,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 (R u82 Z899 82) 90),(R Z5064 u84 84),(R u90 (R u82 Z899 82) 90),(R u90 (R u82 Z899 82) 90)⟩,⟨Z1773,(R (R Z5846 u63 63) u127 127),Z1773,Z1773⟩,⟨Z2722,Z6859,Z2722,Z2722⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4200,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5253 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u104 Z2076 104),Z6120,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u121 Z2955 121),Z7121,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4510 u63 63) u100 100) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R Z5527 u100 100),Z1358,Z1358⟩,⟨Z2245,Z6472,Z2245,Z2245⟩,⟨Z3335,(R (R Z7444 u28 28) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z646,(R (R (R Z4720 u63 63) u117 117) u127 127),Z646,Z646⟩,⟨Z1585,(R (R Z5702 u100 100) u117 117),Z1585,Z1585⟩,⟨Z2461,Z6755,Z2461,Z2461⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3874,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z5125 u84 84),Z958,Z958⟩,⟨(R u52 Z1828 52),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u62 Z2786 62),Z6911,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z294,Z4332,Z294,Z294⟩,⟨(R u71 Z1175 71),Z5283,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2136,Z6204,Z2136,Z2136⟩,⟨(R u57 Z3022 57),Z7227,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4587 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1389,(R (R Z5585 u63 63) u127 127),Z1389,Z1389⟩,⟨(R u76 Z2281 76),(R Z6548 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3385,(R Z7593 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z683,Z4923,Z683,Z683⟩,⟨(R (R Z1632 u28 28) u64 64),(R (R (R Z5731 u63 63) u109 109) u127 127),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u121 Z2547 121),Z6778,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4092 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1041,(R (R (R Z5156 u63 63) u84 84) u127 127),Z1041,Z1041⟩,⟨Z1897,Z5984,Z1897,Z1897⟩,⟨Z2831,Z6964,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z318 71),(R Z4406 u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1207,(R (R Z5312 u63 63) u127 127),Z1207,Z1207⟩,⟨(R Z2188 u122 122),Z6272,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),Z7320,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z545,(R (R Z4636 u109 109) u117 117),Z545,Z545⟩,⟨Z1450,(R Z5648 u117 117),Z1450,Z1450⟩,⟨(R u62 Z2351 62),Z6640,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3451,Z7654,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z720 7),(R Z4983 u109 109),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5761 u109 109),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2651,Z6811,Z2651,Z2651⟩,Z3677⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4156 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1086,(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),Z1086,Z1086⟩,⟨(R u104 Z1961 104),Z6055,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u104 Z2912 104),Z7021,(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4467 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z5472 u63 63) u127 127),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨Z2226,(R Z6409 u28 28),Z2226,Z2226⟩,⟨(R u126 Z3302 126),(R Z7361 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z4676,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u62 Z1515 62),(R Z5673 u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R Z2396 u109 109),Z6725,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3521,(R Z7747 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5028 u63 63) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1743,Z5800,Z1743,Z1743⟩,⟨(R u52 Z2671 52),Z6835,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R u82 Z913 82) u84 84),(R (R (R Z5072 u63 63) u84 84) u127 127),(R (R u82 Z913 82) u84 84),(R (R u82 Z913 82) u84 84)⟩,⟨Z1790,Z5855,Z1790,Z1790⟩,⟨Z2732,Z6865,Z2732,Z2732⟩⟩,⟨⟨Z259,(R Z4240 u117 117),Z259,Z259⟩,⟨(R u7 Z1146 7),(R (R (R Z5257 u63 63) u100 100) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u104 (R Z2080 u103 103) 104),Z6136,(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R u121 Z2959 121),Z7148,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4540 u117 117),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1364 u28 28),(R Z5538 u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2253,(R Z6493 u28 28),Z2253,Z2253⟩,⟨Z3352,(R Z7461 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R Z651 u109 109),(R (R Z4728 u63 63) u127 127),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R Z1601 u127 127),(R (R (R Z5706 u63 63) u100 100) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u104 Z2482 104),Z6760,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3878,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R (R Z5129 u84 84) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u52 Z1838 52),Z5890,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u62 Z2792 62),Z6923,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z298,Z4344,Z298,Z298⟩,⟨Z1191,(R (R (R Z5291 u63 63) u109 109) u127 127),Z1191,Z1191⟩,⟨Z2161,Z6224,Z2161,Z2161⟩,⟨(R u121 Z3047 121),(R Z7254 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z493,Z4603,Z493,Z493⟩,⟨Z1393,Z5606,Z1393,Z1393⟩,⟨Z2297,Z6572,Z2297,Z2297⟩,⟨Z3412,Z7599,Z3412,Z3412⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z4935,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z5739 u117 117),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R u82 Z2596 82),(R (R Z6783 u28 28) u80 80),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3647⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4112,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1049,(R (R (R Z5164 u63 63) u84 84) u127 127),Z1049,Z1049⟩,⟨Z1924,Z6000,Z1924,Z1924⟩,⟨(R Z2850 u63 63),Z6976,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4418 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,Z5426,Z1223,Z1223⟩,⟨Z2198,(R Z6300 u80 80),Z2198,Z2198⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7326,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z4647 u63 63) u109 109) u127 127),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1470,(R (R Z5652 u63 63) u127 127),Z1470,Z1470⟩,⟨(R u62 Z2360 62),Z6664,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3469,(R Z7690 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u71 Z742 71),(R Z4991 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5772,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z6817,Z2658,Z2658⟩,Z3712⟩⟩,⟨⟨⟨Z160,(R Z4170 u84 84),Z160,Z160⟩,⟨(R Z1102 u18 18),(R Z5210 u100 100),(R Z1102 u18 18),(R Z1102 u18 18)⟩,⟨(R u104 Z1966 104),(R Z6064 u28 28),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u104 Z2924 104),Z7056,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4472 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1274 121),(R (R Z5498 u63 63) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2233,Z6420,Z2233,Z2233⟩,⟨(R u126 Z3306 126),Z7369,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z605,(R (R Z4691 u63 63) u127 127),Z605,Z605⟩,⟨Z1554,(R (R Z5685 u100 100) u109 109),Z1554,Z1554⟩,⟨Z2405,Z6732,Z2405,Z2405⟩,⟨Z3527,(R Z7755 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5035 u63 63) u109 109) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R (R Z5815 u63 63) u127 127),Z1757,Z1757⟩,⟨(R u52 Z2675 52),(R Z6842 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z926,(R (R Z5098 u84 84) u117 117),Z926,Z926⟩,⟨(R (R Z1814 u100 100) u103 103),Z5860,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨Z2741,Z6871,Z2741,Z2741⟩⟩,⟨⟨Z267,(R (R Z4250 u63 63) u127 127),Z267,Z267⟩,⟨(R u71 Z1161 71),Z5262,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2089 57),Z6168,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z7157,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4551 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1375,(R (R Z5562 u109 109) u117 117),Z1375,Z1375⟩,⟨(R Z2264 u12 12),Z6504,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3359,Z7571,Z3359,Z3359⟩⟩,⟨⟨Z655,(R (R Z4732 u63 63) u127 127),Z655,Z655⟩,⟨(R Z1605 u127 127),(R Z5713 u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u104 Z2497 104),Z6767,(R u104 Z2497 104),(R u104 Z2497 104)⟩,Z3614⟩⟩,⟨⟨⟨Z35,Z4056,Z35,Z35⟩,⟨(R u52 Z977 52),(R (R Z5133 u84 84) u100 100),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1876,Z5942,Z1876,Z1876⟩,⟨(R u126 Z2815 126),Z6931,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z305 7),Z4364,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1197,Z5300,Z1197,Z1197⟩,⟨Z2173,Z6245,Z2173,Z2173⟩,⟨(R u121 Z3060 121),Z7274,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z518 u12 12),Z4614,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1426 76),Z5619,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2308,Z6592,Z2308,Z2308⟩,⟨Z3424,Z7614,Z3424,Z3424⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R Z4965 u63 63) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R Z1658 u80 80) u94 94),(R Z5747 u117 117),(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u52 Z2617 52),(R Z6787 u80 80),(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3663⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4120 u63 63) u127 127),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R Z1072 u117 117),(R Z5178 u84 84),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1945 u40 40),Z6020,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R Z6992 u28 28),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4424 u100 100),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1230 u84 84),(R (R Z5442 u63 63) u127 127),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2207,(R Z6316 u80 80),Z2207,Z2207⟩,⟨(R u126 Z3195 126),Z7337,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u76 Z587 76),(R Z4660 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1487,(R Z5660 u100 100),Z1487,Z1487⟩,⟨(R u62 Z2367 62),Z6714,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3498,Z7719,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z749 71),(R Z4999 u100 100),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,(R Z5784 u117 117),Z1712,Z1712⟩,⟨(R Z2662 u116 116),Z6822,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z4178 u84 84),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1109 82),(R Z5227 u109 109),(R u82 Z1109 82),(R u82 Z1109 82)⟩,⟨(R u7 Z1992 7),Z6077,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2940 57),Z7067,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4484 u100 100) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R (R Z5508 u63 63) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2237,Z6440,Z2237,Z2237⟩,⟨Z3319,Z7394,Z3319,Z3319⟩⟩,⟨⟨Z618,Z4702,Z618,Z618⟩,⟨Z1565,(R Z5693 u100 100),Z1565,Z1565⟩,⟨Z2434,Z6742,Z2434,Z2434⟩,⟨Z3534,Z7781,Z3534,Z3534⟩⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5050 u63 63) u127 127),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨(R Z1761 u100 100),(R (R (R Z5827 u63 63) u109 109) u127 127),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u52 Z2679 52),Z6848,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z853 65),(R Z5059 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1767,(R (R (R Z5836 u63 63) u109 109) u127 127),Z1767,Z1767⟩,⟨(R u52 Z2684 52),Z6855,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),Z5245,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z2070 104),Z6104,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4500 u100 100) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1341,Z5519,Z1341,Z1341⟩,⟨Z2242,Z6460,Z2242,Z2242⟩,⟨Z3324,(R (R Z7424 u28 28) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z626,(R Z4712 u117 117),Z626,Z626⟩,⟨Z1580,(R Z5699 u100 100),Z1580,Z1580⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),Z6751,(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3550,Z7819,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3866,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z941,(R Z5112 u84 84),Z941,Z941⟩,⟨Z1822,(R (R Z5868 u63 63) u127 127),Z1822,Z1822⟩,⟨(R u62 Z2780 62),Z6894,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z288,Z4320,Z288,Z288⟩,⟨(R u71 Z1171 71),(R Z5273 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2123 121),Z6192,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3018,(R Z7217 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u90 (R u76 Z478 76) 90),(R Z4576 u117 117),(R u90 (R u76 Z478 76) 90),(R u90 (R u76 Z478 76) 90)⟩,⟨Z1386,(R (R Z5580 u63 63) u127 127),Z1386,Z1386⟩,⟨Z2274,Z6532,Z2274,Z2274⟩,⟨Z3378,(R Z7589 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z675,(R Z4914 u84 84),Z675,Z675⟩,⟨Z1620,(R (R Z5728 u109 109) u117 117),Z1620,Z1620⟩,⟨(R u121 Z2535 121),Z6772,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4084,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1032,(R (R (R Z5147 u63 63) u84 84) u127 127),Z1032,Z1032⟩,⟨Z1893,Z5968,Z1893,Z1893⟩,⟨Z2826,Z6959,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z315 7),(R Z4376 u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1203,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1203,Z1203⟩,⟨(R Z2185 u122 122),Z6260,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z7300 u80 80),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4626 u109 109),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u90 (R u76 Z1436 76) 90),(R (R Z5637 u63 63) u127 127),(R u90 (R u76 Z1436 76) 90),(R u90 (R u76 Z1436 76) 90)⟩,⟨Z2319,Z6620,Z2319,Z2319⟩,⟨Z3443,Z7637,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z714 7),Z4977,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1674 1),(R (R Z5752 u63 63) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2626,(R Z6808 u28 28),Z2626,Z2626⟩,Z3671⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4140 u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1078,(R Z5185 u84 84),Z1078,Z1078⟩,⟨(R u104 Z1952 104),(R Z6043 u80 80),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u52 Z2885 52),Z7009,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4444,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1248 57),(R (R Z5450 u100 100) u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2222,(R Z6348 u80 80),Z2222,Z2222⟩,⟨(R u126 Z3207 126),(R Z7355 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z4671 u63 63) u127 127),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u62 Z1504 62),(R Z5665 u100 100),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u126 Z2391 126),(R Z6721 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3506,(R Z7738 u28 28),Z3506,Z3506⟩⟩,⟨⟨Z773,(R Z5013 u109 109),Z773,Z773⟩,⟨Z1732,(R (R Z5792 u109 109) u117 117),Z1732,Z1732⟩,⟨(R u52 Z2668 52),Z6831,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u90 (R u82 Z907 82) 90),(R Z5068 u84 84),(R u90 (R u82 Z907 82) 90),(R u90 (R u82 Z907 82) 90)⟩,⟨Z1787,(R (R Z5852 u63 63) u127 127),Z1787,Z1787⟩,⟨Z2723,Z6860,Z2723,Z2723⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4204,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5254 u100 100) u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z6124,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u121 Z2956 121),(R Z7128 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4512 u63 63) u100 100) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,(R Z5529 u100 100),Z1359,Z1359⟩,⟨Z2247,Z6480,Z2247,Z2247⟩,⟨Z3337,(R (R Z7445 u28 28) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z647 u109 109),Z4722,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨Z1590,(R (R Z5703 u100 100) u117 117),Z1590,Z1590⟩,⟨(R (R Z2475 u40 40) u64 64),Z6756,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3875,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R (R (R Z5126 u63 63) u84 84) u127 127),Z961,Z961⟩,⟨(R u52 Z1832 52),(R (R Z5872 u63 63) u127 127),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u62 Z2787 62),Z6919,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z295,Z4336,Z295,Z295⟩,⟨Z1182,(R Z5286 u109 109),Z1182,Z1182⟩,⟨Z2151,Z6208,Z2151,Z2151⟩,⟨(R u57 Z3033 57),(R Z7228 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 (R u76 Z482 76) 90),(R (R Z4588 u63 63) u127 127),(R u90 (R u76 Z482 76) 90),(R u90 (R u76 Z482 76) 90)⟩,⟨Z1390,(R (R Z5586 u63 63) u127 127),Z1390,Z1390⟩,⟨(R u76 Z2284 76),(R Z6556 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3386,(R Z7594 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z685,Z4924,Z685,Z685⟩,⟨Z1637,(R Z5734 u117 117),Z1637,Z1637⟩,⟨(R u121 Z2548 121),(R Z6780 u80 80),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4102,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1044,(R Z5158 u84 84),Z1044,Z1044⟩,⟨(R (R Z1919 u103 103) u109 109),Z5988,(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2837,Z6965,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z319 71),(R Z4408 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1210,Z5418,Z1210,Z1210⟩,⟨Z2189,Z6280,Z2189,Z2189⟩,⟨(R (R Z3123 u116 116) u122 122),(R Z7322 u28 28),(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4642 u109 109),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1459,(R (R (R Z5649 u63 63) u117 117) u127 127),Z1459,Z1459⟩,⟨(R u62 Z2354 62),Z6644,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3452,Z7672,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z722 7),(R Z4987 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),(R Z5762 u109 109),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z6812,Z2655,Z2655⟩,Z3707⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4160 u84 84) u109 109),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1097 u18 18),(R Z5190 u84 84),(R Z1097 u18 18),(R Z1097 u18 18)⟩,⟨(R u104 Z1962 104),Z6056,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨Z2913,Z7024,Z2913,Z2913⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4468 u63 63) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z5480 u63 63) u127 127),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z2228,(R Z6411 u28 28),Z2228,Z2228⟩,⟨(R u126 Z3303 126),Z7364,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z599,(R Z4680 u117 117),Z599,Z599⟩,⟨(R u62 Z1516 62),(R Z5678 u100 100),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2401,Z6727,Z2401,Z2401⟩,⟨Z3522,(R Z7750 u28 28),Z3522,Z3522⟩⟩,⟨⟨Z782,(R Z5029 u109 109),Z782,Z782⟩,⟨Z1744,(R (R Z5806 u63 63) u127 127),Z1744,Z1744⟩,⟨(R u52 Z2672 52),(R Z6839 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z917,(R Z5088 u84 84),Z917,Z917⟩,⟨Z1791,(R Z5857 u117 117),Z1791,Z1791⟩,⟨Z2735,Z6866,Z2735,Z2735⟩⟩,⟨⟨Z261,Z4244,Z261,Z261⟩,⟨(R u7 Z1148 7),Z5258,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z6148,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R u121 Z2960 121),Z7152,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z436,Z4544,Z436,Z436⟩,⟨Z1369,(R (R Z5541 u63 63) u127 127),Z1369,Z1369⟩,⟨Z2254,(R Z6496 u28 28),Z2254,Z2254⟩,⟨Z3353,(R Z7470 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z652,(R (R Z4729 u63 63) u127 127),Z652,Z652⟩,⟨(R Z1602 u127 127),(R (R (R Z5707 u63 63) u100 100) u127 127),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u104 Z2485 104),Z6761,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3879,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R (R (R Z5130 u84 84) u100 100) u109 109),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1871,Z5902,Z1871,Z1871⟩,⟨(R u126 Z2809 126),Z6925,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z302 7),Z4348,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1193,(R Z5294 u117 117),Z1193,Z1193⟩,⟨Z2162,Z6232,Z2162,Z2162⟩,⟨(R u121 Z3048 121),Z7262,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4608 u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u90 Z1421 90),(R (R Z5607 u63 63) u127 127),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2299,Z6576,Z2299,Z2299⟩,⟨Z3413,Z7601,Z3413,Z3413⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z4952,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1654 u94 94),Z5741,(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u82 Z2605 82),(R Z6784 u80 80),(R u82 Z2605 82),(R u82 Z2605 82)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4114,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1051,(R (R Z5169 u84 84) u109 109),Z1051,Z1051⟩,⟨Z1931,Z6004,Z1931,Z1931⟩,⟨Z2858,Z6979,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4419 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R Z5427 u117 117),Z1224,Z1224⟩,⟨Z2200,(R Z6304 u80 80),Z2200,Z2200⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7332,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z581 76),(R (R (R Z4648 u63 63) u109 109) u127 127),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1472,(R (R Z5655 u100 100) u109 109),Z1472,Z1472⟩,⟨(R u62 Z2362 62),Z6672,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3470,(R Z7691 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u71 Z745 71),(R Z4992 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),(R (R Z5773 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z6818,Z2659,Z2659⟩,Z3713⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4171 u84 84),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u82 Z1103 82),(R (R Z5221 u63 63) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨Z1968,Z6068,Z1968,Z1968⟩,⟨(R Z2926 u116 116),(R Z7058 u28 28),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z4475 u100 100),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u121 Z1276 121),(R (R Z5502 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2234,Z6424,Z2234,Z2234⟩,⟨(R Z3315 u127 127),Z7370,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z606,(R (R Z4692 u63 63) u127 127),Z606,Z606⟩,⟨Z1555,(R (R (R (R Z5686 u63 63) u100 100) u109 109) u127 127),Z1555,Z1555⟩,⟨Z2423,Z6735,Z2423,Z2423⟩,⟨Z3530,(R Z7763 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z825 1),Z5037,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5816 u63 63) u127 127),Z1758,Z1758⟩,⟨(R u52 Z2676 52),(R Z6844 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z928,(R (R (R Z5101 u63 63) u84 84) u127 127),Z928,Z928⟩,⟨(R (R Z1816 u100 100) u103 103),(R (R Z5862 u63 63) u127 127),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨Z2744,Z6878,Z2744,Z2744⟩⟩,⟨⟨Z268,(R (R Z4251 u63 63) u127 127),Z268,Z268⟩,⟨(R u71 Z1163 71),(R Z5264 u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2095 57),Z6172,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7178 u28 28),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u90 (R u76 Z469 76) 90),Z4554,(R u90 (R u76 Z469 76) 90),(R u90 (R u76 Z469 76) 90)⟩,⟨Z1378,(R (R (R Z5565 u63 63) u109 109) u127 127),Z1378,Z1378⟩,⟨(R Z2267 u12 12),Z6508,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3372,Z7577,Z3372,Z3372⟩⟩,⟨⟨Z657,(R Z4904 u84 84),Z657,Z657⟩,⟨Z1606,Z5715,Z1606,Z1606⟩,⟨(R Z2503 u80 80),Z6768,(R Z2503 u80 80),(R Z2503 u80 80)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4064,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z980 52),(R (R Z5135 u84 84) u100 100),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1877,Z5950,Z1877,Z1877⟩,⟨(R u126 Z2816 126),(R (R Z6936 u28 28) u80 80),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4367 u63 63) u127 127),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1198,Z5301,Z1198,Z1198⟩,⟨Z2175,Z6248,Z2175,Z2175⟩,⟨Z3071,Z7275,Z3071,Z3071⟩⟩,⟨⟨Z519,(R (R Z4618 u63 63) u127 127),Z519,Z519⟩,⟨Z1427,(R (R Z5624 u63 63) u127 127),Z1427,Z1427⟩,⟨Z2310,Z6600,Z2310,Z2310⟩,⟨Z3425,Z7619,Z3425,Z3425⟩⟩,⟨⟨Z705,Z4966,Z705,Z705⟩,⟨Z1659,(R Z5748 u117 117),Z1659,Z1659⟩,⟨(R u52 Z2619 52),(R Z6790 u80 80),(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3665⟩⟩,⟨⟨⟨Z88,(R Z4124 u84 84),Z88,Z88⟩,⟨(R Z1073 u117 117),(R Z5180 u84 84),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1948 u40 40),Z6028,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6993 u28 28),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4428,(R (R u71 Z333 71) u103 103),(R (R u71 Z333 71) u103 103)⟩,⟨(R Z1231 u84 84),(R Z5443 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2210,(R Z6320 u80 80),Z2210,Z2210⟩,⟨(R u126 Z3197 126),Z7339,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z588 76),Z4663,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R Z1495 u94 94),(R Z5661 u100 100),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u62 Z2368 62),Z6715,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3500,(R Z7733 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u71 Z751 71),(R Z5000 u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1723,(R (R (R Z5785 u63 63) u117 117) u127 127),Z1723,Z1723⟩,⟨(R Z2663 u116 116),Z6823,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z4180 u84 84),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u82 Z1114 82),(R Z5231 u117 117),(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1993 7),Z6079,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2942 57),(R (R Z7072 u28 28) u80 80),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4486 u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u90 (R u82 Z1316 82) 90),(R Z5509 u100 100),(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨Z2238,Z6448,Z2238,Z2238⟩,⟨Z3320,(R (R Z7413 u28 28) u80 80),Z3320,Z3320⟩⟩,⟨⟨Z620,Z4704,Z620,Z620⟩,⟨Z1574,(R (R Z5694 u100 100) u117 117),Z1574,Z1574⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z6744,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3545,Z7783,Z3545,Z3545⟩⟩,⟨⟨(R u82 (R u65 Z845 65) 82),(R Z5052 u117 117),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨(R Z1762 u100 100),(R (R Z5828 u109 109) u117 117),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u52 Z2680 52),Z6849,(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3806,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u90 (R u82 Z895 82) 90),(R Z5060 u84 84),(R u90 (R u82 Z895 82) 90),(R u90 (R u82 Z895 82) 90)⟩,⟨Z1770,(R (R (R Z5837 u63 63) u109 109) u127 127),Z1770,Z1770⟩,⟨(R u52 Z2685 52),Z6856,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R (R Z5246 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u104 Z2071 104),Z6108,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2948 57),Z7100,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4504 u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1352,(R (R Z5520 u63 63) u127 127),Z1352,Z1352⟩,⟨Z2243,Z6464,Z2243,Z2243⟩,⟨Z3326,(R Z7427 u80 80),Z3326,Z3326⟩⟩,⟨⟨Z628,(R Z4714 u117 117),Z628,Z628⟩,⟨Z1581,(R Z5700 u100 100),Z1581,Z1581⟩,⟨Z2454,Z6752,Z2454,Z2454⟩,⟨Z3574,Z7822,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3868,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R (R Z5114 u63 63) u84 84) u127 127),Z942,Z942⟩,⟨(R u52 Z1826 52),(R Z5869 u117 117),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u62 Z2781 62),Z6897,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z291,(R Z4324 u100 100),Z291,Z291⟩,⟨(R u71 Z1172 71),(R (R Z5276 u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2125 121),(R Z6196 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3020 57),Z7218,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4582,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1387,(R Z5581 u117 117),Z1387,Z1387⟩,⟨(R u76 Z2275 76),(R Z6536 u28 28),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z676,(R Z4918 u84 84),Z676,Z676⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5729 u109 109),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u121 Z2541 121),Z6773,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1034,(R Z5154 u84 84),Z1034,Z1034⟩,⟨Z1894,(R Z5972 u80 80),Z1894,Z1894⟩,⟨Z2828,(R Z6961 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u7 Z316 7),(R Z4392 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1205,Z5310,Z1205,Z1205⟩,⟨(R Z2186 u122 122),Z6264,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7303 u80 80),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z535,(R Z4632 u109 109),Z535,Z535⟩,⟨(R u76 Z1439 76),(R (R Z5642 u63 63) u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2320,Z6628,Z2320,Z2320⟩,⟨Z3445,(R Z7646 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4978 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),Z5754,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2631,Z6809,Z2631,Z2631⟩,Z3674⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4144 u84 84) u100 100),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1079,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1079,Z1079⟩,⟨(R u104 Z1953 104),(R Z6044 u80 80),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R (R Z2902 u40 40) u64 64),Z7016,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4456 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1250 57),(R Z5451 u100 100),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2223,Z6404,Z2223,Z2223⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),(R Z7358 u28 28),(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z4672 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u62 Z1509 62),(R Z5670 u100 100),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u126 Z2393 126),Z6723,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3517,(R Z7741 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z774,Z5014,Z774,Z774⟩,⟨Z1734,(R Z5794 u109 109),Z1734,Z1734⟩,⟨(R u52 Z2669 52),Z6832,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u90 (R u82 Z908 82) 90),(R Z5070 u84 84),(R u90 (R u82 Z908 82) 90),(R u90 (R u82 Z908 82) 90)⟩,⟨Z1788,(R Z5853 u117 117),Z1788,Z1788⟩,⟨Z2729,Z6862,Z2729,Z2729⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4207 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5255 u100 100),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z6128,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u121 Z2957 121),(R Z7133 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4514,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1360,(R (R (R Z5531 u63 63) u100 100) u127 127),Z1360,Z1360⟩,⟨Z2248,Z6484,Z2248,Z2248⟩,⟨Z3341,(R (R Z7446 u28 28) u80 80),Z3341,Z3341⟩⟩,⟨⟨(R Z649 u109 109),Z4724,(R Z649 u109 109),(R Z649 u109 109)⟩,⟨Z1591,(R (R (R (R Z5704 u63 63) u100 100) u117 117) u127 127),Z1591,Z1591⟩,⟨(R (R Z2478 u40 40) u64 64),Z6757,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3876,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R (R Z5127 u84 84) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1833,Z5878,Z1833,Z1833⟩,⟨(R u62 Z2789 62),Z6920,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z296,(R Z4340 u109 109),Z296,Z296⟩,⟨Z1184,(R (R Z5288 u109 109) u117 117),Z1184,Z1184⟩,⟨Z2157,Z6212,Z2157,Z2157⟩,⟨(R u57 Z3034 57),(R Z7250 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u90 Z483 90),Z4594,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1391,(R Z5596 u100 100),Z1391,Z1391⟩,⟨(R u76 Z2287 76),(R Z6560 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3388,(R Z7596 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z687,(R Z4925 u100 100),Z687,Z687⟩,⟨Z1639,Z5736,Z1639,Z1639⟩,⟨Z2560,(R Z6781 u80 80),Z2560,Z2560⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4108 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1046,(R (R Z5161 u84 84) u117 117),Z1046,Z1046⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R Z5992 u28 28),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2848,Z6971,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z320 71),Z4412,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1212,(R Z5419 u100 100),Z1212,Z1212⟩,⟨Z2194,Z6284,Z2194,Z2194⟩,⟨Z3124,Z7323,Z3124,Z3124⟩⟩,⟨⟨(R u76 Z575 76),(R Z4644 u109 109),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1461,Z5650,Z1461,Z1461⟩,⟨(R u62 Z2356 62),Z6652,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3456,(R Z7688 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u7 Z723 7),Z4989,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z5766 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z6814,Z2656,Z2656⟩,Z3708⟩⟩,⟨⟨⟨Z141,(R Z4166 u84 84),Z141,Z141⟩,⟨(R Z1098 u18 18),(R (R (R Z5191 u63 63) u84 84) u127 127),(R Z1098 u18 18),(R Z1098 u18 18)⟩,⟨(R u104 Z1963 104),Z6057,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u104 Z2914 104),Z7026,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4470 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5487 u63 63) u109 109) u127 127),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2230,(R Z6412 u28 28),Z2230,Z2230⟩,⟨(R u126 Z3304 126),Z7366,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z602,Z4684,Z602,Z602⟩,⟨(R u62 Z1520 62),(R (R (R Z5679 u63 63) u100 100) u127 127),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2402,Z6728,Z2402,Z2402⟩,⟨Z3524,(R Z7751 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5032 u109 109) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1746,(R (R Z5810 u63 63) u127 127),Z1746,Z1746⟩,⟨(R u52 Z2673 52),(R Z6840 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z919,(R (R Z5090 u84 84) u100 100),Z919,Z919⟩,⟨Z1805,(R Z5858 u117 117),Z1805,Z1805⟩,⟨Z2738,Z6868,Z2738,Z2738⟩⟩,⟨⟨Z262,Z4248,Z262,Z262⟩,⟨(R u7 Z1149 7),(R Z5260 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2083,Z6156,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z7154,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z440,Z4548,Z440,Z440⟩,⟨Z1372,(R (R Z5550 u63 63) u127 127),Z1372,Z1372⟩,⟨Z2256,Z6497,Z2256,Z2256⟩,⟨Z3355,(R Z7568 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z653,(R (R Z4730 u63 63) u127 127),Z653,Z653⟩,⟨(R Z1603 u127 127),(R Z5709 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u104 Z2488 104),(R Z6764 u80 80),(R u104 Z2488 104),(R u104 Z2488 104)⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3881,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R (R Z5131 u84 84) u100 100),Z969,Z969⟩,⟨Z1873,Z5906,Z1873,Z1873⟩,⟨(R u126 Z2812 126),Z6926,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4356 u117 117),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1194,(R (R Z5297 u63 63) u127 127),Z1194,Z1194⟩,⟨Z2169,(R Z6236 u80 80),Z2169,Z2169⟩,⟨(R u121 Z3058 121),Z7265,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z515 u12 12),Z4610,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u90 (R u76 Z1423 76) 90),(R (R Z5616 u63 63) u127 127),(R u90 (R u76 Z1423 76) 90),(R u90 (R u76 Z1423 76) 90)⟩,⟨Z2304,Z6580,Z2304,Z2304⟩,⟨Z3415,Z7605,Z3415,Z3415⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z4954 u100 100),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R (R Z1655 u80 80) u94 94),(R (R Z5742 u63 63) u127 127),(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6785 u80 80),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3651⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4116,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1054,(R (R (R (R Z5171 u63 63) u84 84) u109 109) u127 127),Z1054,Z1054⟩,⟨Z1933,Z6008,Z1933,Z1933⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6982 u28 28),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4420 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1228,(R (R Z5430 u63 63) u127 127),Z1228,Z1228⟩,⟨Z2204,(R Z6308 u80 80),Z2204,Z2204⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7333 u28 28),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4650,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1484,(R Z5656 u100 100),Z1484,Z1484⟩,⟨(R u62 Z2364 62),Z6700,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3471,(R Z7693 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4994 u100 100) u109 109),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),Z5777,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u116 116),(R Z6819 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3716⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4172 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1105,Z5222,Z1105,Z1105⟩,⟨Z1975,Z6072,Z1975,Z1975⟩,⟨(R u57 Z2935 57),Z7059,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4476 u100 100),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u121 Z1277 121),(R (R (R Z5505 u63 63) u117 117) u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2235,Z6428,Z2235,Z2235⟩,⟨Z3317,Z7379,Z3317,Z3317⟩⟩,⟨⟨Z609,(R Z4696 u117 117),Z609,Z609⟩,⟨Z1558,(R Z5691 u100 100),Z1558,Z1558⟩,⟨(R Z2425 u63 63),Z6740,(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3531,Z7769,Z3531,Z3531⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z5041 u63 63) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1759 u100 100),(R Z5821 u109 109),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u52 Z2677 52),(R Z6845 u28 28),(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z932,(R (R Z5103 u84 84) u100 100),Z932,Z932⟩,⟨(R Z1817 u103 103),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2772,Z6882,Z2772,Z2772⟩⟩,⟨⟨Z269,(R (R Z4252 u63 63) u127 127),Z269,Z269⟩,⟨(R u71 Z1165 71),Z5265,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2112 121),(R Z6176 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7179,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4560 u109 109),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1379,(R (R Z5571 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2269,Z6512,Z2269,Z2269⟩,⟨Z3373,(R Z7578 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z660,(R Z4907 u84 84),Z660,Z660⟩,⟨Z1608,(R (R Z5716 u63 63) u127 127),Z1608,Z1608⟩,⟨Z2507,(R Z6769 u28 28),Z2507,Z2507⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4069,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u52 Z989 52),(R (R Z5136 u84 84) u100 100),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1879,Z5956,Z1879,Z1879⟩,⟨(R u126 Z2818 126),(R Z6937 u80 80),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4368 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1199,(R (R Z5302 u63 63) u127 127),Z1199,Z1199⟩,⟨Z2177,Z6252,Z2177,Z2177⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7295 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4619 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1430 76),(R Z5626 u109 109),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2313,Z6604,Z2313,Z2313⟩,⟨Z3427,Z7622,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z707 7),(R Z4967 u100 100),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u52 Z2620 52),(R Z6792 u80 80),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3666⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4132 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1074 u117 117),(R Z5181 u84 84),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1949,Z6032,Z1949,Z1949⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6994 u28 28),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4432,Z334,Z334⟩,⟨Z1232,(R Z5445 u100 100),Z1232,Z1232⟩,⟨Z2217,(R Z6324 u80 80),Z2217,Z2217⟩,⟨(R u126 Z3198 126),(R Z7343 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z592 76),Z4666,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1496 u94 94),(R (R (R Z5662 u63 63) u100 100) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u126 Z2386 126),(R Z6716 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z7734 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R Z754 u80 80),(R (R (R Z5001 u63 63) u100 100) u127 127),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1724,Z5786,Z1724,Z1724⟩,⟨(R Z2664 u116 116),Z6826,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3737⟩⟩,⟨⟨⟨Z194,(R Z4182 u84 84),Z194,Z194⟩,⟨(R u82 Z1121 82),Z5233,(R u82 Z1121 82),(R u82 Z1121 82)⟩,⟨(R u7 Z1995 7),Z6080,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2943 57),(R Z7073 u80 80),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4488 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5510,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨Z2239,Z6452,Z2239,Z2239⟩,⟨Z3321,(R Z7416 u80 80),Z3321,Z3321⟩⟩,⟨⟨Z621,(R (R Z4706 u63 63) u127 127),Z621,Z621⟩,⟨(R Z1577 u63 63),(R Z5695 u100 100),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2449 u103 103) u109 109),Z6745,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3546,Z7797,Z3546,Z3546⟩⟩,⟨⟨(R u82 (R u65 Z847 65) 82),(R (R (R Z5053 u63 63) u117 117) u127 127),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1763,(R (R (R Z5831 u63 63) u109 109) u127 127),Z1763,Z1763⟩,⟨(R u52 Z2681 52),Z6850,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3808,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 Z897 82),(R (R Z5061 u84 84) u100 100),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1771,(R (R Z5842 u63 63) u127 127),Z1771,Z1771⟩,⟨(R u52 Z2686 52),Z6857,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4196,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5247 u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z2072 104),(R Z6112 u80 80),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u121 Z2954 121),Z7107,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4508 u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1353,(R (R Z5524 u100 100) u109 109),Z1353,Z1353⟩,⟨Z2244,Z6468,Z2244,Z2244⟩,⟨Z3333,(R Z7437 u80 80),Z3333,Z3333⟩⟩,⟨⟨Z631,(R Z4716 u117 117),Z631,Z631⟩,⟨Z1582,(R (R (R Z5701 u63 63) u100 100) u127 127),Z1582,Z1582⟩,⟨Z2458,(R Z6754 u28 28),Z2458,Z2458⟩,⟨Z3575,Z7827,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3873,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5119 u84 84) u109 109),Z943,Z943⟩,⟨Z1827,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1827,Z1827⟩,⟨(R u62 Z2783 62),Z6910,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z293,Z4328,Z293,Z293⟩,⟨(R u71 Z1174 71),Z5279,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2131 u109 109),Z6200,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u57 Z3021 57),Z7220,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u90 (R u76 Z480 76) 90),Z4584,(R u90 (R u76 Z480 76) 90),(R u90 (R u76 Z480 76) 90)⟩,⟨Z1388,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1388,Z1388⟩,⟨(R u76 Z2278 76),(R Z6544 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z677,(R (R (R Z4920 u63 63) u84 84) u127 127),Z677,Z677⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5730 u109 109),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u121 Z2542 121),Z6776,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4090 u109 109),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1038,(R Z5155 u84 84),Z1038,Z1038⟩,⟨Z1895,Z5980,Z1895,Z1895⟩,⟨Z2829,Z6962,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z317 7),(R Z4405 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1206,(R (R Z5311 u63 63) u127 127),Z1206,Z1206⟩,⟨(R Z2187 u122 122),Z6268,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3120 u122 122),(R Z7306 u80 80),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z538,(R (R Z4633 u109 109) u117 117),Z538,Z538⟩,⟨Z1447,(R (R Z5646 u63 63) u127 127),Z1447,Z1447⟩,⟨Z2348,Z6632,Z2348,Z2348⟩,⟨Z3446,(R Z7648 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z719 7),(R Z4979 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),Z5759,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z6810,Z2632,Z2632⟩,Z3675⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4154 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1080,(R (R Z5187 u84 84) u117 117),Z1080,Z1080⟩,⟨(R u104 Z1954 104),Z6052,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u104 Z2907 104),Z7018,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨(R u7 Z340 7),Z4464,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),(R (R (R Z5453 u63 63) u100 100) u127 127),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2224,Z6408,Z2224,Z2224⟩,⟨(R u126 Z3301 126),(R Z7359 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z4674,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u62 Z1510 62),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u126 Z2394 126),Z6724,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3519,(R Z7744 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z779 u12 12),Z5019,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1735,(R (R (R Z5795 u63 63) u109 109) u127 127),Z1735,Z1735⟩,⟨(R u52 Z2670 52),Z6833,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 (R u82 Z910 82) 90),(R Z5071 u84 84),(R u90 (R u82 Z910 82) 90),(R u90 (R u82 Z910 82) 90)⟩,⟨Z1789,Z5854,Z1789,Z1789⟩,⟨Z2731,Z6863,Z2731,Z2731⟩⟩,⟨⟨Z247,(R Z4208 u100 100),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5256 u100 100),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),(R Z6132 u28 28),(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R u121 Z2958 121),Z7145,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4530,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1363 u28 28),(R Z5534 u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2250,Z6492,Z2250,Z2250⟩,⟨Z3351,(R Z7454 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z4727 u63 63) u127 127),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨Z1600,(R Z5705 u100 100),Z1600,Z1600⟩,⟨(R (R Z2480 u40 40) u64 64),Z6758,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3877,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R (R Z5128 u84 84) u100 100),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u52 Z1834 52),Z5886,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u62 Z2790 62),(R Z6922 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z297,Z4343,Z297,Z297⟩,⟨Z1187,(R Z5290 u109 109),Z1187,Z1187⟩,⟨Z2159,Z6220,Z2159,Z2159⟩,⟨(R u121 Z3046 121),(R Z7253 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z485 90),Z4600,(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1392,(R (R (R Z5597 u63 63) u100 100) u127 127),Z1392,Z1392⟩,⟨(R Z2289 u100 100),(R Z6568 u28 28),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3390,Z7598,Z3390,Z3390⟩⟩,⟨⟨Z696,Z4934,Z696,Z696⟩,⟨Z1650,(R (R Z5737 u63 63) u127 127),Z1650,Z1650⟩,⟨(R Z2585 u18 18),(R Z6782 u80 80),(R Z2585 u18 18),(R Z2585 u18 18)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4111,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1047,(R Z5163 u84 84),Z1047,Z1047⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),Z5996,(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨(R Z2849 u63 63),(R Z6972 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4416,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1217,(R Z5423 u109 109),Z1217,Z1217⟩,⟨Z2196,Z6292,Z2196,Z2196⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7325,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u76 Z576 76),(R (R (R Z4646 u63 63) u109 109) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1469,(R (R Z5651 u63 63) u127 127),Z1469,Z1469⟩,⟨(R u62 Z2358 62),Z6660,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3458,(R Z7689 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4990 u63 63) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),(R (R (R Z5767 u63 63) u109 109) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z6815,Z2657,Z2657⟩,Z3710⟩⟩,⟨⟨⟨Z157,(R Z4168 u84 84),Z157,Z157⟩,⟨Z1100,(R (R (R Z5192 u63 63) u84 84) u127 127),Z1100,Z1100⟩,⟨(R u104 Z1965 104),Z6060,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u104 Z2920 104),Z7046,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4471 u100 100),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R Z5493 u63 63) u127 127),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2232,Z6416,Z2232,Z2232⟩,⟨(R u126 Z3305 126),Z7367,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z603,Z4688,Z603,Z603⟩,⟨Z1553,(R (R Z5680 u100 100) u109 109),Z1553,Z1553⟩,⟨Z2403,Z6731,Z2403,Z2403⟩,⟨Z3525,(R Z7753 u28 28),Z3525,Z3525⟩⟩,⟨⟨Z811,(R Z5034 u109 109),Z811,Z811⟩,⟨Z1755,(R Z5812 u117 117),Z1755,Z1755⟩,⟨(R u52 Z2674 52),(R Z6841 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z922,(R (R Z5094 u84 84) u109 109),Z922,Z922⟩,⟨(R (R Z1813 u100 100) u103 103),(R (R (R Z5859 u63 63) u117 117) u127 127),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨Z2740,Z6870,Z2740,Z2740⟩⟩,⟨⟨Z263,(R (R Z4249 u63 63) u127 127),Z263,Z263⟩,⟨(R u71 Z1158 71),Z5261,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2086 57),Z6160,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),Z7155,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R Z4550 u63 63) u127 127),(R (R Z461 u12 12) u26 26),(R (R Z461 u12 12) u26 26)⟩,⟨Z1373,(R (R Z5558 u63 63) u127 127),Z1373,Z1373⟩,⟨Z2259,Z6500,Z2259,Z2259⟩,⟨Z3357,Z7569,Z3357,Z3357⟩⟩,⟨⟨Z654,(R (R Z4731 u63 63) u127 127),Z654,Z654⟩,⟨(R Z1604 u127 127),Z5710,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u104 Z2491 104),Z6766,(R u104 Z2491 104),(R u104 Z2491 104)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4052 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R Z5132 u84 84) u100 100),Z976,Z976⟩,⟨Z1874,Z5930,Z1874,Z1874⟩,⟨(R u126 Z2813 126),Z6928,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z304 7),Z4360,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1195,(R Z5299 u117 117),Z1195,Z1195⟩,⟨Z2171,Z6244,Z2171,Z2171⟩,⟨(R u121 Z3059 121),Z7268,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z517 u12 12),Z4612,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R u90 Z1424 90),Z5618,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2306,Z6588,Z2306,Z2306⟩,⟨Z3422,Z7612,Z3422,Z3422⟩⟩,⟨⟨(R Z703 u94 94),Z4959,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1656 u80 80) u94 94),(R (R Z5746 u63 63) u127 127),(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨Z2613,(R Z6786 u80 80),Z2613,Z2613⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4119 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1070,(R (R (R Z5177 u63 63) u84 84) u127 127),Z1070,Z1070⟩,⟨Z1934,Z6016,Z1934,Z1934⟩,⟨(R (R Z2874 u103 103) u117 117),Z6985,(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4423 u100 100),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1229 u84 84),(R Z5431 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2206,(R (R Z6312 u28 28) u80 80),Z2206,Z2206⟩,⟨(R (R u62 Z3194 62) u64 64),Z7334,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨(R u76 Z586 76),Z4654,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1485,(R (R Z5659 u100 100) u117 117),Z1485,Z1485⟩,⟨(R u62 Z2365 62),Z6708,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3472,Z7701,Z3472,Z3472⟩⟩,⟨⟨(R u71 Z748 71),(R Z4995 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R (R Z5778 u63 63) u127 127),Z1706,Z1706⟩,⟨(R Z2661 u116 116),Z6821,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3729⟩⟩,⟨⟨⟨Z164,(R (R Z4176 u84 84) u117 117),Z164,Z164⟩,⟨(R u82 Z1108 82),(R Z5223 u100 100),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1990 7),Z6076,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2936 57),Z7064,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨Z387,(R Z4478 u100 100),Z387,Z387⟩,⟨(R u121 Z1279 121),(R (R Z5507 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2236,Z6436,Z2236,Z2236⟩,⟨Z3318,Z7384,Z3318,Z3318⟩⟩,⟨⟨Z615,Z4700,Z615,Z615⟩,⟨Z1564,(R (R (R Z5692 u63 63) u100 100) u127 127),Z1564,Z1564⟩,⟨(R Z2427 u63 63),Z6741,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3533,Z7778,Z3533,Z3533⟩⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R Z5047 u117 117),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨(R Z1760 u100 100),(R (R (R Z5822 u63 63) u109 109) u127 127),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u52 Z2678 52),(R Z6847 u28 28),(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3861,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R (R Z5107 u84 84) u109 109),Z938,Z938⟩,⟨Z1820,Z5866,Z1820,Z1820⟩,⟨(R u62 Z2774 62),(R Z6891 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z270,Z4313,Z270,Z270⟩,⟨(R u71 Z1167 71),Z5266,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),Z6184,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7185,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u90 Z472 90),Z4566,(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1381,(R (R Z5576 u63 63) u127 127),Z1381,Z1381⟩,⟨Z2271,Z6520,Z2271,Z2271⟩,⟨Z3375,Z7581,Z3375,Z3375⟩⟩,⟨⟨Z663,(R (R Z4909 u84 84) u100 100),Z663,Z663⟩,⟨Z1609,Z5723,Z1609,Z1609⟩,⟨(R u57 Z2512 57),Z6770,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4072,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R (R (R (R Z5137 u63 63) u84 84) u100 100) u127 127),Z1023,Z1023⟩,⟨Z1885,Z5960,Z1885,Z1885⟩,⟨(R Z2821 u117 117),(R Z6939 u80 80),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z310 7),Z4369,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1200,(R Z5307 u117 117),Z1200,Z1200⟩,⟨Z2180,(R Z6253 u28 28),Z2180,Z2180⟩,⟨Z3103,(R (R Z7297 u28 28) u80 80),Z3103,Z3103⟩⟩,⟨⟨(R u76 Z523 76),(R (R Z4620 u63 63) u127 127),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u90 (R u76 Z1432 76) 90),(R Z5630 u109 109),(R u90 (R u76 Z1432 76) 90),(R u90 (R u76 Z1432 76) 90)⟩,⟨Z2316,Z6608,Z2316,Z2316⟩,⟨Z3428,(R Z7633 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z710 7),(R Z4971 u109 109),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),Z5750,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u52 Z2622 52),Z6806,(R u52 Z2622 52),(R u52 Z2622 52)⟩,Z3668⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4134 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1075 u117 117),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1950 u40 40),Z6036,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨Z2878,(R Z6997 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4434,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u84 84),(R (R Z5446 u100 100) u109 109),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2220,(R Z6328 u80 80),Z2220,Z2220⟩,⟨(R u126 Z3201 126),(R Z7353 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z4668,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R Z1497 u94 94),(R Z5663 u100 100),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u126 Z2388 126),Z6718,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,(R Z7735 u28 28),Z3503,Z3503⟩⟩,⟨⟨Z762,Z5010,Z762,Z762⟩,⟨Z1726,(R (R Z5787 u63 63) u127 127),Z1726,Z1726⟩,⟨Z2665,(R Z6829 u28 28),Z2665,Z2665⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4184 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5234 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1996 7),Z6092,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2945 57),(R Z7078 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4490 u100 100),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u90 (R u82 Z1328 82) 90),(R Z5513 u109 109),(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨Z2240,(R Z6453 u28 28),Z2240,Z2240⟩,⟨Z3322,(R Z7417 u80 80),Z3322,Z3322⟩⟩,⟨⟨Z623,(R (R Z4707 u63 63) u127 127),Z623,Z623⟩,⟨(R Z1578 u63 63),(R Z5696 u100 100),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),Z6748,(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3547,Z7799,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5056 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1764 u100 100),(R (R Z5833 u109 109) u117 117),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u52 Z2682 52),Z6852,(R u52 Z2682 52),(R u52 Z2682 52)⟩,Z3783⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34998 ok34998)
