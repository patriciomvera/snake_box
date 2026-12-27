import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s27505 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 954875280248963148) (lf 155653) (lf 155653)) (node (lf 15369281669) (lf 125351036895272) (lf 15369281669) (lf 15369281669)) (node (lf 14027432133) (lf 1080966172667199546) (lf 14027432133) (lf 14027432133)) (node (lf 3408169) (lf 87970057289736) (lf 3408169) (lf 3408169))) (node (node (lf 1155211) (lf 900803493189976088) (lf 1155211) (lf 1155211)) (node (lf 3154468903) (lf 128649974825000) (lf 3154468903) (lf 3154468903)) (node (lf 14295793812) (lf 1008911877701107776) (lf 14295793812) (lf 14295793812)) (node (lf 3375457) (lf 82473304375316) (lf 3375457) (lf 3375457))) (node (node (lf 10268876947) (lf 94568469332008) (lf 10268876947) (lf 10268876947)) (node (lf 12752216218) (lf 1008900880974135340) (lf 12752216218) (lf 12752216218)) (node (lf 1612349146650951718) (lf 8412724216084984234060) (lf 1612349146650951718) (lf 1612349146650951718)) (node (lf 837753102634795032) (lf 891813892027105312) (lf 837753102634795032) (lf 837753102634795032))) (node (node (lf 87971467575436) (lf 1026930676673052744) (lf 87971467575436) (lf 87971467575436)) (node (lf 125908377182341) (lf 1053958868151468086) (lf 125908377182341) (lf 125908377182341)) (node (lf 811091) (lf 119854821326938) (lf 811091) (lf 811091)) (node (lf 1008900883591462956) (lf 1044939578966261808) (lf 1008900883591462956) (lf 1008900883591462956)))) (node (node (node (lf 1597579) (lf 128651921014870) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 954868679756480552) (lf 26940786663433) (lf 26940786663433)) (node (lf 14966989007) (lf 1026922977675739194) (lf 14966989007) (lf 14966989007)) (node (lf 3473719) (lf 1044931879700398088) (lf 3473719) (lf 3473719))) (node (node (lf 1187979) (lf 774702706844860440) (lf 1187979) (lf 1187979)) (node (lf 26941189365801) (lf 1080958476085542956) (lf 26941189365801) (lf 26941189365801)) (node (lf 122060489179290) (lf 8633995070778330677320) (lf 122060489179290) (lf 122060489179290)) (node (lf 3539303) (lf 828750302432985110) (lf 3539303) (lf 3539303))) (node (node (lf 84022336846697872777953286) (lf 864785696924631084) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953575599) (lf 1008900882584829996) (lf 12953575599) (lf 12953575599)) (node (lf 131407411765419) (lf 1053958868151484500) (lf 131407411765419) (lf 131407411765419)) (node (lf 94568470110252) (lf 828759099465662500) (lf 94568470110252) (lf 94568470110252))) (node (node (lf 12819095707) (lf 116558702362708) (lf 12819095707) (lf 12819095707)) (node (lf 109964519030918) (lf 125352379449398) (lf 109964519030918) (lf 109964519030918)) (node (lf 1827007) (lf 128650914381926) (lf 1827007) (lf 1827007)) (node (lf 116557292929078) (lf 13289062470) (lf 116557292929078) (lf 116557292929078)))) (node (node (node (lf 11074084997) (lf 1053967664244621323) (lf 11074084997) (lf 11074084997)) (node (lf 129205167022243) (lf 109959216431144) (lf 129205167022243) (lf 129205167022243)) (node (lf 101553901283135817486237712) (lf 918839882871832640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3547567) (lf 7231799293808627335180) (lf 3547567) (lf 3547567))) (node (node (lf 2214731789) (lf 7527172385566955733016) (lf 2214731789) (lf 2214731789)) (node (lf 864788446912544912) (lf 8043645201829859950636) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1843297) (lf 981894676775387208) (lf 1843297) (lf 1843297)) (node (lf 3506547) (lf 1044931880639922198) (lf 3506547) (lf 3506547))) (node (node (lf 101715094462613) (lf 10469687350) (lf 101715094462613) (lf 101715094462613)) (node (lf 869299194036617376) (lf 981886979388424246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 62129856929839) (lf 1053958868151615572) (lf 62129856929839) (lf 62129856929839)) (node (lf 128653330571370) (lf 7305703377987562766374) (lf 128653330571370) (lf 128653330571370))) (node (node (lf 106113677893785) (lf 1080987066341130336) (lf 106113677893785) (lf 106113677893785)) (node (lf 936859236700815496) (lf 864793391090106426) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 3178765) (lf 11141079078) (lf 3178765) (lf 3178765)) (node (lf 102261426962443) (lf 1044943978355015748) (lf 102261426962443) (lf 102261426962443)))) (node (node (node (lf 1630343) (lf 131950456012912) (lf 1630343) (lf 1630343)) (node (lf 11068316686594672508940) (lf 116556286296104) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 8855446076609906933904) (lf 981890277923536960) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 3473749) (lf 828759097855049740) (lf 3473749) (lf 3473749))) (node (node (lf 11879587985) (lf 1080947480969527320) (lf 11879587985) (lf 11879587985)) (node (lf 1396149973036711974) (lf 8043699245025388494892) (lf 1396149973036711974) (lf 1396149973036711974)) (node (lf 1876069) (lf 8412670172889455689804) (lf 1876069) (lf 1876069)) (node (lf 3473789) (lf 90170288537626) (lf 3473789) (lf 3473789))) (node (node (lf 102814874558611) (lf 102265051349050) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 981894675969933366) (lf 55530505183301) (lf 55530505183301)) (node (lf 202317723467824) (lf 1053967664244621398) (lf 202317723467824) (lf 202317723467824)) (node (lf 9060532264) (lf 828759099868315690) (lf 9060532264) (lf 9060532264))) (node (node (lf 2885984291) (lf 918828887084204072) (lf 2885984291) (lf 2885984291)) (node (lf 8634058124478226456714) (lf 918836585410691130) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 3490073) (lf 127556637384774) (lf 3490073) (lf 3490073)) (node (lf 1053947874981527616) (lf 15973810286) (lf 1053947874981527616) (lf 1053947874981527616))))) (node (node (node (node (lf 548899) (lf 1080976069815566412) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 900822184887795752) (lf 56628540153895) (lf 56628540153895)) (node (lf 936861435992506508) (lf 981886980193992762) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 3244331) (lf 828752500516749320) (lf 3244331) (lf 3244331))) (node (node (lf 1155085) (lf 1026904284635398168) (lf 1155085) (lf 1155085)) (node (lf 7449468967) (lf 128650914381864) (lf 7449468967) (lf 7449468967)) (node (lf 1540282755446358086) (lf 1026926276210622528) (lf 1540282755446358086) (lf 1540282755446358086)) (node (lf 3490145) (lf 1044923084412551188) (lf 3490145) (lf 3490145))) (node (node (lf 10537345173) (lf 112160655638568) (lf 10537345173) (lf 10537345173)) (node (lf 4094124077) (lf 1080958476085805100) (lf 4094124077) (lf 4094124077)) (node (lf 15638233288) (lf 1026932872072429644) (lf 15638233288) (lf 15638233288)) (node (lf 954846692946640920) (lf 7305793446681575456800) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 4228128799) (lf 109961632743496) (lf 4228128799) (lf 4228128799)) (node (lf 8412670170696942895236) (lf 128649974693942) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 958565) (lf 1026943867188707424) (lf 958565) (lf 958565)) (node (lf 94564845453323) (lf 1044943977012838448) (lf 94564845453323) (lf 94564845453323)))) (node (node (node (lf 7158066364012550996100) (lf 119853613269003) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1333091880732491784) (lf 1026926274868150312) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 16040714443) (lf 8855491099955487916090) (lf 16040714443) (lf 16040714443)) (node (lf 3440955) (lf 1044939576281907208) (lf 3440955) (lf 3440955))) (node (node (lf 1695889) (lf 7527109335172172431384) (lf 1695889) (lf 1695889)) (node (lf 62125695672361) (lf 7822257251347178405932) (lf 62125695672361) (lf 62125695672361)) (node (lf 53332690034767) (lf 8412670170690432434248) (lf 53332690034767) (lf 53332690034767)) (node (lf 3457387) (lf 6125057705276382412822) (lf 3457387) (lf 3457387))) (node (node (lf 711652314142883974) (lf 94568469676076) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 864796144299262110) (lf 1026915281094344748) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1925325) (lf 981901273845153876) (lf 1925325) (lf 1925325)) (node (lf 105563586355264) (lf 127555698196516) (lf 105563586355264) (lf 105563586355264))) (node (node (lf 14966841503) (lf 119857237147734) (lf 14966841503) (lf 14966841503)) (node (lf 44535120453701) (lf 128650914381878) (lf 44535120453701) (lf 44535120453701)) (node (lf 3195139) (lf 720658411603361814) (lf 3195139) (lf 3195139)) (node (lf 9060532278) (lf 13960151120) (lf 9060532278) (lf 9060532278)))) (node (node (node (lf 13221601413) (lf 125353654681700) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 1008918473160097832) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085556937) (lf 918839883945574464) (lf 123709085556937) (lf 123709085556937)) (node (lf 3227975) (lf 6125012663782550487052) (lf 3227975) (lf 3227975))) (node (node (lf 3288473609) (lf 8855337958876459368472) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564880016) (lf 8633941012189639344172) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 193520556703776) (lf 8412724213885960978504) (lf 193520556703776) (lf 193520556703776)) (node (lf 3408249) (lf 1071957876451164182) (lf 3408249) (lf 3408249))) (node (node (lf 101715631349897) (lf 128653330300982) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115221553312) (lf 1053944574500094006) (lf 106115221553312) (lf 106115221553312)) (node (lf 13503521126143666798638) (lf 1053958869091172436) (lf 13503521126143666798638) (lf 13503521126143666798638)) (node (lf 10470121592) (lf 127555698212902) (lf 10470121592) (lf 10470121592))) (node (node (lf 123708011454621) (lf 1080989265364385892) (lf 123708011454621) (lf 123708011454621)) (node (lf 1044949476249731208) (lf 8043681238323460374586) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 3162383) (lf 101166881873968) (lf 3162383) (lf 3162383)) (node (lf 102263910498362) (lf 122058944790596) (lf 102263910498362) (lf 102263910498362)))) (node (node (node (lf 79790579942186610048679940) (lf 900805697582202904) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 11879686315) (lf 131948912230440) (lf 11879686315) (lf 11879686315)) (node (lf 5704933395) (lf 1053947873035206720) (lf 5704933395) (lf 5704933395)) (node (lf 3408215) (lf 882806691430170636) (lf 3408215) (lf 3408215))) (node (node (lf 1543675923) (lf 981868289704280088) (lf 1543675923) (lf 1543675923)) (node (lf 12953526425) (lf 8633995055385167888428) (lf 12953526425) (lf 12953526425)) (node (lf 1603345245796859940) (lf 981896874993303628) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 83571943604235) (lf 6125057710773940551712) (lf 83571943604235) (lf 83571943604235))) (node (node (lf 120409073901723) (lf 105563585953856) (lf 120409073901723) (lf 120409073901723)) (node (lf 55530505150469) (lf 954875276826345526) (lf 55530505150469) (lf 55530505150469)) (node (lf 132507192074417) (lf 131948912361558) (lf 132507192074417) (lf 132507192074417)) (node (lf 131950724382760) (lf 936849888971980842) (lf 131950724382760) (lf 131950724382760))) (node (node (lf 11476967587) (lf 1008900880973791272) (lf 11476967587) (lf 11476967587)) (node (lf 44535388921925) (lf 954865381355978810) (lf 44535388921925) (lf 44535388921925)) (node (lf 3178785) (lf 127558247997534) (lf 3178785) (lf 3178785)) (lf 105562176946240)))) (node (node (node (node (lf 1204357) (lf 116557293076564) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 981886979388424232) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7449747535) (lf 8412724206189379584058) (lf 7449747535) (lf 7449747535)) (node (lf 3391789) (lf 6494001586253917896712) (lf 3391789) (lf 3391789))) (node (node (lf 95118293082253) (lf 7527046284777389129752) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819243183) (lf 900814488306368556) (lf 12819243183) (lf 12819243183)) (node (lf 52232909840411) (lf 1053947873974894656) (lf 52232909840411) (lf 52232909840411)) (node (lf 3424613) (lf 12349243412) (lf 3424613) (lf 3424613))) (node (node (lf 10537312389) (lf 123155772080168) (lf 10537312389) (lf 10537312389)) (node (lf 35738356211743) (lf 981879283612598316) (lf 35738356211743) (lf 35738356211743)) (node (lf 61030076801099) (lf 1053954470105104460) (lf 61030076801099) (lf 61030076801099)) (node (lf 1026904286984699928) (lf 1044943975939096608) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 6375596059) (lf 1026932875696308300) (lf 6375596059) (lf 6375596059)) (node (lf 56630151028807) (lf 1080983764853276726) (lf 56630151028807) (lf 56630151028807)) (node (lf 25233924212) (lf 123153356210272) (lf 25233924212) (lf 25233924212)) (node (lf 1080958477629521964) (lf 15570698288) (lf 1080958477629521964) (lf 1080958477629521964)))) (node (node (node (lf 4630585349) (lf 123152148201483) (lf 4630585349) (lf 4630585349)) (node (lf 90068884478223274941366282) (lf 105561169854504) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843434573) (lf 7822320312737077985344) (lf 62127843434573) (lf 62127843434573)) (node (lf 3326271) (lf 114358336749576) (lf 3326271) (lf 3326271))) (node (node (lf 1302663) (lf 8633913979596758794264) (lf 1302663) (lf 1302663)) (node (lf 62126769446929) (lf 8412553061706957799468) (lf 62126769446929) (lf 62126769446929)) (node (lf 123710025195727) (lf 954873080219074632) (lf 123710025195727) (lf 123710025195727)) (node (lf 3408241) (lf 6494001593950499291158) (lf 3408241) (lf 3408241))) (node (node (lf 1253401) (lf 1053936881274535980) (lf 1253401) (lf 1253401)) (node (lf 1441187619047702560) (lf 8855491092258906521644) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 1974445) (lf 8412724220483030745172) (lf 1974445) (lf 1974445)) (node (lf 116558702633044) (lf 114360215797796) (lf 116558702633044) (lf 116558702633044))) (node (node (lf 53330676293657) (lf 131951865233494) (lf 53330676293657) (lf 53330676293657)) (node (lf 1477224663142154308) (lf 7822284280641524072506) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 3514795) (lf 10067337238) (lf 3514795) (lf 3514795)) (node (lf 131950724382774) (lf 15973417070) (lf 131950724382774) (lf 131950724382774)))) (node (node (node (lf 1105927) (lf 131948912361483) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1080976068271767592) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085556881) (lf 954868679890862144) (lf 123709085556881) (lf 123709085556881)) (node (lf 3195211) (lf 90169349013516) (lf 3195211) (lf 3195211))) (node (node (lf 5436219409) (lf 954846689658306584) (lf 5436219409) (lf 5436219409)) (node (lf 12416491669) (lf 7822320301741961707564) (lf 12416491669) (lf 12416491669)) (node (lf 123709957996704) (lf 8634103157169387765832) (lf 123709957996704) (lf 123709957996704)) (node (lf 3506553) (lf 1044942875756363798) (lf 3506553) (lf 3506553))) (node (node (lf 828750302635262088) (lf 900822190525055034) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 6644359235) (lf 954868679756480566) (lf 6644359235) (lf 6644359235)) (node (lf 16040943823) (lf 119853613269078) (lf 16040943823) (lf 16040943823)) (node (lf 105562176487464) (lf 108862791794726) (lf 105562176487464) (lf 105562176487464))) (node (node (lf 7084274890716363292816) (lf 10469965926) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 99739700883462732043010058) (lf 8633977048683239768122) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 3195157) (lf 11812167728) (lf 3195157) (lf 3195157)) (node (lf 105562176667712) (lf 114362497499206) (lf 105562176667712) (lf 105562176667712)))) (node (node (node (lf 684626317392527492) (lf 1008892088639291416) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879686309) (lf 119854821228584) (lf 11879686309) (lf 11879686309)) (node (lf 46734814781461) (lf 8412697187890150195264) (lf 46734814781461) (lf 46734814781461)) (node (lf 3359067) (lf 127555697999884) (lf 3359067) (lf 3359067))) (node (node (lf 10134659219) (lf 8634103130781108699160) (lf 10134659219) (lf 10134659219)) (node (lf 33539064487963) (lf 8043735273822407524396) (lf 33539064487963) (lf 33539064487963)) (node (lf 15369543845) (lf 1080976068271849548) (lf 15369543845) (lf 15369543845)) (node (lf 123154362793995) (lf 1044925284241145888) (lf 123154362793995) (lf 123154362793995))) (node (node (lf 8043618172539944263818) (lf 1053947876390813760) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 117111747289283) (lf 1026932871938015286) (lf 117111747289283) (lf 117111747289283)) (node (lf 16174948529) (lf 8412724223781565628506) (lf 16174948529) (lf 16174948529)) (node (lf 94567060127788) (lf 15570649130) (lf 94567060127788) (lf 94567060127788))) (node (node (lf 55528357437477) (lf 1080958476085461032) (lf 55528357437477) (lf 55528357437477)) (node (lf 1495239061920104516) (lf 954865382429720634) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3359011) (lf 1044916486537379848) (lf 3359011) (lf 3359011)) (lf 981894678989979720)))) (node (node (node (node (lf 1335431) (lf 123154362794070) (lf 1335431) (lf 1335431)) (node (lf 11678310534) (lf 1053944574500093992) (lf 11678310534) (lf 11678310534)) (node (lf 7449731143) (lf 1008908579166224442) (lf 7449731143) (lf 7449731143)) (node (lf 3211569) (lf 93467615510536) (lf 3211569) (lf 3211569))) (node (node (lf 7526974222789667537028) (lf 8412490000317058220056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452267) (lf 1008900880973873196) (lf 16040452267) (lf 16040452267)) (node (lf 12765696388194831515674) (lf 8043699260418551283784) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3359079) (lf 114359142055956) (lf 3359079) (lf 3359079))) (node (node (lf 30238247673875) (lf 131951865233448) (lf 30238247673875) (lf 30238247673875)) (node (lf 11732417495893667069982) (lf 8412724198492798189612) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 13355992209000575352874) (lf 1080976068808933452) (lf 13355992209000575352874) (lf 13355992209000575352874)) (node (lf 83571944390680) (lf 91270471270436) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 10805829783) (lf 112160655999052) (lf 10805829783) (lf 10805829783)) (node (lf 98531217785703672605851654) (lf 123153356161078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1007677) (lf 125352379465828) (lf 1007677) (lf 1007677)) (node (lf 94567329103916) (lf 909834889216999492) (lf 94567329103916) (lf 94567329103916)))) (node (node (node (lf 4630683653) (lf 123154631426144) (lf 4630683653) (lf 4630683653)) (node (lf 102815948431523) (lf 981894675969933352) (lf 102815948431523) (lf 102815948431523)) (node (lf 62128917192781) (lf 900825485436059712) (lf 62128917192781) (lf 62128917192781)) (node (lf 3440961) (lf 130851011411976) (lf 3440961) (lf 3440961))) (node (node (lf 1695903) (lf 8412580072309605793816) (lf 1695903) (lf 1695903)) (node (lf 132504104607919) (lf 837764096744439852) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101321375) (lf 1053952271081717832) (lf 15101321375) (lf 15101321375)) (node (lf 3359091) (lf 93468555034646) (lf 3359091) (lf 3359091))) (node (node (lf 18143619751945) (lf 105563585773622) (lf 18143619751945) (lf 18143619751945)) (node (lf 106115691389105) (lf 900822184887795766) (lf 106115691389105) (lf 106115691389105)) (node (lf 1080992568731861164) (lf 1026937270118940756) (lf 1080992568731861164) (lf 1080992568731861164)) (node (lf 125354795688036) (lf 1044957170347261988) (lf 125354795688036) (lf 125354795688036))) (node (node (lf 123705863954589) (lf 1080983767806247002) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035269) (lf 8412580091001303466042) (lf 128107132035269) (lf 128107132035269)) (node (lf 3211529) (lf 127554087247904) (lf 3211529) (lf 3211529)) (node (lf 954865384912748602) (lf 114361960628286) (lf 954865384912748602) (lf 954865384912748602)))) (node (node (node (lf 581639) (lf 9329115238) (lf 581639) (lf 581639)) (node (lf 33538393350181) (lf 1008922871206674472) (lf 33538393350181) (lf 33538393350181)) (node (lf 8855446076609906966728) (lf 954868680964603968) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 3178833) (lf 1044926382410612748) (lf 3178833) (lf 3178833))) (node (node (lf 14026940557) (lf 8634031073187070640152) (lf 14026940557) (lf 14026940557)) (node (lf 12349374612) (lf 8633977040986658373676) (lf 12349374612) (lf 12349374612)) (node (lf 7181475939) (lf 109959216676936) (lf 7181475939) (lf 7181475939)) (node (lf 3375485) (lf 114359276273686) (lf 3375485) (lf 3375485))) (node (node (lf 10404224882845061103626) (lf 1026922980091658298) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 111063963566275) (lf 105561169854518) (lf 111063963566275) (lf 111063963566275)) (node (lf 62129856716849) (lf 1053965465221333078) (lf 62129856716849) (lf 62129856716849)) (node (lf 116557292929064) (lf 122056931524646) (lf 116557292929064) (lf 116557292929064))) (node (node (lf 8265006124671624741008) (lf 94561624227880) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129207314800843) (lf 918836584336949306) (lf 129207314800843) (lf 129207314800843)) (node (lf 3227927) (lf 1507451) (lf 3227927) (lf 3227927)) (node (lf 1026926277485690944) (lf 15570911306) (lf 1026926277485690944) (lf 1026926277485690944)))) (node (node (node (lf 106507) (lf 85772108496920) (lf 106507) (lf 106507)) (node (lf 3288719403) (lf 125351171489832) (lf 3288719403) (lf 3288719403)) (node (lf 1531287650685190164) (lf 8412724209487914467392) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 3490139) (lf 111060070252556) (lf 3490139) (lf 3490139))) (node (node (lf 1243006692703223812) (lf 1080947480969658392) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 94905178124558541550665754) (lf 8634031084182186917932) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 61029808136231) (lf 981896875798642764) (lf 61029808136231) (lf 61029808136231)) (node (lf 83571943735320) (lf 91270202834976) (lf 83571943735320) (lf 83571943735320))) (node (node (lf 88521223397517) (lf 954873082634993736) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342661) (lf 116554004594742) (lf 112713432342661) (lf 112713432342661)) (node (lf 958547) (lf 8634103167064992415834) (lf 958547) (lf 958547)) (node (lf 954857688062918700) (lf 909828291610361904) (lf 954857688062918700) (lf 954857688062918700))) (node (node (lf 11611185315) (lf 109955995058216) (lf 11611185315) (lf 11611185315)) (node (lf 14027432139) (lf 1008908577555529786) (lf 14027432139) (lf 14027432139)) (node (lf 3211559) (lf 84671522357256) (lf 3211559) (lf 3211559)) (lf 1053952273028038728))))) (node (node (node (node (node (lf 286725) (lf 1026932874287022156) (lf 286725) (lf 286725)) (node (lf 1026915284114751620) (lf 128649974431784) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 114912724033677) (lf 102262635151418) (lf 114912724033677) (lf 114912724033677)) (node (lf 3457321) (lf 1044923083607244808) (lf 3457321) (lf 3457321))) (node (node (lf 1269899) (lf 918817891967893528) (lf 1269899) (lf 1269899)) (node (lf 4228243499) (lf 131948912361512) (lf 4228243499) (lf 4228243499)) (node (lf 14295793812) (lf 1026926275002662976) (lf 14295793812) (lf 14295793812)) (node (lf 3408225) (lf 1044917586854330388) (lf 3408225) (lf 3408225))) (node (node (lf 10537312403) (lf 102265050841128) (lf 10537312403) (lf 10537312403)) (node (lf 104466155389082) (lf 1026915279752052780) (lf 104466155389082) (lf 104466155389082)) (node (lf 132506789388489) (lf 1008918473562914892) (lf 132506789388489) (lf 132506789388489)) (node (lf 864774700399067160) (lf 12349341728) (lf 864774700399067160) (lf 864774700399067160))) (node (node (lf 86321998758028) (lf 109961632596040) (lf 86321998758028) (lf 86321998758028)) (node (lf 8412670172896167502018) (lf 1080980466318344246) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 811059) (lf 8855491117547673960538) (lf 811059) (lf 811059)) (node (lf 1008900883859898412) (lf 107763951239216) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 1335443) (lf 131950455947350) (lf 1335443) (lf 1335443)) (node (lf 26940786647049) (lf 105558888153128) (lf 26940786647049) (lf 26940786647049)) (node (lf 16040730831) (lf 1053944574500454458) (lf 16040730831) (lf 16040730831)) (node (lf 3522871) (lf 12349145096) (lf 3522871) (lf 3522871))) (node (node (lf 1187975) (lf 1053925882802389016) (lf 1187975) (lf 1187975)) (node (lf 62125695688745) (lf 94566053494828) (lf 62125695688745) (lf 62125695688745)) (node (lf 14698496154) (lf 918844283200045128) (lf 14698496154) (lf 14698496154)) (node (lf 3359083) (lf 7305631311597431685142) (lf 3359083) (lf 3359083))) (node (node (lf 84023517438318590189256710) (lf 900814493943660588) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953575583) (lf 1026915279886385196) (lf 12953575583) (lf 12953575583)) (node (lf 130857655943338) (lf 1080980466318360660) (lf 130857655943338) (lf 130857655943338)) (node (lf 10470088758) (lf 96768029491236) (lf 10470088758) (lf 10470088758))) (node (node (lf 14966579355) (lf 1053958871507091540) (lf 14966579355) (lf 14966579355)) (node (lf 113263121064070) (lf 128649974825014) (lf 113263121064070) (lf 113263121064070)) (node (lf 16040845503) (lf 131949449314406) (lf 16040845503) (lf 16040845503)) (node (lf 9060401206) (lf 127556637884486) (lf 9060401206) (lf 9060401206)))) (node (node (node (lf 13221568645) (lf 1053967666459263076) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 954875276826345512) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123709085573325) (lf 8043699256020504772672) (lf 123709085573325) (lf 123709085573325)) (node (lf 3195205) (lf 7453160222693544607756) (lf 3195205) (lf 3195205))) (node (node (lf 3288473613) (lf 7822320290746845429784) (lf 3288473613) (lf 3288473613)) (node (lf 1080969475564880044) (lf 8265006130714777223212) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 53332689952801) (lf 8634058121173113978952) (lf 53332689952801) (lf 53332689952801)) (node (lf 3539315) (lf 936849887629803542) (lf 3539315) (lf 3539315))) (node (node (lf 88520954912905) (lf 123155772080182) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115624272048) (lf 1008908577555300406) (lf 106115624272048) (lf 106115624272048)) (node (lf 62129856897071) (lf 1080980466318491732) (lf 62129856897071) (lf 62129856897071)) (node (lf 131951865421936) (lf 96768163708966) (lf 131951865421936) (lf 131951865421936))) (node (node (lf 123705863938201) (lf 123155772276832) (lf 123705863938201) (lf 123705863938201)) (node (lf 8560226109437932765320) (lf 7527172404258653405242) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 3195149) (lf 127554489851942) (lf 3195149) (lf 3195149)) (node (lf 102263910350906) (lf 111063828348996) (lf 102263910350906) (lf 102263910350906)))) (node (node (node (lf 22541666164741) (lf 131950724448368) (lf 22541666164741) (lf 22541666164741)) (node (lf 11068316686594672459788) (lf 119852807929896) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 8855446076609772716176) (lf 1008911876090413120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 3490133) (lf 7674638245168773726220) (lf 3490133) (lf 3490133))) (node (node (lf 14027071633) (lf 83570937479192) (lf 14027071633) (lf 14027071633)) (node (lf 1396149973036711958) (lf 8265060173910305767468) (lf 1396149973036711958) (lf 1396149973036711958)) (node (lf 1603345245797105732) (lf 8634031101774372962380) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3506557) (lf 91269800181786) (lf 3506557) (lf 3506557))) (node (node (lf 120407060603027) (lf 900825489059938368) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042054213) (lf 1026930672914726966) (lf 55531042054213) (lf 55531042054213)) (node (lf 16175194345) (lf 1080989262411497558) (lf 16175194345) (lf 16175194345)) (node (lf 9328967720) (lf 7231916403891613597738) (lf 9328967720) (lf 9328967720))) (node (node (lf 2886000675) (lf 954857684640038952) (lf 2886000675) (lf 2886000675)) (node (lf 8634058123378647646346) (lf 8633995063081749282874) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 3522841) (lf 13959651408) (lf 3522841) (lf 3522841)) (lf 1053947873035026443)))) (node (node (node (node (lf 77978150488493595035746308) (lf 112159515148364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540137507) (lf 918836583665713192) (lf 56628540137507) (lf 56628540137507)) (node (lf 5436465227) (lf 8634058113476532584506) (lf 5436465227) (lf 5436465227)) (node (lf 3260715) (lf 90169080578056) (lf 3260715) (lf 3260715))) (node (node (lf 42334217707533) (lf 1053925882802274328) (lf 42334217707533) (lf 42334217707533)) (node (lf 7449600047) (lf 131949449314344) (lf 7449600047) (lf 7449600047)) (node (lf 1540282755446358038) (lf 1053947873035337792) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 3514795) (lf 1044926382947483668) (lf 3514795) (lf 3514795))) (node (node (lf 117108525703317) (lf 116558702215208) (lf 117108525703317) (lf 117108525703317)) (node (lf 4362575917) (lf 94566053756972) (lf 4362575917) (lf 4362575917)) (node (lf 16108036296) (lf 8634103159368411021388) (lf 16108036296) (lf 16108036296)) (node (lf 954846689523597323) (lf 107762877497376) (lf 954846689523597323) (lf 954846689523597323))) (node (node (lf 6375612447) (lf 954875281658249292) (lf 6375612447) (lf 6375612447)) (node (lf 8412670172895966150788) (lf 8053768246) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 958549) (lf 8634103170363527299168) (lf 958549) (lf 958549)) (node (lf 1053936877918584839) (lf 111062486171696) (lf 1053936877918584839) (lf 1053936877918584839)))) (node (node (node (lf 872488965) (lf 119856096542810) (lf 872488965) (lf 872488965)) (node (lf 1400875) (lf 105559961894952) (lf 1400875) (lf 1400875)) (node (lf 14966972615) (lf 1053944575440011322) (lf 14966972615) (lf 14966972615)) (node (lf 3473723) (lf 107761266884616) (lf 3473723) (lf 3473723))) (node (node (lf 1302667) (lf 7822257240352062128152) (lf 1302667) (lf 1302667)) (node (lf 62126769446957) (lf 837764094462738476) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332690001999) (lf 954873079011115080) (lf 53332690001999) (lf 53332690001999)) (node (lf 3506539) (lf 6493992586751244533782) (lf 3506539) (lf 3506539))) (node (node (lf 83573018345606) (lf 1008900885000749100) (lf 83573018345606) (lf 83573018345606)) (node (lf 1581121) (lf 1053936877919060012) (lf 1581121) (lf 1581121)) (node (lf 1925293) (lf 8634058127770183745620) (lf 1925293) (lf 1925293)) (node (lf 109961632899144) (lf 7674737337554715590692) (lf 109961632899144) (lf 109961632899144))) (node (node (lf 1318945) (lf 123155772080214) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 131949449314358) (lf 40136939708425) (lf 40136939708425)) (node (lf 3227907) (lf 101165137092630) (lf 3227907) (lf 3227907)) (node (lf 128651921014838) (lf 127557308973136) (lf 128651921014838) (lf 128651921014838)))) (node (node (node (lf 11074183301) (lf 128651921014886) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 1026932871938015272) (lf 1417261) (lf 1417261)) (node (lf 132505178579145) (lf 8633995066380284166208) (lf 132505178579145) (lf 132505178579145)) (node (lf 3293511) (lf 7010456379322219577356) (lf 3293511) (lf 3293511))) (node (node (lf 5435957257) (lf 7822338305145354944536) (lf 5435957257) (lf 5435957257)) (node (lf 1080969475564863632) (lf 8855301941074556616748) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 123710025113761) (lf 8634085142770878251080) (lf 123710025113761) (lf 123710025113761)) (node (lf 3424633) (lf 7453367393773962166294) (lf 3424633) (lf 3424633))) (node (node (lf 720660063086346376) (lf 131951865233462) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1597507) (lf 1080966172666970166) (lf 1597507) (lf 1597507)) (node (lf 16175194347) (lf 1080980466855444564) (lf 16175194347) (lf 16175194347)) (node (lf 94567060045864) (lf 104464745218086) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 106113677861009) (lf 125354795532388) (lf 106113677861009) (lf 106113677861009)) (node (lf 1663051) (lf 8265042167208377647162) (lf 1663051) (lf 1663051)) (node (lf 3211535) (lf 101166881923120) (lf 3211535) (lf 3211535)) (node (lf 900825487650652224) (lf 15570862148) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 79791760533807327459983364) (lf 918820096091717656) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 95119232770189) (lf 8053768232) (lf 95119232770189) (lf 95119232770189)) (node (lf 6107619411) (lf 1080969471202082880) (lf 6107619411) (lf 6107619411)) (node (lf 3424599) (lf 909828289194442764) (lf 3424599) (lf 3424599))) (node (node (lf 1812111379) (lf 8412724187497681911832) (lf 1812111379) (lf 1812111379)) (node (lf 12886417560) (lf 8855355984270085161004) (lf 12886417560) (lf 12886417560)) (node (lf 15638241477) (lf 1026932871938097228) (lf 15638241477) (lf 15638241477)) (node (lf 105562176487435) (lf 6493992592248802672672) (lf 105562176487435) (lf 105562176487435))) (node (node (lf 120409073868947) (lf 1008911880117026880) (lf 120409073868947) (lf 120409073868947)) (node (lf 97926681079912863791333380) (lf 112155958018102) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132507191877809) (lf 8053899350) (lf 132507191877809) (lf 132507191877809)) (node (lf 9060679720) (lf 127555698245674) (lf 9060679720) (lf 9060679720))) (node (node (lf 11476983971) (lf 1026915279751708712) (lf 11476983971) (lf 11476983971)) (node (lf 44535388921869) (lf 8043735281518988918842) (lf 44535388921869) (lf 44535388921869)) (node (lf 3211553) (lf 76974940848136) (lf 3211553) (lf 3211553)) (lf 918844284206678088)))) (node (node (node (node (lf 1335429) (lf 1080980467862077524) (lf 1335429) (lf 1335429)) (node (lf 88859811120685952352403462) (lf 1008908577555300392) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5302214727) (lf 1008908577958264890) (lf 5302214727) (lf 5302214727)) (node (lf 3440941) (lf 828753600028393480) (lf 3440941) (lf 3440941))) (node (node (lf 112710479126669) (lf 7822194189957278826520) (lf 112710479126669) (lf 112710479126669)) (node (lf 16040468655) (lf 918828887084285996) (lf 16040468655) (lf 16040468655)) (node (lf 12765696389844703002698) (lf 1080969471739166784) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3457381) (lf 107762072190996) (lf 3457381) (lf 3457381))) (node (node (lf 14295474325) (lf 125354795368488) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 8634058105779951190060) (lf 34638576148527) (lf 34638576148527)) (node (lf 61030076604459) (lf 1080976068271980620) (lf 61030076604459) (lf 61030076604459)) (node (lf 83571944243224) (lf 114359947362336) (lf 83571944243224) (lf 83571944243224))) (node (node (lf 4228112407) (lf 112160655851596) (lf 4228112407) (lf 4228112407)) (node (lf 56630687899719) (lf 119854821228598) (lf 56630687899719) (lf 56630687899719)) (node (lf 1007723) (lf 1053965466160939104) (lf 1007723) (lf 1007723)) (node (lf 1080958477897957420) (lf 130853695766576) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1409392645) (lf 1053965467167572064) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 918844280247222312) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 62127843434569) (lf 900825484362317888) (lf 62127843434569) (lf 62127843434569)) (node (lf 3350935) (lf 1044949471886704648) (lf 3350935) (lf 3350935))) (node (node (lf 1433735) (lf 8855274908481676066840) (lf 1433735) (lf 1433735)) (node (lf 91880723694654925561987088) (lf 837764095536480300) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101321435) (lf 981894675970048072) (lf 15101321435) (lf 15101321435)) (node (lf 3441009) (lf 828753600967917590) (lf 3441009) (lf 3441009))) (node (node (lf 18143619768341) (lf 1080958479038808108) (lf 18143619768341) (lf 18143619768341)) (node (lf 11806208975238779502624) (lf 1053936878858616876) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 1876173) (lf 1008922871609426004) (lf 1876173) (lf 1876173)) (node (lf 10470088790) (lf 1044949473765752868) (lf 10470088790) (lf 10470088790))) (node (node (lf 10625612834976808763408) (lf 10469965910) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 1477224663142154248) (lf 864793388808405050) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 3547567) (lf 127553416159254) (lf 3547567) (lf 3547567)) (node (lf 9060679734) (lf 127558248497246) (lf 9060679734) (lf 9060679734)))) (node (node (node (lf 73735) (lf 131950724382822) (lf 73735) (lf 73735)) (node (lf 33538124898341) (lf 112158239719464) (lf 33538124898341) (lf 33538124898341)) (node (lf 132506252353737) (lf 8043735284817523802176) (lf 132506252353737) (lf 132506252353737)) (node (lf 3391821) (lf 1044925282898968588) (lf 3391821) (lf 3391821))) (node (node (lf 9731940489) (lf 8043735262827291246616) (lf 9731940489) (lf 9731940489)) (node (lf 1507492) (lf 900814489246040108) (lf 1507492) (lf 1507492)) (node (lf 123709957996704) (lf 8855464086054305038408) (lf 123709957996704) (lf 123709957996704)) (node (lf 3539321) (lf 108861718052886) (lf 3539321) (lf 3539321))) (node (node (lf 1269787) (lf 954865386053599290) (lf 1269787) (lf 1269787)) (node (lf 13356277955) (lf 1026926274868150326) (lf 13356277955) (lf 13356277955)) (node (lf 16040943791) (lf 1080983764853276758) (lf 16040943791) (lf 16040943791)) (node (lf 105562444922920) (lf 111061815083046) (lf 105562444922920) (lf 105562444922920))) (node (node (lf 8264866511433774596240) (lf 1080992563899269226) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 120410416455883) (lf 8855337977568157040698) (lf 120410416455883) (lf 120410416455883)) (node (lf 3227925) (lf 127555160940592) (lf 3227925) (lf 3227925)) (node (lf 981890280943468608) (lf 122059079008326) (lf 981890280943468608) (lf 981890280943468608)))) (node (node (node (lf 7379382255801213173892) (lf 1026906487148806168) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686285) (lf 1026943867054456872) (lf 11879686285) (lf 11879686285)) (node (lf 1531287650685304900) (lf 8634058116775067467840) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 3391835) (lf 7453340366678639755276) (lf 3391835) (lf 3391835))) (node (node (lf 10403094675) (lf 8855464059666025971736) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 8265096202707324796972) (lf 34638576050203) (lf 34638576050203)) (node (lf 127558718357668) (lf 112158239801420) (lf 127558718357668) (lf 127558718357668)) (node (lf 85772108619800) (lf 6494001599448057430048) (lf 85772108619800) (lf 85772108619800))) (node (node (lf 8043618171440365453450) (lf 1080969474155085888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125908377182403) (lf 1053954470104891446) (lf 125908377182403) (lf 125908377182403)) (node (lf 132506789224625) (lf 8634085152666482901082) (lf 132506789224625) (lf 132506789224625)) (node (lf 837764098019508268) (lf 855785096081817648) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 55528088969221) (lf 94566053412904) (lf 55528088969221) (lf 55528088969221)) (node (lf 1495239061920104460) (lf 8634031091878768312378) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3178789) (lf 6493929528659879837704) (lf 3178789) (lf 3178789)) (lf 1008916276754251848)))) (node (node (node (node (lf 1597575) (lf 125353386082390) (lf 1597575) (lf 1597575)) (node (lf 95668720124038) (lf 1080966172666970152) (lf 95668720124038) (lf 95668720124038)) (node (lf 7449862223) (lf 1026922976467779642) (lf 7449862223) (lf 7449862223)) (node (lf 3244337) (lf 1044928581165465608) (lf 3244337) (lf 3244337))) (node (node (lf 7527046280383705464964) (lf 774702705636900888) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819226791) (lf 1026915279751790636) (lf 12819226791) (lf 12819226791)) (node (lf 122610245001371) (lf 8265060189303468556360) (lf 122610245001371) (lf 122610245001371)) (node (lf 3408231) (lf 1044949472692011028) (lf 3408231) (lf 3408231))) (node (node (lf 30238650343447) (lf 10469965864) (lf 30238650343447) (lf 30238650343447)) (node (lf 106115691405487) (lf 1008900881376870444) (lf 106115691405487) (lf 106115691405487)) (node (lf 13355992207350703931434) (lf 1008922871206690900) (lf 13355992207350703931434) (lf 13355992207350703931434)) (node (lf 83572212826136) (lf 1044926384021225508) (lf 83572212826136) (lf 83572212826136))) (node (node (lf 12819112095) (lf 116558702231636) (lf 12819112095) (lf 12819112095)) (node (lf 113812943986883) (lf 125351171489846) (lf 113812943986883) (lf 113812943986883)) (node (lf 208915397509180) (lf 8855491123045232099428) (lf 208915397509180) (lf 208915397509180)) (node (lf 102263909990454) (lf 936856486981271620) (lf 102263909990454) (lf 102263909990454)))) (node (node (node (lf 4630814725) (lf 125353386098788) (lf 4630814725) (lf 4630814725)) (node (lf 129205167038635) (lf 1008916274136809512) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418129) (lf 8633977051981774651456) (lf 62127843418129) (lf 62127843418129)) (node (lf 3473729) (lf 1044957168468213768) (lf 3473729) (lf 3473729))) (node (node (lf 1695919) (lf 8633941001194523066392) (lf 1695919) (lf 1695919)) (node (lf 106114751766673) (lf 7527136367765052981292) (lf 106114751766673) (lf 106114751766673)) (node (lf 14967070927) (lf 109959216545864) (lf 14967070927) (lf 14967070927)) (node (lf 3391859) (lf 1044928582104989718) (lf 3391859) (lf 3391859))) (node (node (lf 1261025489527685140) (lf 109961632350262) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 106115691389089) (lf 918836583665713206) (lf 106115691389089) (lf 106115691389089)) (node (lf 1957999) (lf 8634103163766457532500) (lf 1957999) (lf 1957999)) (node (lf 10470088806) (lf 828755801064947750) (lf 10470088806) (lf 10470088806))) (node (node (lf 106113677910169) (lf 119857237393498) (lf 106113677910169) (lf 106113677910169)) (node (lf 128106595131529) (lf 864793389882146874) (lf 128106595131529) (lf 128106595131529)) (node (lf 3227913) (lf 792724801734443046) (lf 3227913) (lf 3227913)) (node (lf 102263641784378) (lf 15570812990) (lf 102263641784378) (lf 102263641784378)))) (node (node (node (lf 1122439) (lf 1080992562489983082) (lf 1122439) (lf 1122439)) (node (lf 26941055082509) (lf 1026937269984591912) (lf 26941055082509) (lf 26941055082509)) (node (lf 8265082710607389065360) (lf 8634031095177303195712) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 3375445) (lf 7231889365801174908940) (lf 3375445) (lf 3375445))) (node (node (lf 10805715081) (lf 8855392002071987912728) (lf 10805715081) (lf 10805715081)) (node (lf 34638307680279) (lf 900814491527741484) (lf 34638307680279) (lf 34638307680279)) (node (lf 7181492323) (lf 1053952272021405768) (lf 7181492323) (lf 7181492323)) (node (lf 3391869) (lf 122055857782806) (lf 3391869) (lf 3391869))) (node (node (lf 85232590957989897410068490) (lf 102265051201594) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1613893) (lf 918844280247222326) (lf 1613893) (lf 1613893)) (node (lf 202317723713616) (lf 1080987063388209238) (lf 202317723713616) (lf 202317723713616)) (node (lf 9060401192) (lf 15570616358) (lf 9060401192) (lf 9060401192))) (node (node (lf 8265006124671490523280) (lf 837764092583575592) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 129207314768067) (lf 8043699252721969889338) (lf 129207314768067) (lf 129207314768067)) (node (lf 3293463) (lf 15570763899) (lf 3293463) (lf 3293463)) (node (lf 105562176798784) (lf 122059750096976) (lf 105562176798784) (lf 105562176798784)))) (node (node (node (lf 221195) (lf 774702701744554008) (lf 221195) (lf 221195)) (node (lf 3288719399) (lf 1053967664244621352) (lf 3288719399) (lf 3288719399)) (node (lf 1745092) (lf 1008911876493148224) (lf 1745092) (lf 1745092)) (node (lf 3539291) (lf 114358605185036) (lf 3539291) (lf 3539291))) (node (node (lf 10182981044251920580612) (lf 83570937610264) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178115550791936065562) (lf 8855392013067104190508) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1612349146651181126) (lf 8634058123372137234508) (lf 1612349146651181126) (lf 1612349146651181126)) (node (lf 83565568262155) (lf 1044926383752790048) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 86322065875085) (lf 109961632464968) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 981901273039798326) (lf 125908377215173) (lf 125908377215173)) (node (lf 1007715) (lf 8855464095949909688410) (lf 1007715) (lf 1007715)) (node (lf 954857688331354156) (lf 936849889374634032) (lf 954857688331354156) (lf 954857688331354156))) (node (node (lf 15369281699) (lf 112155286749224) (lf 15369281699) (lf 15369281699)) (node (lf 13758980293) (lf 1026922976333447226) (lf 13758980293) (lf 13758980293)) (node (lf 3227943) (lf 6051252706886319079432) (lf 3227943) (lf 3227943)) (lf 1080973870792310856))))) (node (node (node (node (node (lf 548869) (lf 112159246565452) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 8053506088) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027432077) (lf 8265123232001670463546) (lf 14027432077) (lf 14027432077)) (node (lf 3522857) (lf 6272631650169745866760) (lf 3522857) (lf 3522857))) (node (node (lf 1400971) (lf 954846689523728408) (lf 1400971) (lf 1400971)) (node (lf 7449468971) (lf 8053899304) (lf 7449468971) (lf 7449468971)) (node (lf 47834326425623) (lf 8634103152771341254720) (lf 47834326425623) (lf 47834326425623)) (node (lf 3440993) (lf 7305631310497920057364) (lf 3440993) (lf 3440993))) (node (node (lf 117108525670547) (lf 105563585773608) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550750362) (lf 94564845797420) (lf 12550750362) (lf 12550750362)) (node (lf 131957033566408) (lf 8855446073854818779212) (lf 131957033566408) (lf 131957033566408)) (node (lf 900803497418096664) (lf 127555698163744) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 87971467526284) (lf 1053952274437324872) (lf 87971467526284) (lf 87971467526284)) (node (lf 7822338331541218279556) (lf 116556286296118) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 13651140117477859147826) (lf 1053962167626055770) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 1026915282100977708) (lf 1044942877501194288) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 1597587) (lf 9060679766) (lf 1597587) (lf 1597587)) (node (lf 1333091880732508196) (lf 981890277923356712) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 13893198023) (lf 1080966172667330618) (lf 13893198023) (lf 13893198023)) (node (lf 3359035) (lf 127555697967112) (lf 3359035) (lf 3359035))) (node (node (lf 1302673) (lf 83570937217048) (lf 1302673) (lf 1302673)) (node (lf 62126769446959) (lf 7379535393577343860780) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826911) (lf 954873077937373256) (lf 1826911) (lf 1826911)) (node (lf 3391851) (lf 87970996813846) (lf 3391851) (lf 3391851))) (node (node (lf 84023517546408279848181766) (lf 918828892453175340) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12819325103) (lf 8634103141776224976940) (lf 12819325103) (lf 12819325103)) (node (lf 1974507) (lf 116556286312532) (lf 1974507) (lf 1974507)) (node (lf 10470121526) (lf 1044931881579446308) (lf 10470121526) (lf 10470121526))) (node (node (lf 12819095703) (lf 1080980469271363668) (lf 12819095703) (lf 12819095703)) (node (lf 113263053914246) (lf 8053899318) (lf 113263053914246) (lf 113263053914246)) (node (lf 15973728446) (lf 1080992561483350122) (lf 15973728446) (lf 15973728446)) (node (lf 123154362794038) (lf 936859785516154954) (lf 123154362794038) (lf 123154362794038)))) (node (node (node (lf 10000375941) (lf 1080989263955099748) (lf 10000375941) (lf 10000375941)) (node (lf 8633859947400709554314) (lf 112155958018088) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 123709085573321) (lf 8265060184905422045248) (lf 123709085573321) (lf 123709085573321)) (node (lf 3162439) (lf 7674521151578461880332) (lf 3162439) (lf 3162439))) (node (node (lf 5435957261) (lf 8265042148516679974936) (lf 5435957261) (lf 5435957261)) (node (lf 1080961229026328720) (lf 8412580083304722071596) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 193520556818512) (lf 8855419050058031251528) (lf 193520556818512) (lf 193520556818512)) (node (lf 3252619) (lf 12349259798) (lf 3252619) (lf 3252619))) (node (node (lf 101715631349909) (lf 125354795368502) (lf 101715631349909) (lf 101715631349909)) (node (lf 106115624272032) (lf 1026922976333217846) (lf 106115624272032) (lf 106115624272032)) (node (lf 61030076833871) (lf 116556286443604) (lf 61030076833871) (lf 61030076833871)) (node (lf 131951865454704) (lf 1044931881713664038) (lf 131951865454704) (lf 131951865454704))) (node (node (lf 106113677893777) (lf 125354795384932) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044945627757707400) (lf 7822320309438543102010) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 3244301) (lf 127554489901094) (lf 3244301) (lf 3244301)) (node (lf 1053944576715079738) (lf 114362363281476) (lf 1053944576715079738) (lf 1053944576715079738)))) (node (node (node (lf 22541666230281) (lf 85772107841560) (lf 22541666230281) (lf 22541666230281)) (node (lf 97318390292645) (lf 125351037157416) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 1026926274868330560) (lf 5839167571) (lf 5839167571)) (node (lf 3539285) (lf 96766418878476) (lf 3539285) (lf 3539285))) (node (node (lf 14027202705) (lf 8412697165899917639704) (lf 14027202705) (lf 14027202705)) (node (lf 1396146124410372118) (lf 8412634126500250615852) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1603345245797105700) (lf 8855392030659290234956) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3539325) (lf 96767358402586) (lf 3539325) (lf 3539325))) (node (node (lf 120409073885339) (lf 918839887569453120) (lf 120409073885339) (lf 120409073885339)) (node (lf 55531042086981) (lf 1053952271081603126) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175194289) (lf 125352379449430) (lf 16175194289) (lf 16175194289)) (node (lf 128652189450280) (lf 96768432144426) (lf 128652189450280) (lf 128652189450280))) (node (node (lf 87650737709102135901454371) (lf 94563771711528) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 8634058124478159274122) (lf 8855355991966666555450) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 3244315) (lf 14899175518) (lf 3244315) (lf 3244315)) (lf 1080969472745799744)))) (node (node (node (node (lf 1106053) (lf 116554004594699) (lf 1106053) (lf 1106053)) (node (lf 56628540203047) (lf 954865381221548072) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436465223) (lf 8855419042361449857082) (lf 5436465223) (lf 5436465223)) (node (lf 3309867) (lf 1044925282630533128) (lf 3309867) (lf 3309867))) (node (node (lf 9887652990688889487364) (lf 83570937102360) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702699) (lf 837764092583657516) (lf 11879702699) (lf 11879702699)) (node (lf 1540278906820018198) (lf 105561170165824) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 3375461) (lf 96766955749396) (lf 3375461) (lf 3375461))) (node (node (lf 10268876933) (lf 10469687336) (lf 10268876933) (lf 10268876933)) (node (lf 1564735) (lf 8265123224305089069100) (lf 1564735) (lf 1564735)) (node (lf 131957033566408) (lf 8855464088253328293964) (lf 131957033566408) (lf 131957033566408)) (node (lf 83571944112152) (lf 7674737335355692335136) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 2080595991) (lf 112160655720524) (lf 2080595991) (lf 2080595991)) (node (lf 8412670172896167501956) (lf 1026940568519524406) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 25233924212) (lf 8855464099248444571744) (lf 25233924212) (lf 25233924212)) (node (lf 1053936879865249836) (lf 114361021104176) (lf 1053936879865249836) (lf 1053936879865249836)))) (node (node (node (lf 1409359877) (lf 1026943869403299936) (lf 1409359877) (lf 1409359877)) (node (lf 58827831877675) (lf 1053947873035026472) (lf 58827831877675) (lf 58827831877675)) (node (lf 16040714439) (lf 1080966173204283450) (lf 16040714439) (lf 16040714439)) (node (lf 3522875) (lf 108860778528776) (lf 3522875) (lf 3522875))) (node (node (lf 1433739) (lf 8264979098121896673304) (lf 1433739) (lf 1433739)) (node (lf 62126769446953) (lf 8043618180232095678508) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332690001951) (lf 8634031099575349706824) (lf 53332690001951) (lf 53332690001951)) (node (lf 3285391) (lf 90170020102166) (lf 3285391) (lf 3285391))) (node (node (lf 86871620378758) (lf 1026915283510263852) (lf 86871620378758) (lf 86871620378758)) (node (lf 35738221944865) (lf 1080958476085936172) (lf 35738221944865) (lf 35738221944865)) (node (lf 1974501) (lf 8855419056655101018196) (lf 1974501) (lf 1974501)) (node (lf 112160656121932) (lf 108862657576996) (lf 112160656121932) (lf 112160656121932))) (node (node (lf 35736342749209) (lf 125354795368534) (lf 35736342749209) (lf 35736342749209)) (node (lf 44535120453641) (lf 7379562422871689527354) (lf 44535120453641) (lf 44535120453641)) (node (lf 3318163) (lf 909809595953266710) (lf 3318163) (lf 3318163)) (node (lf 128652189450294) (lf 14899675230) (lf 128652189450294) (lf 128652189450294)))) (node (node (node (lf 13221666949) (lf 128649974824971) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 112157031759912) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912724066449) (lf 8855355995265201438784) (lf 114912724066449) (lf 114912724066449)) (node (lf 3408201) (lf 7305631306099873546252) (lf 3408201) (lf 3408201))) (node (node (lf 3288604689) (lf 8855355973274968883224) (lf 3288604689) (lf 3288604689)) (node (lf 3959873587) (lf 864785694508711980) (lf 3959873587) (lf 3959873587)) (node (lf 15101313232) (lf 1008916275747618888) (lf 15101313232) (lf 15101313232)) (node (lf 3449251) (lf 7674728322658879438870) (lf 3449251) (lf 3449251))) (node (node (lf 828746454143238280) (lf 10469965878) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4765294659) (lf 102262634922038) (lf 4765294659) (lf 4765294659)) (node (lf 16175194319) (lf 1008926169741606998) (lf 16175194319) (lf 16175194319)) (node (lf 9060139048) (lf 1044939578295173158) (lf 9060139048) (lf 9060139048))) (node (node (lf 123708011454617) (lf 128653330301030) (lf 123708011454617) (lf 123708011454617)) (node (lf 58829979623499) (lf 8412616119798322495546) (lf 58829979623499) (lf 58829979623499)) (node (lf 3244303) (lf 909823889604427824) (lf 3244303) (lf 3244303)) (node (lf 918839886160166976) (lf 1044957172494745668) (lf 918839886160166976) (lf 918839886160166976)))) (node (node (node (lf 79791760605864921497911300) (lf 954848893110747160) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611234469) (lf 1026940568519524392) (lf 11611234469) (lf 11611234469)) (node (lf 5839151123) (lf 105561170034752) (lf 5839151123) (lf 5839151123)) (node (lf 3473751) (lf 936849886958714892) (lf 3473751) (lf 3473751))) (node (node (lf 1812127763) (lf 1008889887468552216) (lf 1812127763) (lf 1812127763)) (node (lf 34638710399019) (lf 918828890037256236) (lf 34638710399019) (lf 34638710399019)) (node (lf 15638241445) (lf 112157031841868) (lf 15638241445) (lf 15638241445)) (node (lf 109960223064075) (lf 7305649331493499338784) (lf 109960223064075) (lf 109960223064075))) (node (node (lf 6862900449933387776138) (lf 1026926278626541632) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 981896874993221686) (lf 117111478853827) (lf 117111478853827)) (node (lf 16175145169) (lf 128650914381910) (lf 16175145169) (lf 16175145169)) (node (lf 9329115176) (lf 107763548586026) (lf 9329115176) (lf 9329115176))) (node (node (lf 1351717) (lf 94564845453352) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 8265096210403906191418) (lf 42336231399437) (lf 42336231399437)) (node (lf 3244321) (lf 1044912088490803208) (lf 3244321) (lf 3244321)) (lf 954873081225707592)))) (node (node (node (node (lf 1597573) (lf 116557293224020) (lf 1597573) (lf 1597573)) (node (lf 95668720124038) (lf 1026922976333217832) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989323) (lf 8634085135074296856634) (lf 6375989323) (lf 6375989323)) (node (lf 3457325) (lf 91268592222216) (lf 3457325) (lf 3457325))) (node (node (lf 112711552966797) (lf 774702704563159064) (lf 112711552966797) (lf 112711552966797)) (node (lf 11745452199) (lf 954857684640120876) (lf 11745452199) (lf 11745452199)) (node (lf 12765696389844703002650) (lf 7822338331533634011208) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3506533) (lf 1044942875622146068) (lf 3506533) (lf 3506533))) (node (node (lf 14295408773) (lf 10469818408) (lf 14295408773) (lf 14295408773)) (node (lf 34638576148511) (lf 8855419034664868462636) (lf 34638576148511) (lf 34638576148511)) (node (lf 13355992209000575549514) (lf 112158239932492) (lf 13355992209000575549514) (lf 13355992209000575549514)) (node (lf 1053925884748972056) (lf 15570567200) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 6375596055) (lf 1053954473460580428) (lf 6375596055) (lf 6375596055)) (node (lf 56630687948871) (lf 1026943867054456886) (lf 56630687948871) (lf 56630687948871)) (node (lf 1007707) (lf 1080987063925211232) (lf 1007707) (lf 1007707)) (node (lf 94566053412871) (lf 12752191550) (lf 94566053412871) (lf 94566053412871)))) (node (node (node (lf 2483134469) (lf 1080987064931844192) (lf 2483134469) (lf 2483134469)) (node (lf 96218878664867) (lf 954873077803057192) (lf 96218878664867) (lf 96218878664867)) (node (lf 53331750395977) (lf 8043681241621995257920) (lf 53331750395977) (lf 53331750395977)) (node (lf 3375425) (lf 122054918258696) (lf 3375425) (lf 3375425))) (node (node (lf 1695879) (lf 837753101628162072) (lf 1695879) (lf 1695879)) (node (lf 91882494649641645491159056) (lf 8633913990591875072044) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 123710025195679) (lf 1026930672914841672) (lf 123710025195679) (lf 123710025195679)) (node (lf 3457393) (lf 91269531746326) (lf 3457393) (lf 3457393))) (node (node (lf 13745439023113) (lf 94568469954604) (lf 13745439023113) (lf 13745439023113)) (node (lf 1441187619047604256) (lf 1080958476622889004) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1876141) (lf 8634085149367948017748) (lf 1876141) (lf 1876141)) (node (lf 125354795655268) (lf 8781587017975575740452) (lf 125354795655268) (lf 125354795655268))) (node (node (lf 10625756950164884619280) (lf 1026940572277702746) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 114912455614601) (lf 8043645209526441345082) (lf 114912455614601) (lf 114912455614601)) (node (lf 3383707) (lf 101165405528090) (lf 3383707) (lf 3383707)) (node (lf 9329115190) (lf 130857454469230) (lf 9329115190) (lf 9329115190)))) (node (node (node (lf 188423) (lf 9060679782) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 116554004594728) (lf 24741897609229) (lf 24741897609229)) (node (lf 123709085524113) (lf 8265096213702441074752) (lf 123709085524113) (lf 123709085524113)) (node (lf 3457357) (lf 828753600296828940) (lf 3457357) (lf 3457357))) (node (node (lf 10805715085) (lf 8265096191712208519192) (lf 10805715085) (lf 10805715085)) (node (lf 1507476) (lf 8043681230626878980140) (lf 1507476) (lf 1507476)) (node (lf 15101198496) (lf 1026930674257133640) (lf 15101198496) (lf 15101198496)) (node (lf 3187075) (lf 1044943975268007958) (lf 3187075) (lf 3187075))) (node (node (lf 50031738740763) (lf 102265051070522) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1053947873035026486) (lf 13624713411) (lf 13624713411)) (node (lf 1080995317913600174) (lf 119854821228630) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 109960223064104) (lf 114360350015526) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 8265006124671624773784) (lf 128653330415722) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 129207314784459) (lf 900822188109135930) (lf 129207314784459) (lf 129207314784459)) (node (lf 3277077) (lf 127555160989744) (lf 3277077) (lf 3277077)) (node (lf 1008911878707740736) (lf 15570878534) (lf 1008911878707740736) (lf 1008911878707740736)))) (node (node (node (lf 900799099506311300) (lf 1053928084913078296) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11611185293) (lf 123152148201512) (lf 11611185293) (lf 11611185293)) (node (lf 1531287650685304852) (lf 8855419045659984740416) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3440987) (lf 107761535320076) (lf 3440987) (lf 3440987))) (node (node (lf 10403111059) (lf 1026904285978066968) (lf 10403111059) (lf 10403111059)) (node (lf 32439015923739) (lf 8412670155297269645356) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808365639) (lf 8265123241897275113548) (lf 61029808365639) (lf 61029808365639)) (node (lf 85772107710475) (lf 828753601639006240) (lf 85772107710475) (lf 85772107710475))) (node (node (lf 8043618172539877081226) (lf 105563586232384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 117111747322053) (lf 1080976068271767606) (lf 117111747322053) (lf 117111747322053)) (node (lf 1085498367650955440) (lf 1008926171352268890) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 864785695515344940) (lf 882806693846089776) (lf 864785695515344940) (lf 864785695515344940))) (node (node (lf 10773096719422698307588) (lf 102258474139688) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1495237412451287052) (lf 8855392020763685584954) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3195173) (lf 82472499068936) (lf 3195173) (lf 3195173)) (lf 1026930675263766600)))) (node (node (node (node (lf 1204363) (lf 9060532310) (lf 1204363) (lf 1204363)) (node (lf 26940786663461) (lf 102262634922024) (lf 26940786663461) (lf 26940786663461)) (node (lf 14027448523) (lf 8634103149472806371386) (lf 14027448523) (lf 14027448523)) (node (lf 3359031) (lf 828759097586614280) (lf 3359031) (lf 3359031))) (node (node (lf 7527046286980775231620) (lf 8633850929201975492632) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040452263) (lf 94564845535276) (lf 16040452263) (lf 16040452263)) (node (lf 14899962058) (lf 8412634141893413404744) (lf 14899962058) (lf 14899962058)) (node (lf 3424615) (lf 122055723565076) (lf 3424615) (lf 3424615))) (node (node (lf 47830836387863) (lf 94568469413932) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691405471) (lf 8634085127377715462188) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040943819) (lf 1026937269984608340) (lf 16040943819) (lf 16040943819)) (node (lf 10470088744) (lf 93469494558756) (lf 10470088744) (lf 10470088744))) (node (node (lf 14966595743) (lf 981901277469032532) (lf 14966595743) (lf 14966595743)) (node (lf 927851487757353094) (lf 1053967664244621366) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958111) (lf 1053967665184194660) (lf 1958111) (lf 1958111)) (node (lf 105562176487478) (lf 13154844740) (lf 105562176487478) (lf 105562176487478)))) (node (node (node (lf 9463472261) (lf 125351171489803) (lf 9463472261) (lf 9463472261)) (node (lf 102816082649251) (lf 1026930672914726952) (lf 102816082649251) (lf 102816082649251)) (node (lf 62128917192777) (lf 900825486644019264) (lf 62128917192777) (lf 62128917192777)) (node (lf 3506497) (lf 5682272791614206427148) (lf 3506497) (lf 3506497))) (node (node (lf 7600842271574581133446) (lf 8855301930079440338968) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 132504104607917) (lf 7822284272944942678060) (lf 132504104607917) (lf 132504104607917)) (node (lf 14967070879) (lf 8265123239698251857992) (lf 14967070879) (lf 14967070879)) (node (lf 3424627) (lf 828759098526138390) (lf 3424627) (lf 3424627))) (node (node (lf 1261025489527685128) (lf 112160655638582) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 106115691323553) (lf 954865381221548086) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856929895) (lf 8855464092651374805076) (lf 62129856929895) (lf 62129856929895)) (node (lf 10469818379) (lf 1044928583178731558) (lf 10469818379) (lf 10469818379))) (node (node (lf 123705863954585) (lf 1026943870812586080) (lf 123705863954585) (lf 123705863954585)) (node (lf 128107132035209) (lf 8633941019886220738618) (lf 128107132035209) (lf 128107132035209)) (node (lf 3260681) (lf 792724802137096230) (lf 3260681) (lf 3260681)) (node (lf 102263910219834) (lf 130854635290686) (lf 102263910219834) (lf 102263910219834)))) (node (node (node (lf 1237127) (lf 128651921129578) (lf 1237127) (lf 1237127)) (node (lf 33538124849165) (lf 1053958868151468072) (lf 33538124849165) (lf 33538124849165)) (node (lf 8855378520966094717072) (lf 8855392024062220468288) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3391829) (lf 93467883945996) (lf 3391829) (lf 3391829))) (node (node (lf 11879456905) (lf 954846691940007960) (lf 11879456905) (lf 11879456905)) (node (lf 30239992635415) (lf 7822338316140471222316) (lf 30239992635415) (lf 30239992635415)) (node (lf 7181459523) (lf 1080973869785677896) (lf 7181459523) (lf 7181459523)) (node (lf 3416479) (lf 15570485270) (lf 3416479) (lf 3416479))) (node (node (lf 102815008792731) (lf 1053944577855930426) (lf 102815008792731) (lf 102815008792731)) (node (lf 55530505150531) (lf 954873077803057206) (lf 55530505150531) (lf 55530505150531)) (node (lf 202317723713584) (lf 123153356161110) (lf 202317723713584) (lf 202317723713584)) (node (lf 123154362794024) (lf 1044957170481479718) (lf 123154362794024) (lf 123154362794024))) (node (node (lf 1335331) (lf 864785690750451752) (lf 1335331) (lf 1335331)) (node (lf 8043708269824413548682) (lf 8265060181606887161914) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 3326231) (lf 12751691838) (lf 3326231) (lf 3326231)) (node (lf 105562445234240) (lf 15570960464) (lf 105562445234240) (lf 105562445234240)))) (node (node (node (lf 352267) (lf 837753097467265048) (lf 352267) (lf 352267)) (node (lf 4228259887) (lf 1080989262411497512) (lf 4228259887) (lf 4228259887)) (node (lf 1745044) (lf 8634085138372831739968) (lf 1745044) (lf 1745044)) (node (lf 3318163) (lf 15570403340) (lf 3318163) (lf 3318163))) (node (node (lf 1243039678052057092) (lf 1053925883742339096) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 105015911211163) (lf 954857687056285740) (lf 105015911211163) (lf 105015911211163)) (node (lf 1612349146651181094) (lf 8855419052257054507084) (lf 1612349146651181094) (lf 1612349146651181094)) (node (lf 774702707851493400) (lf 828759099197227040) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 88521223348365) (lf 981894680399265864) (lf 88521223348365) (lf 88521223348365)) (node (lf 117111478853765) (lf 1008922871206674486) (lf 117111478853765) (lf 117111478853765)) (node (lf 1007699) (lf 1026940569861783642) (lf 1007699) (lf 1007699)) (node (lf 94567060389932) (lf 12349472816) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 11611185285) (lf 116553870131240) (lf 11611185285) (lf 11611185285)) (node (lf 112713566560397) (lf 102261427191866) (lf 112713566560397) (lf 112713566560397)) (node (lf 3260711) (lf 6125039683181291503624) (lf 3260711) (lf 3260711)) (lf 109960223457352))))) (node (node (node (node (node (lf 286739) (lf 112157031759883) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 864793387331960872) (lf 30239724216359) (lf 30239724216359)) (node (lf 13758931085) (lf 8412697184591615311930) (lf 13758931085) (lf 13758931085)) (node (lf 3195179) (lf 6493992579054663139336) (lf 3195179) (lf 3195179))) (node (node (lf 1663115) (lf 83568655400984) (lf 1663115) (lf 1663115)) (node (lf 4228243495) (lf 1080992560946429992) (lf 4228243495) (lf 4228243495)) (node (lf 52232641372183) (lf 8855464081656258527296) (lf 52232641372183) (lf 52232641372183)) (node (lf 3473761) (lf 87970862596116) (lf 3473761) (lf 3473761))) (node (node (lf 14295408787) (lf 109961632350248) (lf 14295408787) (lf 14295408787)) (node (lf 4362575931) (lf 1053936877918928940) (lf 4362575931) (lf 4362575931)) (node (lf 16108036324) (lf 1008918474770874444) (lf 16108036324) (lf 16108036324)) (node (lf 918817895927611416) (lf 7305766425083811184672) (lf 918817895927611416) (lf 918817895927611416))) (node (node (lf 2214846487) (lf 1080973872201597000) (lf 2214846487) (lf 2214846487)) (node (lf 8412634141899923931268) (lf 125351037157430) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 991349) (lf 1080983765390327898) (lf 991349) (lf 991349)) (node (lf 94564845453319) (lf 108863462883376) (lf 94564845453319) (lf 94564845453319)))) (node (node (node (lf 1597603) (lf 9329115222) (lf 1597603) (lf 1597603)) (node (lf 1333088032240467976) (lf 1008911876090232872) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 14966972619) (lf 102262635282490) (lf 14966972619) (lf 14966972619)) (node (lf 3391803) (lf 104462731952136) (lf 3391803) (lf 3391803))) (node (node (lf 1433745) (lf 7379535382582227583000) (lf 1433745) (lf 1433745)) (node (lf 35737416605737) (lf 7527109346167288709164) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332690034775) (lf 8043735289215570313288) (lf 53332690034775) (lf 53332690034775)) (node (lf 3441003) (lf 1044923084546768918) (lf 3441003) (lf 3441003))) (node (node (lf 711652314142883974) (lf 954857689472204844) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12819325087) (lf 8855464070661142249516) (lf 12819325087) (lf 12819325087)) (node (lf 1925349) (lf 8412697198885266473044) (lf 1925349) (lf 1925349)) (node (lf 102265051504698) (lf 882806693040783396) (lf 102265051504698) (lf 102265051504698))) (node (node (lf 14966579351) (lf 116558702510164) (lf 14966579351) (lf 14966579351)) (node (lf 1646665) (lf 1080992560946430006) (lf 1646665) (lf 1646665)) (node (lf 3187075) (lf 792708309462679560) (lf 3187075) (lf 3187075)) (node (lf 125353386082358) (lf 127556906319946) (lf 125353386082358) (lf 125353386082358)))) (node (node (node (lf 11074117765) (lf 125353386246244) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695816810634) (lf 981896874993221672) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 132506252353743) (lf 8412634137495366893632) (lf 132506252353743) (lf 132506252353743)) (node (lf 3211591) (lf 82472767504396) (lf 3211591) (lf 3211591))) (node (node (lf 2214731785) (lf 8412616101106624823320) (lf 2214731785) (lf 2214731785)) (node (lf 8855301943827497320592) (lf 864785693300752428) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 193520556818464) (lf 981894677983346760) (lf 193520556818464) (lf 193520556818464)) (node (lf 3375481) (lf 127555698081814) (lf 3375481) (lf 3375481))) (node (node (lf 101715094446217) (lf 10469818422) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115624206496) (lf 102261426962486) (lf 106115624206496) (lf 106115624206496)) (node (lf 61030076833839) (lf 8855491114249139077204) (lf 61030076833839) (lf 61030076833839)) (node (lf 10470088824) (lf 12349390886) (lf 10470088824) (lf 10470088824))) (node (node (lf 123705863938193) (lf 1053967667600113764) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044949476249747592) (lf 900822185827434554) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 3293453) (lf 101166479269930) (lf 3293453) (lf 3293453)) (node (lf 1080966174479351866) (lf 1044949475913236548) (lf 1080966174479351866) (lf 1080966174479351866)))) (node (node (node (lf 40134926082057) (lf 837755302798901272) (lf 40134926082057) (lf 40134926082057)) (node (lf 97318390292621) (lf 128649974693928) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107603027) (lf 105559962075200) (lf 6107603027) (lf 6107603027)) (node (lf 3359063) (lf 1044931879968833548) (lf 3359063) (lf 3359063))) (node (node (lf 1204243) (lf 981868288496320536) (lf 1204243) (lf 1204243)) (node (lf 1396149973036613654) (lf 918828888829296684) (lf 1396149973036613654) (lf 1396149973036613654)) (node (lf 13134604253569890156580) (lf 954875279242330188) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3383707) (lf 15570518042) (lf 3383707) (lf 3383707))) (node (node (lf 102815008776339) (lf 954868684588482624) (lf 102815008776339) (lf 102815008776339)) (node (lf 46734412128261) (lf 109959216431158) (lf 46734412128261) (lf 46734412128261)) (node (lf 132507192074449) (lf 128649974825046) (lf 132507192074449) (lf 132507192074449)) (node (lf 131950455947304) (lf 1044931881982099498) (lf 131950455947304) (lf 131950455947304))) (node (node (lf 11208532131) (lf 981879282806915112) (lf 11208532131) (lf 11208532131)) (node (lf 1679437) (lf 918836586618650682) (lf 1679437) (lf 1679437)) (node (lf 3277083) (lf 1900667) (lf 3277083) (lf 3277083)) (lf 1080969473014235200)))) (node (node (node (node (lf 1138821) (lf 1026937272333533268) (lf 1138821) (lf 1138821)) (node (lf 88858040197222780681601030) (lf 102260353220648) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 6376005711) (lf 981886981401952314) (lf 6376005711) (lf 6376005711)) (node (lf 3375405) (lf 6272640657369000624136) (lf 3375405) (lf 3375405))) (node (node (lf 81000834017446539126980612) (lf 7084324427007554584600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 864785690750533676) (lf 11879702695) (lf 11879702695)) (node (lf 1794139) (lf 8855491103254022799424) (lf 1794139) (lf 1794139)) (node (lf 3391845) (lf 1044931880505704468) (lf 3391845) (lf 3391845))) (node (node (lf 14295441557) (lf 119857237147688) (lf 14295441557) (lf 14295441557)) (node (lf 35738356244535) (lf 8412697176895033917484) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925227) (lf 1026932873280389196) (lf 1925227) (lf 1925227)) (node (lf 1008889888475185176) (lf 108862389141536) (lf 1008889888475185176) (lf 1008889888475185176))) (node (node (lf 4228112411) (lf 981896879422521420) (lf 4228112411) (lf 4228112411)) (node (lf 47834058006599) (lf 1053962166686400566) (lf 47834058006599) (lf 47834058006599)) (node (lf 25233924212) (lf 1026943868396666976) (lf 25233924212) (lf 25233924212)) (node (lf 1053936877918584843) (lf 122057602613296) (lf 1053936877918584843) (lf 1053936877918584843)))) (node (node (node (lf 2483101701) (lf 123154362843232) (lf 2483101701) (lf 2483101701)) (node (lf 90067113590792198824411146) (lf 1080969471201902632) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1712209) (lf 7527172407557188288576) (lf 1712209) (lf 1712209)) (node (lf 3277119) (lf 111059801817096) (lf 3277119) (lf 3277119))) (node (node (lf 1695883) (lf 8412553050711841521688) (lf 1695883) (lf 1695883)) (node (lf 62125695639569) (lf 8264979109117012951084) (lf 62125695639569) (lf 62125695639569)) (node (lf 105784551419033653416149022) (lf 8855392028460266979400) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3342703) (lf 6272640665065582018582) (lf 3342703) (lf 3342703))) (node (node (lf 86871553228934) (lf 94568469807148) (lf 86871553228934) (lf 86871553228934)) (node (lf 1441187619047702576) (lf 94566053888044) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1974477) (lf 981901275053113428) (lf 1974477) (lf 1974477)) (node (lf 112160656154700) (lf 8781541981979301953572) (lf 112160656154700) (lf 112160656154700))) (node (node (lf 53328528744465) (lf 10469818454) (lf 53328528744465) (lf 53328528744465)) (node (lf 44535120437257) (lf 7527136375461634375738) (lf 44535120437257) (lf 44535120437257)) (node (lf 3482023) (lf 10067288086) (lf 3482023) (lf 3482023)) (node (lf 131950455947318) (lf 1900728) (lf 131950455947318) (lf 131950455947318)))) (node (node (node (lf 13221798021) (lf 128652189450342) (lf 13221798021) (lf 13221798021)) (node (lf 33538393350187) (lf 1053954470104891432) (lf 33538393350187) (lf 33538393350187)) (node (lf 132506252353741) (lf 918839885153534016) (lf 132506252353741) (lf 132506252353741)) (node (lf 3457353) (lf 87970325725196) (lf 3457353) (lf 3457353))) (node (node (lf 5436088337) (lf 918817894920978456) (lf 5436088337) (lf 5436088337)) (node (lf 3691405331) (lf 7527172396562072010796) (lf 3691405331) (lf 3691405331)) (node (lf 15101313184) (lf 1026930673049174088) (lf 15101313184) (lf 15101313184)) (node (lf 3473785) (lf 107762206408726) (lf 3473785) (lf 3473785))) (node (node (lf 828750302635278472) (lf 864793393506025530) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 5033746499) (lf 918839882200645686) (lf 5033746499) (lf 5033746499)) (node (lf 16175194287) (lf 1026940568519524438) (lf 16175194287) (lf 16175194287)) (node (lf 102263909990440) (lf 107763280150566) (lf 102263909990440) (lf 102263909990440))) (node (node (lf 123708011454609) (lf 131951865233510) (lf 123708011454609) (lf 123708011454609)) (node (lf 58829979607107) (lf 900822186901176378) (lf 58829979607107) (lf 58829979607107)) (node (lf 3293455) (lf 936845487368699952) (lf 3293455) (lf 3293455)) (node (lf 954868683179196480) (lf 111063962566726) (lf 954868683179196480) (lf 954868683179196480)))) (node (node (node (lf 110511187435657) (lf 981870490875019288) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318390243469) (lf 1053962166686400552) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 8265123235300205346880) (lf 1744981) (lf 1744981)) (node (lf 3490135) (lf 12349177868) (lf 3490135) (lf 3490135))) (node (node (lf 5570224147) (lf 1026904284770107416) (lf 5570224147) (lf 5570224147)) (node (lf 34638710399003) (lf 954857684774584364) (lf 34638710399003) (lf 34638710399003)) (node (lf 128108474179749) (lf 1053954470104973388) (lf 128108474179749) (lf 128108474179749)) (node (lf 9060401163) (lf 90170691190816) (lf 9060401163) (lf 9060401163))) (node (node (lf 8043492070650799079562) (lf 105563586084928) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907571876035) (lf 1008918473160097846) (lf 125907571876035) (lf 125907571876035)) (node (lf 16175145137) (lf 131949449314390) (lf 16175145137) (lf 16175145137)) (node (lf 94561624227847) (lf 108863060230186) (lf 94561624227847) (lf 94561624227847))) (node (node (lf 55528088969251) (lf 1053936877918584872) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388872717) (lf 8412670162993851039802) (lf 44535388872717) (lf 44535388872717)) (node (lf 3277089) (lf 81372987424776) (lf 3277089) (lf 3277089)) (lf 109960223178824)))) (node (node (node (node (lf 1204359) (lf 116557561659476) (lf 1204359) (lf 1204359)) (node (lf 11208507526) (lf 102261426962472) (lf 11208507526) (lf 11208507526)) (node (lf 6375989319) (lf 8855446063959214129210) (lf 6375989319) (lf 6375989319)) (node (lf 3522861) (lf 1044926382142177288) (lf 3522861) (lf 3522861))) (node (node (lf 6346382602072256233604) (lf 8264916047727113371672) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226795) (lf 981879282806997036) (lf 12819226795) (lf 12819226795)) (node (lf 12765696389844702937114) (lf 918844280918343752) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3539301) (lf 108861583835156) (lf 3539301) (lf 3539301))) (node (node (lf 7822122132367603810436) (lf 128653330300968) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11732417495893935505438) (lf 981879284820557868) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 13355992209000575549482) (lf 1053954471044661324) (lf 13355992209000575549482) (lf 13355992209000575549482)) (node (lf 1080947482513244184) (lf 828753601907441700) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 10805829787) (lf 1080976071224852556) (lf 10805829787) (lf 10805829787)) (node (lf 98530627489893313900199942) (lf 1053965465221333046) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1007675) (lf 1053967664244637796) (lf 1007675) (lf 1007675)) (node (lf 94567060668460) (lf 127556101013566) (lf 94567060668460) (lf 94567060668460)))) (node (node (node (lf 4630618117) (lf 123154362990688) (lf 4630618117) (lf 4630618117)) (node (lf 102816082665643) (lf 109956934729768) (lf 102816082665643) (lf 102816082665643)) (node (lf 62127843418185) (lf 8412616123096857378880) (lf 62127843418185) (lf 62127843418185)) (node (lf 3408193) (lf 15570370568) (lf 3408193) (lf 3408193))) (node (node (lf 1433759) (lf 7822284261949826400280) (lf 1433759) (lf 1433759)) (node (lf 106114751783085) (lf 8855274919476792344620) (lf 106114751783085) (lf 106114751783085)) (node (lf 15101321423) (lf 109958008586312) (lf 15101321423) (lf 15101321423)) (node (lf 3482023) (lf 1044926383081701398) (lf 3482023) (lf 3482023))) (node (node (lf 18143619768329) (lf 102265050841142) (lf 18143619768329) (lf 18143619768329)) (node (lf 1441187618913386528) (lf 864793387331960886) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 1679533) (lf 1008922872817385556) (lf 1679533) (lf 1679533)) (node (lf 125354795368459) (lf 15570599972) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 106113677910173) (lf 119857237246042) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595147913) (lf 8265006138411358617658) (lf 128106595147913) (lf 128106595147913)) (node (lf 3178761) (lf 10738425888) (lf 3178761) (lf 3178761)) (node (lf 954865381221548039) (lf 108864402407486) (lf 954865381221548039) (lf 954865381221548039)))) (node (node (node (lf 319495) (lf 8053899275) (lf 319495) (lf 319495)) (node (lf 33538124898317) (lf 981901273039798312) (lf 33538124898317) (lf 33538124898317)) (node (lf 132506252353681) (lf 8412670166292385923136) (lf 132506252353681) (lf 132506252353681)) (node (lf 3490125) (lf 91268860657676) (lf 3490125) (lf 3490125))) (node (node (lf 11879456909) (lf 8412670144302153367576) (lf 11879456909) (lf 11879456909)) (node (lf 1343636) (lf 8412616112101741101100) (lf 1343636) (lf 1343636)) (node (lf 6913040483) (lf 1053952271081848904) (lf 6913040483) (lf 6913040483)) (node (lf 3219847) (lf 7674755344256643710998) (lf 3219847) (lf 3219847))) (node (node (lf 50031738707987) (lf 981886983817871418) (lf 50031738707987) (lf 50031738707987)) (node (lf 13624729795) (lf 1080969471201902646) (lf 13624729795) (lf 13624729795)) (node (lf 1974385) (lf 1026943867054456918) (lf 1974385) (lf 1974385)) (node (lf 112159246352424) (lf 1044949473899970598) (lf 112159246352424) (lf 112159246352424))) (node (node (lf 8265006124671624773776) (lf 131951865299056) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410416439491) (lf 7822338323837052616762) (lf 120410416439491) (lf 120410416439491)) (node (lf 3162391) (lf 1507445) (lf 3162391) (lf 3162391)) (node (lf 1026926277217255488) (lf 130855172161606) (lf 1026926277217255488) (lf 1026926277217255488)))) (node (node (node (lf 900803497552822404) (lf 1080949682677350424) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 792728653582860428) (lf 123153356161064) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544308434414017740820) (lf 981890279936835648) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3473755) (lf 108861046964236) (lf 3473755) (lf 3473755))) (node (node (lf 1220629) (lf 1053925882802782232) (lf 1220629) (lf 1220629)) (node (lf 94905178124558541550665770) (lf 954857685848326188) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 56631493189671) (lf 8412697194487219961932) (lf 56631493189671) (lf 56631493189671)) (node (lf 83565568262151) (lf 7305658338692754096160) (lf 83565568262151) (lf 83565568262151))) (node (node (lf 88521223397525) (lf 918844285615964232) (lf 88521223397525) (lf 88521223397525)) (node (lf 125907840344261) (lf 112158239719478) (lf 125907840344261) (lf 125907840344261)) (node (lf 958563) (lf 1026940568653824090) (lf 958563) (lf 958563)) (node (lf 900814492534374444) (lf 891813893100847152) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 10773348921001831055364) (lf 105557411676200) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082885) (lf 954865383637680186) (lf 114912724082885) (lf 114912724082885)) (node (lf 3162407) (lf 1044917586049024008) (lf 3162407) (lf 3162407)) (lf 109960223309896)))) (node (node (node (node (lf 1335435) (lf 6845808651) (lf 1335435) (lf 1335435)) (node (lf 22542605918217) (lf 918839882200645672) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448519) (lf 8855464078357723643962) (lf 14027448519) (lf 14027448519)) (node (lf 3408183) (lf 96766150443016) (lf 3408183) (lf 3408183))) (node (node (lf 81605370723245044590002182) (lf 8855211858086892765208) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1053936877918666796) (lf 1450033) (lf 1450033)) (node (lf 14899962010) (lf 918844281992085576) (lf 14899962010) (lf 14899962010)) (node (lf 3457383) (lf 15570468884) (lf 3457383) (lf 3457383))) (node (node (lf 47832447000599) (lf 837764099160358956) (lf 47832447000599) (lf 47832447000599)) (node (lf 12953575611) (lf 8855446056262632734764) (lf 12953575611) (lf 12953575611)) (node (lf 16040943787) (lf 116555078352980) (lf 16040943787) (lf 16040943787)) (node (lf 94568470077484) (lf 1044928583044513828) (lf 94568470077484) (lf 94568470077484))) (node (node (lf 10671579287) (lf 1026937273742819412) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 1080989262411497526) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1958079) (lf 1080989262948466788) (lf 1958079) (lf 1958079)) (node (lf 109960223064118) (lf 127556503666756) (lf 109960223064118) (lf 109960223064118)))) (node (node (node (lf 10000343173) (lf 1053967664244621319) (lf 10000343173) (lf 10000343173)) (node (lf 129205167055019) (lf 1053952271081603112) (lf 129205167055019) (lf 129205167055019)) (node (lf 62128917192721) (lf 7822338327135587500096) (lf 62128917192721) (lf 62128917192721)) (node (lf 3522881) (lf 6124994649384040972300) (lf 3522881) (lf 3522881))) (node (node (lf 1140957193) (lf 864774699392434200) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607889) (lf 864785692227010604) (lf 132504104607889) (lf 132504104607889)) (node (lf 1008928926708908190) (lf 8412697192288196706376) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473779) (lf 96767089967126) (lf 3473779) (lf 3473779))) (node (node (lf 88520954929301) (lf 116558702215222) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288670369) (lf 102260353220662) (lf 106115288670369) (lf 106115288670369)) (node (lf 62129856929871) (lf 1026937271326900308) (lf 62129856929871) (lf 62129856929871)) (node (lf 128653330538602) (lf 828759099599880230) (lf 128653330538602) (lf 128653330538602))) (node (node (lf 123708011454623) (lf 123155772129376) (lf 123708011454623) (lf 123708011454623)) (node (lf 1044949476249747652) (lf 8855301948771138011194) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 3293449) (lf 936839989810561062) (lf 3293449) (lf 3293449)) (node (lf 1008908580172857402) (lf 108864805060676) (lf 1008908580172857402) (lf 1008908580172857402)))) (node (node (node (lf 1368199) (lf 128652189565034) (lf 1368199) (lf 1368199)) (node (lf 11068316686594672508964) (lf 1080980466318344232) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 8855446076609906966672) (lf 954868682172563520) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3424597) (lf 1044928581433901068) (lf 3424597) (lf 3424597))) (node (node (lf 14026940553) (lf 1026904284635775000) (lf 14026940553) (lf 14026940553)) (node (lf 34638307581975) (lf 918828887755554860) (lf 34638307581975) (lf 34638307581975)) (node (lf 7181459491) (lf 954875276960628812) (lf 7181459491) (lf 7181459491)) (node (lf 3441021) (lf 130851950936086) (lf 3441021) (lf 3441021))) (node (node (lf 120407194837147) (lf 1080966175620202554) (lf 120407194837147) (lf 120407194837147)) (node (lf 46734412161093) (lf 109956934729782) (lf 46734412161093) (lf 46734412161093)) (node (lf 1657386792661942320) (lf 125351171489878) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 125353386082344) (lf 1071984265803972646) (lf 125353386082344) (lf 125353386082344))) (node (node (lf 2617548835) (lf 900814488306286632) (lf 2617548835) (lf 2617548835)) (node (lf 8634004080183119200394) (lf 8412634134196832010298) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 3408153) (lf 13288562758) (lf 3408153) (lf 3408153)) (node (lf 1053947873035026439) (lf 130855843250256) (lf 1053947873035026439) (lf 1053947873035026439)))) (node (node (node (lf 614411) (lf 864774695634141208) (lf 614411) (lf 614411)) (node (lf 7449485359) (lf 125352379449384) (lf 7449485359) (lf 7449485359)) (node (lf 14295793812) (lf 8855446067257749012544) (lf 14295793812) (lf 14295793812)) (node (lf 3342687) (lf 130851279847436) (lf 3342687) (lf 3342687))) (node (node (lf 1243039678253408260) (lf 1080947481506611224) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12752216234) (lf 981879282807259180) (lf 12752216234) (lf 12752216234)) (node (lf 1612345298024710182) (lf 981896877006602316) (lf 1612345298024710182) (lf 1612345298024710182)) (node (lf 83571943850008) (lf 7305703374689027883040) (lf 83571943850008) (lf 83571943850008))) (node (node (lf 87971467575444) (lf 1008916278163537992) (lf 87971467575444) (lf 87971467575444)) (node (lf 125908377247941) (lf 1026937269984591926) (lf 125908377247941) (lf 125908377247941)) (node (lf 1007667) (lf 1080983764853375066) (lf 1007667) (lf 1007667)) (node (lf 981879286095626284) (lf 127555698294832) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 15369347237) (lf 5771804712) (lf 15369347237) (lf 15369347237)) (node (lf 13758980237) (lf 1053944574500323386) (lf 13758980237) (lf 13758980237)) (node (lf 3309863) (lf 6493974564656153624584) (lf 3309863) (lf 3309863)) (lf 109960491892808))))))
set_option maxRecDepth 524288 in
private def p27505 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af2348c6cd0d3919ae366866a8d171b3434846538dba1b62320c6dd0ca5184636e861080171b1400545d38d8a174a2e4c6d50b9118fe320863e8c5b190431646178c82185a302c6410c09178e32085e28d131a2c34446798d1619e2337c68b0cdd198e34586628caf1a2c32b46a98d6e1aa234fc6b70d3d195635b86548c9f1adc32746938d6e1a4a2d5c6e70b55079637381e48d471b9c35146998dce1a62319c6330d5d19fe319867e8bdf1ab42f746438dae190a2fac6d70be9166e372859a8db71b8c2cd46d98db6166a361c6d90b351b06370859a8d7f1b7c2cd45858d86161235cc6c10b0917c635f85848b571ae42c241e58be20792005c5ab0015418602b9060a137034c01e9076842b017c10a50178b2a426a14ac08505294036299901687bb021c1ee409d8102027204dc08101350f7e04383de87c7021c1f1421780be085a10cc05f0431090e0428242848b02141224247810a091a124c085049104b602e812c825f0174097407380b601ca04cc081013104ae02e812a82530174094407580b601d20b7c08302dd05b6041816c82e7020c0b943a180c20e821d1c06107450e761ab839c8bdb0104806421b80be086a09fc5ed0365049e0cc805d027e049a2fbc0c9213e17da30ac6b70c29179e06485f68b8f14cc101415b80f6056a1d2c0610749056e0ad85c70465152e2a585a48b8f171c2f3502580824092852c0250715428e04181a32101422602d804100e940560209014a1030394839c4210179419e2438ce88b4f169c04745d58d5a1752322c6450b6d418614090608ca3191c36b86508d77021414680bc87c3021c1f0409f813e420409143e5810e0f9232cc05f051e02f2003c2df000d110632c84408cfb419c04f45c98b92027a317c6dd0d76161230dc573059117fe029821f005e01a22edc5bb0c3516fe09b80c7044209ec003c0530b7e19f42ff820f000e000c83945bf80a616fc2ed90888b971ab431745a98016027c2e585a88c1b19f430645a78b4e027a850c02d00a6031c035909f8ba203e284ec053017e023403585bb0b8908be179822ea13711ac25384948ce7017c339509980fa08ba84bc2250c061b3a313c30b054e0cda305c6dd0c4d171e356860a84df183433e85c6812f020406b826f012d42563658638a12707b416b4215851e08522c7c58f2123166c36486dd0db5180e35b8602a0b30ba44514071814a02c403845918b0e119c2c845b18b62198a339c28f20b118d636e86728c4b189437386348d971b3436545cf8b9e027a32ec6dd0cb9423e08482d48b6b0cbc2da8624a11b10e45f1506983920d1a82ec3492043035482e45d18ba21b5c2dc46078462027c2e586068bf71b142fd45bb8d8a16ea2fbc057044217da7ffc6e70c49192e01f90208bef00b403445c38dae170a2e0c5850b363ffc35c45ad8b0a41a43464097808e025a2d3c5c90daa1702002c5f70bfe169c2d685b70c9600122e6c5cd013d0016002806c8c93027c1cc85cd0d8a1922845ca87045a286a844c06900020482843c17705a9421604682b30b861b5c30c4071807e01c2841d081013d176636285d8a103176436285cc800b00141cc505d810205f482e45d78daa175a83fc055005e031c09b806920bf027c82f85b6a0fb0a6c83dc05f042941c683885f6a0f31b542fb507780b601c2322c6d50c89172e36b85ca8bd317a40da40cd819a41da833d0670b9d41de0d9809f20be17a20b8c08302e141d605282c0824f03c40935073824201a42eb90718daa16da837c1b320db03e42f5906b8dae1742834c6e70d71418e0429062a033021c80c5067841e41962d685fe8d4b1b743525063852e091a0bac08302e941860f1820e82eb03d40ba505f8daa172282ec045012d416e02f829b20b3079c10a407780b601da35ac55d0b5f16bc35a5057810605d2311c37508f516ce2d98622a0ab047c1048eb48b2311d433185910b6316c436846358c6a0cc2829c109029540e681c8624a0a30e4c24445b58b6a18d2827c1e9008e080a826c11308f9412e31a861d8dce1872824c10b08f9411e1749045821e0b52821c11f05c51af635e85848cbf1b3432f5041896e40da81fc0e3069117862d885e0a07b196c338c6e70ce140ee33890398dce1b1a333c6e70ccd40de15f82b9017940d604981c7030140ce08f848a852b0a5412244638b1a131436586cd0d09116622c80a908c540c62c5846508e540be0088025070940b60f48304a0570c041829029810a07a414b8244a04f0c7c180502580b60374038500986ae4022811c0a90172074a1cfc061073d408602d80db028601ca80fc0af016a00a280ec58909d2406e2cd86910d9a1b7a1cec061084a0e7280cc42707c9405e2978537164d405606d805b029201c20edc0a30162075a0eac1db014a0752809c42108c14046164900f816e075a806c05b01ba01d2805c0e1067e0b22804c087084a0f72803c59b065e1b6c36e8636a00b08040fd8028a00716541e684932003166c3388fff8dce1b627fec5870b1e13947fdc6c90d1f1b743474ff98b2a3fde12f859b0c2a1adc3704ff58b2a0f3424c4ff3888a115405e4ff198ba0c2c57d4fef92e60c2c4994fed855615827f5c597059a0c3c18382f6843707ac14a821a9fd31654253846b09253f9e155825e9fcb0824112458d8b0e16327f1c3930761) (q (ReplayFast.packedGroup 6 0x1ee439387250e5e1c8239cc0870106119c251877e8e5f392c8af87830ef6163436486d10cba1a2439c81ab098e129404380810106060c250872e8e73020404181808e5f03dc413877e8e4b1cbc8a587248e5f45343a280ad003e41ec19c829f0a6a452c29b852b0b2e021c04080830e721cbc3a0858d09b21b24367868f0b5e138c2b083ef1ce6454c1778e3c8e8b14c419f8081010606043a2514d8102021413b852b0a6a07b48a6858d0d921a3c3a091370e711c9e3dc87730e4e452e8a6914a8f7b020404181828f731c6c8ad87270b1a457c36487bd0f71457e040808322af044c0c14e4b8102020c8ab47bd8cba1ef2724c0f703051ef60408083030603dc87787bc9c7b38f472482df1c9545760f89136a2b744ec38d5159810e020c25984a0a2af07240c051558b2e454e2c3858ea2a30f342494e47810e020c251471ba24e1d248a6871a904f119c23a471b8f6a452c3cc8081010606040e0871b01020214413811f1c8e3ab412a8eb8a29f136411683cd0a354536040808305a2060a8a5c081010a020c13b833f030145262358ff4a28f00ac0345145894a12528a1c6c10b5e156a315c6a90c551ad635a86c0a2831b0489fc69309c544f60f890f0a207440c2c6513b8b0e165c184858ea243165c1849120a2731b042d7855ea26f136427251358b2e4482899c60b0c3d44c62f68348a25f433423a485790ae1afa896d0dd08e544ae2c3858d0d9244a634786530af61392893c01d015604ba892c0490135448e52d8a4306c228d2890c22d0d863ffc17b511f9fd2129c31a8683098d447603e82790b9d446e072845e9ce70fa41f78e72a23303840ce80bca22f3e741d78fa8a22b10b41d146e781b61b9a889c4d91ff94446274910f9ff61632886c30b0661442e26c84e686330c6405e910981060c12883c587212316341859090a20b0c2c1559006a2071574880c5af0d9d43fe32f86a6a1fb148c29483dca1f71a2436d4319810a0a5c05e409f80aa027a109c28303c60b7c18c8212a107067c07a812e824b061c8418124a1f30c3411582fe859709cc06b809a85870b2c05382c2a1ef09d40be82d6a1eb02540c250f38692427426a50f189ae1392877c46508e943b634c868ca1d7135c34784e4a1d30ba416a50e781e605b2872c37509050e3634586a687070e0c00a838ca1c71b04870c5af0ac1437e06c809aa1bb198c36d50db8cba1a3c271858108e543660ff82d6a1af114c26a50d58d821aa428d50d384760c12868c1c906890f561ea849ca19f059424f50cd8cc6432e368858ca19319d442bc65f08e920c6364858c900f2134342407980f2201c33a454f8a9e02f20e3d095066106e60e381b9017920a608982d680f70aac130407980f601e441448078d96163442b473d8da6163203cc73d106212cc24e88570b1a1b243208079100e1cf441884b307f2133203cc07f00f20fcc40fc42f099901ee03d807f093211ac40f50c7857a0d1a32ac6550ced431614c90c383d20912428c07f00f2430241ec07f00fa42e23e0c58d0f131b2c353473d90ae161c03f80790e7a1f042cb858d0d9219043528653107a0c2442887890a6e201c860c43907e51cf640f885700fe163436486351fd220a439e90bf82ca127c2d08300a17b405c85dc675109b1b2c2c6483d80fe01f42968525107a213485cc4d90a3542de23384989cc713f42f5c69f0be106ce0d985eb0119191e02480988b87170c3234645819602fc0648e6287330e64322806ca0e706740719072a16b030c1f680370b4d42ce01883ab0732191403550b19f0e186e1d58f8285230a4419c861aa15f0a4c2b590ad88461552855c083096e12cc05e801702dd42a60cf80f502d9429e0278203004e044c1c5412183260b7c09050a181e6065c0bb816c8cfb031401b83ef011d05c624e817085e70b1405d845c831f01ec02b8287031e19f2119c28103c60bcc16f82328b971a7433a84928467172c119507183be17fc838820e8c37039430d506188560e9236fc0dd007e41822f2c0e10ae211720acc1590dbe179284fc31d0179427614881a9210142161a68396a0ff03c409745eb8b8617aa118c25504611a06338868109891b5e2b680d50dad41b601383868bd317242f444418b921102830c14720ed404683681b49fcf0d4c1d246e7808241da2e5c5cb0c111b9620f83a48dc718fc2cd46e189de0e2236fc5d301f11b7606c8403013508c601a81e1011a09bc11846d98b3618fc198414381b6050c01f90768dab09ec10e85fd818600d412d86d48b9717ec83043198bfa172c18c46d7880a117236ac0792109169e03c85a6800b016400246cd830e41fa117c07d045d1b1607590a08d7b01e484e46b781c240422dfc1870b7d01b6029806c80d3014c034406b80a601aa28cc5930a31146e2c9851a8a2f164c28b45158b26145224bc595092d124e2ca849289cf1624273415980f60562107c057041d023e03c808e846301f4118439980b20e62046c07901190e5e02c83968427015c109421180ae0842091c0550245049602a81248243015409043d180fe0f42357c43907e111e62c5847888ef162c23b44758b1611d2119c07d04650bde2cb82f68933165424c44958b2a125217dc59705f50be62cb82f888e7162c23946ad86163f9a274c58909d1138e2c484e289cb1624272469d8d9a) (ReplayFast.packedGroup 6 0x383a702c25104b638128b8c8230fa20aac3be516f84a2169a8b6c0b301460b228b5c0b5014615b41fc845ca2d3006c00683890a660e128b3c45d0a661432740ce81073220bc1c98818a2cb1634364865d08f11b5605880a300c205140e981d902fa0cac36a8e769d030e644298e9d00c2016c7168fa105a23a047964e9d80c2017c7a8485380c23a5c74f8e9b074e214c6e38e99875a3a62740c21f0eb9214e1d38e9b075a3a7474c805d00b6132c7408e87029604dc42951638b1a16ac3634e9b80b637ba70bc1ab02950e6602d84c11d3637bc26083991d36385c74d916180b6388a70bc05b05a2382a1ccce9b073238e26dacdb51c2d0e6605a80a3074e3a6c8b084610ae60dac02f805b1c2a387c10e8398a2c30dac02d8e30a29b02cc051856f0a1a14d41624e9b86d6118c74d512789ae138a74dce9b224e0dac1d380b50146017c8a684611eaa0b44798821f0ed517f602f8f5504f6087c02e8ed90162028c09881371e26074c0ec817d065617f473d514da29a3a6c893836b00be0b443b5915ba2b6087c1118f550ae63d0a8adcf191e6208842b98f22a2af01847ea514d874e0dac22d8fdc9d370dac1d3914d08b63a6a8a6c36b074e371c74c512786d60e9c22d8fa88dc33e7c1d58fa28c87006c00686e08733118c3b5436b87320e9c21e84350c8601847ea83af1f7e4534893836aa29b018402f8f51003600341c384ef1e5a087c3ab51278a6614b440450b380c23a5a852c1371d013a16030805d1d4604d4742436b8a5e0dac43088450f6b1364143c7b50b19049616f828702493e9e02d80611c593dce19d81d89c73016c71b485b80360034297852d070d0f461a783d08c870eb41cccf7300be016c70a805d1bea16742d08e391f4e389a004c52f0a4a0f7a001c00900060e621b5c52f0a52216a018c03100d60dac32185b89fbf0af41a44f278226074a08dcf270eb1046608d81190b513e9e16f87a89db7047c76d4f63843e08847b1833f1e453dce030805b1c6a0eb47e9434d869a42ca7b5c21d043e387a71cc06100b638e427c8e2c9ed3018402e8ed91fa20b7c27c8fb90b463f7a7b1c05d00b63bbe7568e0b026e3bba7b0c05f00ba016c70a8f3b9d6a04dc77c4f27902208243d04f218f4a20bc104875c90bf1be442f86fe9d0714a42aa4e5b80b638d272ac2211f1d38ce40e87a304121d6a22dc0b501461184297845a9b8f028c05a856d08c136d610e8e209b5705940bf4863826e04e4741485f84121c4a42cc31f068d214e389870507261c323a6c6f90eb6047c3a6484f8442087c790484984421be241cc1ff05a520ae10f8e32800b00141084331a0960cc22e7c055032a173a40bc33b05fd202e02683c7070d1ffe06980748f9306c40e3c1c70b191f1e0e7845109a11f1607184ce8f8706040c280f320ad1ee635486768f6b1b2434784e28f63136426d8d088dcb0f1437283c88f3700fc03b477386c61db626c84e28ed30d8427147658b0211c42734763830205fc022809a8e9f195c34a4721820e0b5a140c53d09b614520f1c0112149056e18581f1054e098a057c0490139021e0078531010e14d42834087815a007c83d800f0a621c6c04387b10ed203b44294087801e14c438d80870a561d8c05780ad0eca155429e8fb4810f003c298871b015e02b4043808502b63dac7d3852b0aaa213c2898fb482b702b400785310e3602bc0ad852b0aa9056e056801f20f603b40ad8fb4831b1a2c359415b8a7a14ac3d640ed84123d22050c1ed05a502061ad847e801f003c3e487210e361e6c893876d061a16342c3808501061b24363861d0102194c2ca857f0b26371c6d58db505c20a040f1818d01da056a040c7c70ee602b40508081010a1d3c16282a91cc2095c7b0476d801e1c843e3871b0f361dcc89380ad0142007c3b6479986f60f123b6c74f055241ec16287499d7a3cfc16f8f728e431c6c00787c90b0e1dcc390858d0d921d243298081010a3dac12b8e708e93164c29287c48e4b3dac73882511efd1c8638d800f0f3602b400f907b0e9e1c8410487c28e431dcc04080851e763954128856f1e7d00860e68344801f003c72587210e91003e390800f0102020c8ab8748801f1c843cc83090f6a0b342cb88170b16003c010852910be2164314c4db0b810086043808308ce128c415400f8e421e643da8725015e028422f852510be08b440588170b160c2416685970e36003c010829f1fed0086296834310920c341b284d905ee139c3458628801f1c84007852510bd003e390880b102e1e640408021001e0214116852d0ae221241c583651ec6096c72d47258e361c843cc87b9107202143ff88630eda149c281872510bd1db63b6880b102e1e64010800f003e21241c5820306ca07c479347ff9016205c010800f010a10e43ff885f0a4e21241c583651f351ffe1168f688f73202c40b8839015e0284010800f0f721ffa8a5c1f109d13b3607b84749c8b135c2c485c09c833b3472283e91c813b361f583ed1d9939ce1a785a89c930b141a44e3da1f6131a3dcc45b070a10d41af8f9a8f6b1c843da4783839a0d223bfc44909a91dee29d85a48e8b0d94271474186ca1ce635c872f8cc611ca393c36508e51c8689d87208e4b08b47b547218e4a1dec39087390102020c2c686c90cba392423a4725a2be1c8238dd1270e36))) (q (q (ReplayFast.packedGroup 6 0x1a41c883ad00020b1c0038407016613540da840f1f1906d602f8f55026a2122000c007072204d407b805d00b600040a5870d000e0e4409a806900b603dc02e800102961ba41d583a700be01441c7836b1e9e06d4785861b018e061c2d3400186d610542658007072204d403483ab074e017c7a78fc9036a000430d441580d20e9c1c88007026a0eb401680e900be10541638f55229a17dc7c645c78166103a2d8c6890c790e4602d8069074e16c471583a91c620e4471b45b1874e001c07b847d22d1116e02e8ec4880f016c203436b874e45ba07dc195090e048a034c0611f4203ec030836b1f0e0e9c03480071f4e00b4030801b001a16c409a80e922ae3a7411085e70b7241ac2fa82911e5a077c22d838909c207da148c45b0c8501a60308fd501f63e9c003806100d20a42205c2ab06160cda034c36b00c203dc1d380b50166028c00c90b10906102c2b6845d0a6614dc294824500d21e143bc83631f7d01a603080691ced0dae059840f22ad0a467df83af1fa103ee7d3800700c20dac78085c71dfe03ec13980610166028c78881218ade0b1207dc06101ee3a140168e4d017e03ec2e2808d0496018402e8ea300be3bdc05980a305820ba419c86ff05be3c1a07dc0611c9a02fc02e8ea301d2017c77b80f71d0a00b41d385bb0ba617642ff80fb02423bb42378f071e22190c1488f09075e3c322e3c0071f4e0dac03080f700be3bdc1108e8500b601740a586f888b711bc07d436b88b60dac7d380070272031c01685b101d2061c80845b180c20174769445b88b601847e845a78bce09ec82f44af8cde432a22dc05d1f4e001c09c805b01ee0e9c0a5840b030a1bca20ac3a708b50dae261836a881f15bc805440b816a028c20285fb08b90e66880855a872302d4051856d22cd027e257867f0bb9023e1168fea807716c423940078076129402f805d00b6023c00383990816027c7d384171c3e38c46fa8e1501a209ec24386ef05a2173c705906503be087410782df1c4e133405880a3072205147b9409f8732027c0308e9d094a01747e88f871da6103c110827b05a23cb426686d51e1e130c37886cc813f0e64252805f00ba0eb47aa8ed91f1a0b440008f31099a17f2003c3a700ba169c00383ab013e45bc767409f8076001c1d3808f0b4e0eac04f8487074e45bc2e3861a813f017c8b78f4e800f018402f8f5100c20174769808f0b4e0e9c030800722de42c2003c03b032a169c1d380b50166028c0308051003209ec00381371e1e45bc7ea8fbf0ada1b5c8b5845d0a6e39dc7e78529082a091485a806984a23dba003c27b0b4e0884064803b032a023c2f78069094a001c1d380611d2e3edc267814506761c0c04f856d1fa9027e05a80a308ba14dc717871680d30e9c6e385e48003105c0288195090e1bbc064822104f6172404f85b7000201a22f2c05f00ba455c7c88f5b0bca3b722f7c5a700c2023c01d805f00ba3e847628f471efa179624385c784421d6a2d3c08f00760e9c05a80b30146018402e805b001a006470f8e2d1bea121c71c856d08ba14dc29484050efa09146f585c71c09023e02d808f1bde023c20583a721660eac8b78e928817018474d8e991d2d023e02d808f080f388c0308fa107320e9c1d5916f1f390e6603091611f420eb47d4408f811e00ea163c11d1c7104961d58fca811f12941d38061011e133c22d812522da15bc7ea811d072104961d3845b06720b1c092839180ba016c7008e311bea130c2438818824b105c02f805d00a20eb47898f551db23ee40638137090e1bbc09242c7874e01848a68fd4823b0eb47ee408f816a02cc05880a3028a0cfc0ec84cd0bca15c429b82c680770e9c0598e810076023c1d683ab023a0e447e28fa909aa216c8054391874e0eac8b781b5816a02cc0518fcb0ae63f4c22e411d8076023c4298e81023a0eac1d380b50166028c02f805d00a200648b78fc91d9e3f2c7a7861b099615b48b580c904f63c2c22e8fc3030e0f9c29b8529080a104c1228e751cb63db208ec3ab075a0e9c02f805d00a2006c0068fdd1eaa3f147d48ed91f1a135416880c9044205142758f31070e00bc1f38537080e39ec12d811d0721023e4298e810076023c74e80611faa0e9c059805d00a2006c0068fa11da63f441d780cb1f7e0b4426a8f2d028a00bc42d84eb20160e1c7c383e707f614dc203827b1f9e39dc20585a6811f00ec02e80611da63a044298e0f09963c3c09b80c700be3d447d08399036a17fc04741b580ba018476984cb1e1e061c09b80c70b7a17bc0da516f816a028c200885b08b93f4e29b82c49cb700ac8b74e2f85561bf2707c0611fa5023e1688f2c80773a04429806100b600ec0478e2c8b4f096c08e85a6811f458402d83a70166017c02e8051003600346fa8e151c6238dc1d48e2b05a2382c0ef84d5028a216c275900b070e387c1f384070a6e034413d821d1bd600d412d808f023b1bf408e877c8077016c711803b1c1d18662fa86189c1f028c1d380b508ba016c2b68e368bf7003429890de80773a044298e5b080200ea1c8c27b03be096c047c5a7011e0e442e285fb042100ee168844f07ce132c1d380b30146018402e805b00a200647168df51c02382c7158187007638dc8b585370a52101471782c5048a37ac2098e1f1c1e030470285a69c1f017c02d827b04f2) (ReplayFast.packedGroup 6 0x468615591aca00733c48018aed079a10e488e8b0aa007400c529858b0b2a10e47b98a30a007162c2ca8f6f189e0f3421c911d18d933c63de8d4b0b2a346459a8c9323722a2a517c4670b1633c48d08a2f14d20c2c8014cf18b2a31348d48cf0a343119c2ca83cd23722d5c63584a7234146e615391b8a37b03dc2c8513985560c2c89c51bb85560aa451251b98b1646be18586c3200e19c418691af22fd373e174908e9b9b37348d98dce9edf0c2c0d88f6f0b3546de21383e0a36b119c2c685d70d921b3c32e860308ea084407b83af05ae07b411451b3883a0f828d8c4390552175a8d7c153060146b618590e2a3570aac35a51a98616129c8d3c1b11c794696088820105ad468e630830b15fd468686e8fe8a33f19d432f8210a33b2e0469088d9233711ac2539032a3330f341405197855615728cac4671cc5289e15582a9144d464e21383dea3230d7c818518f81ee4612005c1e10016182484c518d83d2455a805d00b1b8d462e1558336a3134334108518788ce12523f9cd070fe635d47fa8d92a30b05fc0c180d5013545fe2338ff4870b004c01383849ae716542c98d72a2830c2c35f51258b2a164c69548d38552438a468c2a904bd1fe6153832e8fe735d42338d368fe311947b6470580021c1200fc083003e0a5a3f5c8d1202e234a0c7c2df031d1ef68c0914107020dec1b9837f02261ef416b81fb224a45fc0d580010fd61fe43f987f1079a447c3f75141a19e0594251842722811a0680b84a70d0145ce26d853d0a2d066e8b98301033605fa8c1c2ff068e035e14680d70589460608984828607020c0428302a2ff00a40b08296a2fb2c5c80b8b0aa24b1ef40c2817f224a05840518028a2f736142538d6ca2f307640c05177817602a41625175863e0d128b9c17f030603540ec516f9fea405c679516b9b4a0aac59951698b2a164c6c25003894e400a8b3c5950b262e3a8b0c2ad16b1455e1468244a29b1b0c3388ff4a2830dfc896c35507bd447625386811fd1445e21c8435198944060858482a1f707141a3463982a63fd2309c42d073d06a60d4830084c3184c31c832f066e0c340d582ff030a08ac044826086670aac30986390d5a098c115808905fe061418681ab0665437633a866b2065435633586749c9b39347e150cb82ee05ba85dc2a71df93dce1858f72852f0c141808297048942d6027804b090142ce2358aeea16307b47fe50ab8e5e1db284ac46520f30d8c3b9872f8e5e1a52838c46720d711946aa506586ca28ca82fc8cd0cf540f61b28f6ca023054c805c22b06093f6e1b290da9fa707c47fe4fcf86161b6a7e4c22b21713f0e18f82fe9e1b11942d543f59e1a1a5212ec3650d4e1aac34586570b8e09741fa416982d2127a7dcc6990d8d3e9e26b8ffc9ee706c40d94f6f8c7e189a7b6c58b22593da62c4858e8e9f0fd43a784e69e9f011c04e463d86ca162c36d86bf0c7a195c34583f504aa171a798c68b0b8d3cb620e84cc9e2708741974f1181b20262786c66308f13c2e18685a4836b06d423c4f09861a0cba783c16b093d3c062c686c90d1e19743b284729dff10741ef4ef786ca0a1a776d0dd08f13b661ab842507bd3b3e1df8043078d3a8e23384651a9d3a762338e809d370c1417f81a102dd3a662c984d91d2f406c2724e93900e131a742c0010ff91f2e00087ca9d071aa485c4e818b26136c8b146c588ee17de33186948aef17dc2bb85790a361ee424c45f78d861b1433885f68f831f041404e75833e03d40b74e5b81c61182726c31f0c8538e60b783009c5f1f0428d4e0f89ae4502702c6a50d62156a6e3c4db0d8928ce23390b7207a11ca466c63f065d216e86d86c8888303442204853a12a1632424d1171c45173e2e7814e8fff43c460947ed900e1322378c39309f51bbe86690ee8d3b1a74353851a8dd30d8c81846d78892133236ad0cd08e50dde225850306ee0f0a366c19701790bee2c182fa8d8b164c86a46bd871a139233fc363222119be00087ec8c8700142d2463d8b26136486a42138326084a30dc1a3215504960928fd4845f0a0c117460d82721b12300c02b0d7917fe01e87fe8bf317bc2fc809a8bfb0f7c1aa84808bf70f841ef8027219e09222fcc013002a091405d83de800713e400145f78b0212622fac165094117be05380a9048a009c1ef45e7887213122f2c1c909a1177685d8fe8851f0a3c10c45d983e2089c878868f0c01079e0f382168baf15842e8d1010b19173e096907f02a1001621482990a421552001c0030009171e1b2910a8b73119424645b791e623341b288da8b4f03741644415860a0994815411d9c6e04747ea440f86ca0d8c51944079a8a0d9468a43bd831a15721c8c925125a0d94493438f83d2080a1b5c1a321cd0a5606f83bd00e507ae0f58294858f0e1c1c583a708de01ac2e880fe85230384107c2c10a620b220efc1df041e07dc2fa85f8850f135c143427b88be0f02034c0b5016614bc741400180ba0e9c034800104f60eac1d68ecf22de3b6213dc05d00b637d2108c46708e506d632e8683099106ce87d84c881f74264306911c800f03040d94001800e03a4203806901ee0e9c02f805d00b60e4401683ab075a04d400082c71eaa3f140da814b0b8e3e3406485e7044209ec2db85b90bae41e483582911e6241c40ef821101f63da47ed41b5882a)) (q (ReplayFast.packedGroup 6 0x475a8cfcb7b16f22e0488e8a94a003162489281532002467c6e6500191261fac1859000a33f16340d8919f0da213642f08ffd03da0b5c07b817702760b7c77c4dcd9a4a34bc6e688dca3b3474c8928589061a47640a98f0923af47548eb858d03621b440e3868906163f3c57851d9a0560bac16951d7916e224c88288daa3ab2bf462f91051a95472e5908d5d1902365408f91caa3a7059481591d185a60b5c08482eaa39f341423a835b0cc2102435483cb217131ee63d910a8e9f047c3a750fba1f602f286ac5f70b8d1d3e86a84948cab19541f8463d8b2618f212bc2570e9d0ef615683bd226d4046808849895c72c345718a3315e5473615391bd04c131be6378a331889472e1558ebea393054c0bf51c7a10604ac0118296a35b135c317463d879a18f235ec0f7212506ce21c81b284b30ab42ae424f89b2157412782590d7a470a89cc3cb05560c2c2c4859b0c2e098c04486ad0d821a4c885851306b646b489c51c58ca618dc8c551c389b2145a8e0d1c1226d406e2c9901b0ed9470630b8696a37f16542c98b128c770c2c1558fed0c760cba8dec68b226d46ee89b8b06831b06342b051b98b2a164c6c151af8b2a164c6bc51ad885e10228d3c2091e313c267848c52a343044c872519f9a42449469d8d2b18b62be446c84a70b120c2c8d35179855a2cc28b5c4db0a7a447e10484fca23b405c33c8a26a1ab435424550e198e20c2c58750dda16e1ee63dc85149a0b341423b505fa33e461a81dc16509453cc679886bea00703dc23c4ff983e231327e4c11f160528ce1e68365042228cc33081530d523f2418247f186ca1fc27f8cb7f11ae047c68e4fcf91262bbc0d88f73894e131a784cb51116e31446e6c46b19e1341633086930ed933c625390dd202d31fe26c84e5202e31ee338868c98eb162474c4c4d86ca08442fb84e89893164c2c583650b8e1a5434986630d8211cc58fc46523452bae1b290aa945f08247a145fb86163a622fcc16520560b5c08482d3204e0baa28cc5330a320594180830520560b5c08490270b4212842fd85f90bde02e48bc4a278b263f3a28cc5330a3118ee2d7863a944b40ec80b465788ca353228cc52d0a3115e618f82ff0aef1fcc1224497879a164c185857704560bfc18684970b0e15e45308ff5054e417a24bc30b0ca61b0c36d90070c6e19c432b8251221a125c26183f28dab119436a489587263f523dec58d0d9218d480b8c408d030a9c7f24519912a1a046b985190f7a2c748838c7c8f7b1a046b985190f7a2894579910718a928963408d730a322894586910718dd28963408d730a3228945719107188928961e685190d0235cc5128a270f822c6a513cd730b0e289c8d783cd0f8231ea512c5871a0a2c7c63f830b0d8619c48bf8153205628868de82d68d031a0444ad027063e057417f87f3048a07a416b817719e20d1a3f9c0bb05321a1a340c5190d021fcc44a8cfb18e610e45158a6e912b22545648ae9087228ac4f74895912a312c8d88a2c912b165488347f38b0e360c5988c8f0b2a4242340c5190b261a043f98587112a2b848488c42912b10e444a8ac11456279a44ac439237622548d88a248fe71a042c985190b0e1ef43f98a2115ba424461f4a218f7a10e45108abd13c628ae15685d69443438451591b1144128ae21c8593112b161c8d647f38d02146451587f315762784156858d0d9e16bc2ae853d15cd1fce1e68439223a2afc1e68439223a28bc3f98894945f06c43f64a2b8a321a045158593220e287c154884d0d66157429e8c4894570f3428c86810f8228bc8d88a2a945f10e428c85930b0e4682340c5930a32161c3408c7521222c52340c5930a32161c3de868119ca3fc41e686c30ce23fa469146818b2614642c3868115d6424462646818a320f3434087f3113e2b2c0d8911f16111a0651785190d0222f43f9c10905ae40ac0a9884d0cea45fa340c5190abf164c88345198f7a14642af902702a636546c98d751a0e1fcc1e686770d520a046c8455f8a321ef46b98d95164234dc640858b05560c2c32986c30c6e19c43f981531e120c0228cc5191b0a14643409027063e29c40ae82ff19fe2c5c6c382a90872157c1a3828d19e30b1405485550d0f12fc2d2455f8356132434385af0abe14f46c046818b2614643de8cff162e34bc6c38c770872162c8d045198a3233c481381531b4a345c21c86811ad933c62ca87bd1b4a35245998d171922162c21c916b061633c447e810905ae07b480390f91ff133c62c58f728a331ef46788dcf204e0c7c0a982ff0456373428c8ce7119e2ddc2338cf322de129c86e4519863e0bfc115902702a6373c1e684390a3244746924519879a119c8bf86750cee19ac35482810a3214ec2d284a511f62e948198d6a9b9b34641e68dcd1a961ee48bf4dcd8a36136c6d14cf18f7a400c57e900319e216543de8dcd18be237467382ab061604241e682d72056054c2bb822b05fe0c3419790070c6e15e431a8ff49b9b400c67885950f7a317c67382ab079a10e462f8a61058637347b750e185560aa4510500399e2400c8dc8acd15da228421c810905ae27cc81582ad21c146e6801858b19e216548dc8c4f119e0aac18581090b360b5c30b81ed200e43e435651b9887246e445f810905ae28c481582a921c3054c8bf90e10ced46e621c858b0b2a) (ReplayFast.packedGroup 6 0x2ccc18586c30ce2405c6b645fb89b2044c16b902b02ca054c0f6858909ca3a6434686710b8e405c636830b1615171e63b830b162d157e843902a893317ec44944739e1a1a321e7c36507ea171a018c519033622fc0188d310a320f3c813831f02ca057417f8d710af207a451043cf8a322c646c58593220e31e2018c8bf03361464018902702ca05741e7831f05fe15e40f482d701ee433421fc47521de119c6a743cf8a32066c018902702ca349c0a988bf217a3472018c8bf0336146457180310a321634364865d0c6a0f3c5878a2516050f3e0b2902b116e2c0a018c8bf0a32066c57185870a3200c464283cf235e42421e7d0cd02ca40ac45b8d608063157c28c8af318e2119c4268675144240ac0a9917f0932311c1e7852f190e119c4268a2103da1acc2c686c90d9e1974301847508e603dc16a82eb026228a41548561236a08a421f803095e705948158c6505ae03dc3774ae395ea34ec2c3910d18ad22fe0cd85191a7e14646c788bf204e373c0a9816511ea35f42338ba119e2359245fc519165236746c7858b1912289c3318679117e35f46b28a25a1de405c07b815320560b5a45fc1652056359445bc2d70fe703dc87747eb86b610223dec5f704211d962c48d830b1a424429786c90afa33ec32e8726807714bc01d466ba25607b416b80f7225d18f633c914484bb28cc576424f8b12093c32986c31d321ac4351855d049a470a12bcd870a5e33fa129c4d918ee324c2978c4f079a0d9431e825d0a36094c12b424f849e1ac434786a5226e094c8e146658d96098232bc1f1222517ee08490b105ad03ee13c80fa833719942fd819b204e420c0ae8165063e0bfc2bc8dcf03d607a416b80f70cd61634364865d08ea119c32b466b9aba2e644768a7720aa3642332c5fb03362df468d8af3204e420c0ae8165063e0bfc2bc8dcf03d2235408f8a5903e23ab22fdc19b204e05740b285fb0cca0c7c17f857903d20b5c07b858d0d921a3c32e90ef08ea119c5318aff227a3542332c5fb0336409c0ae816502a60c7c17f857903d607a416b80f70cca2c2c5c58a6b1ad607c48d34665a1de198432d86930ce245f480b8a71227a36022fdc19b0bf6409c0ae816502a60c7c28c8dcf05fe15e4096822b0fe6004c01381e905a60b5c0bb83470b1a1b7c36486c70c6a1a9433387eb0cca14ec8e1919d1a55199618f86870b4a02a42158421058a14bc2b7838b023a0f245ae8ca5023e3b722fdd02702ca054c6e78dcd1709125e2c485931e610cce115825e8337474c0cd8333092e14bc2fd86651ae6162442686bf06162b8c58e466598de31f22fdcd931aea2c8464086651a0d125e8e9819b0666125c2fd8d730b1219ac2c7830b163a1a1626c85910d7a3ff2335d091161917ee63e8c6308ca17762c686c90aef1a3c32e91370d7a11d224bd1d3033635cc2c48b211902365418586530d8218dc30a918b0356125c0848a77030a02240ad449791da471c5cc82c323950cce0cd8d371a6a13645798fd314b1066e8e9819b0a5e0ccc24b810905ae07b481581530aee3c048b485fb0bb91996185863c8bf717ec2c484a7202e417c33c83650db60c2c57645dd9b0a312467f4577a0021634364868f0cba19943b2847306ca1ef46214497892e44742c491690aee119c2ee81b10bf6129c2638e3d0d0a0c2c3359033154517ee6798a331ad917764678a3311f915de58b8d5519fe0c2c3f84497a00242dc0a9803b217a31045198c688077318462184650b1a0d9401d4333a3a6066c2978589224a0ccc08482d72056054c2bb84970bf642442c68a2515dd125e6978afd1a92125c673457798be31446298c5b187e0f342ee4333a24a0ccc2bb85fb224a163484886d10d123f3a2fdd09115e115de46e8d251a5e46a457e433398be314462988b716a211ac253858d2066199c363419ba3a60ccc0cd810905ae07b481581530aee22fc78091690bf631fc233916f22f6461a45fcedb117d447685b81531e03162433280f705ae07b47808365223a165485e909115bd44765708cfb221b164c84850b7a0560b5c07b8664a00331dc6488a33189d0cce8e985770336042416b81ed2056054c8008edb05ae40ac0a981ed0b121634364868f066642dc85e91ba86671634365830b21220ccc8dc50b7a26e2c4a800d169117e17ec63f917d230e42dc80b917b227235ba63fc5890cea19e434586db061644dc59945fb8b1236142fd8b16917f31dc6368c7f1921066e2bb91d30b12066c80088be9db7163433286c901ee1a3c16b81ed1db522fe0a98589221a22fc8b491a3233e23f4471911d1141467e23381b119e235bc8cf8b0aa34723a458b8d870362467e18591c4a21b2d645d48aa3171644745c950018cca03dc784c2eb05a93b6e76d90bd226e31a276dd13718e51b8e18586e3221922fe63b88bf18da129c2f1c4670e9d066e8e383010336168418680f70cca45a42f18b591756441455146658b1a1b2432e90ef08ea15f423391a322a5178e8b48edb0bc623fc88288a08bc706c478486650c7e178c886813b023e2c2a784d0ef104e355276dcc77117e31b42538eda8aef474c784810905ae07b4815815302ba400418682ff03d215da800d1250b124754418868f0c6a3ff489b85811a56348425384949e13474c89285190b12476418082ff02a607ac784919f2002)))) (q (q (ReplayFast.packedGroup 6 0x127c1ef8163203d30fe30a906b1a5d2c7e0af849e961b0004427875495e7401408182d48a2f1a8c28b485b8362189a427c85b1c12213c78b4aef859a161c74e46dd820600a2024c0490db928ce2c38e8090b728cc42d4ae39e82121c7584add9f0238a41108f4c94c700043aa429d853a41ea519c223043a384a0e3c30f060e071a513c11305b128867128f7f04423d22082c029020a11f250fc1c309a5217621b8fe290b73cfc4278e1c8fe33af416f8f3e8fd738dc3008e7c8f8f10f488b8c9886370c6c84f455f8abe0b4a3b4c00d0036016c030838b07811d96006801b00b601841c583c48e9f10ac1e346f1a106052a371c3c71d9e41da355c4d90ed119d62868fae8bf300043bb445798f63fd21e9cba91ada047c47e41b9899a135425b81b8863b0d4c1d04261888e115c18c424f89b2145200fd04d003d024e22983c6803f007c1e98261003e093c29c803103920c7c725831d204e0d1c17f828d0af20b1405187c7048a009c80c809306b617e431cc85b0b1917e657c8a5d0a3307c4888449988ce11946a94261803e0f4c13043e588ca298a1e9c0311c9607242bc831f05fe0d1c15c8571048a179400c904084c317e400f824f0a7200c40e4831f05fe0d1c14682c52306091405484510f6a009c1f287ea8077047c762401f803e093c2fc85570a5e00ec13085190c7212641e98ae88933165424c46398eca2c4a28cc6850a5e146457083650f6914662c9849884c317e42c4912504c2424457c42618a5e098424c8add079a163436486350d4a42e41158305088618e224cc58921210986578865714ad00ee29785f904c200ec6398c4b07a70d948c4403b8a5e17e401d8a33157614bc5198657143d09862978c5318b630fc41883cd0c6a1a9485c822b060a31440a99148803f093c2fc85390d5612642c48675003e46e48488b30803f15e400f803104c22c4c3c6851884c31624155830b212216342be86c90d960f4c13046758d5615e424c801f006231cc3f0851988ce21342c686750d92197423a80f705ae40ac0a991450a311aae24c85930bba454c2338b1e8cf3119c2328c6089331624892849915f2424462d44998d5600c426c801f15e2163424c8ffd0d8e1b440f686670bc20b5c07b8a950ef215e42218aef023e122c09d84a50356146433c81808d5744942c486ab02f2454c1858c588d57424462e425d86ca097233cc40509a119a629e86f08c7b072426a45f588ca047c3a7848b02a619a40bf83d38cba3b3218ec16506020c6c18e801f0062059414b9035003202f41e984b10be9171e2d690f08af30c9c0ae83008a3314641fe84d1038605dc784425d86c6328a12bc3650af1093e018801f04ae093c0e49027063e0d1c0ae82ff051a091400c85390aca40dc129c4b70b49093e12b85f90a72093c30a825d0aae17e48b485890c7a171c51982531a2a0c2c3608693227a294a2e3cc5f19ce351418583cd15c6054c805424fa2d2093c2e38d2f0fe2355212ecafd04ba2cca31ecd491922345c185903c8bc71194575457986c6326228cc32505fe0a642d2444388ce42ca12bc2570b2a00c429784430392409c18f8dcf068e054c17f828d058a460c30a87c7030a129407b8519092a19d432f847515fa35240bc8d44888714bc2ca8615088621743cb886102f22152221c5e302ba054c018852f003e110c57e8b33166a2cbc26c853d215643741ad83cb01260c9417f822b0532470c2d2863d0d55110e2f1815d02a600c400f852f0b2a16242bc82ff0456110c6d28c93144e0c2c33c86c1092a1aa4252877b2385110e2ca858908860c2c15586530d8618dc3388337092a06ac25285a509a20a64856461588ce11ac69245798a5e0c3419285a10af20ff40d584d08bc700c42978595003e40ac1808297060a0b5c1868325064e168400c822b01ee0ff426881ab02fa15e457e8b3308ce473a2bcc5890dc6110c64945199a962eac47f85e31add110e64881791919095e1f385f9049f45a46c28257162e36040bcc53d049d024e1fe840902f2024c26884b701790ff622884430179066e25990ce806300c485f819b0a320ff46c585931632363c2c3811305ae40ac0ae8579212231e21fec19b0a32185401883fd1af2367408982d72056054c85e8d6087fb059486784a3084e044c1fe46158c2a00c485f8a208ccb0a9c5364615a17e00c457985870b26066c28c811305ae07b48158153161a199485e8c651606194c3608a650c6e1854153862704c606ac04481848ccb044c6388b0f0b1a19945364b0da1c242f4632830b16052bce0cd85190062044c16b902b02ca35f40ae815303da2ca42bc8a7f19120a9c1858d65202e19dc33d86150c7e097c87c832e87fb12040c183fd0bf92b8e2c9914c8bf70594180419b8bf6066c08982d7090607b41ad9110944b12942d24a2182260b5c815815d0af122fe0278387116f009c10145fb8bf600c408982d7205605940ae81ed1642364c2bc8a7719020c2c8e645fb8062044c16b902b02ba05942bc85fb02260b5c815815303da22dc2ca90bd117e444c58348bf8b1222fc8488c68917f07b488948b78bf6044c16b902b02ca07b48898b1318e629bc185858d0ccb0a9c332489382263c222fdc11305ae40ac0b2815d0bf615e62bc831f03d20bfa2fdc11305ae40ac0b2916902a616242fd8d851922) (q (ReplayFast.packedGroup 6 0x37c1cc5041860e254281cc30b124540d60e190d6a0670c1c166830f2269407e21c84c89b8f163481c8fea8f730f343dc8492888f0d94223460f845a371a28bc25f045a145c3074e739ffe3faa194c4131ce502b604981d6815702b4055800f065102160429108a0330e2c1e1500b8b26454a35ac5870d6940061b2876c9feb40941a445db81960d3215ac5db05691a862d986a09fc714c40184fd3857643ea7e7c1c9099d191e2d684e28807100c3234fc7847609041014f979e923b1c16f8f969e6b065c8134b8f8a7a2e3c1404f2b861e3caa797d1c104bd3cae2cb8307200d028626c88310d1e02842724f1b863e0d0a12fc30904bd3836009906c9b6b14347e347ad808a0272326c37f08f506a60d181a887630ec432682108c3308243d642b3856636d470642b38566088410f8f2485673c6c1118f4484f309e479784111e5509e620684191e6907d6064827903c200bc1268223056618640fa40d3894e118a01ec03d01a53eb602390de8ee7443c3b94f8188d645427b2c0f3093d000e20c80029ebf082433643a3883e0e8a2dacfeb061e16d23e2c7c5099939661108e589e9b0b441a44f4184423ad2798ce23026e3b12417c82f1c153cb675f81371c3d3c86200857101ca1172015c02b00d53c5e05280b908b93c3e20e912c9ddb004477642f9859a0be20d3c1a702593c364678f0199e6047c5bb4eed804a0e1a212c943122208244df4073825a04ac052801100e50d5e212835707493b6e20d841109893b3e02a805705c93b36259849e9d63050474ec0f102551aee0d2812c896312c4796849c86370c6c17f86bb06853a6631f83349c0b114c2664dbd821e11fa5c7c3e90ab517ae2f584fa97130f6c24e48959c0a145241bc4f91f4520d611f8237006120ce0cb816c872f14bc29b82c2869f104c1a783968c9b1974326482f826e3ab2416cf4705be3e5240cc4a5098d1f568188781099111b6074846d0915083610684fc8f7f00043f747ad859a0b823d2c62f0c3e0b923c0c35b085e0f023aec1350266380a387d0ed09fd09663ae8259106d19b6166830f05c1096641882590a620964347882f0f0244f4296882c8c53042416b42db823e3ada12cc837106a0b6c29d858d0d9e16bc31482590fa918a641a882f05b61634363861d0d9e16bc34f853b0f4a3c8427e858305c20c343148343053e1572314c2db105e1634367869f0a763c8427e86c70c3a1e942c182e50c520ba438746298f4a047c40c42db906e18a441a805f0b0e20bc2c686c90d9e1b1c34f861d0f4a3c84336853d10660b6c17082cd0f7e0c7c7a684f58a4e141a16dc8350a7a20cc3d288190a5620d405980a300c2017c02e82c50f020aa47a08eb11b7a13d424282db0c5d19b6790882f00be3d7c27e850709b6149c4194629906a1f5441780a301660b24156805f1e860ab40308f8709f23e4a2a7c35b07810b1e01682c68233015408c44af8b2618a2244c5890ca5111e2cb858b060e3bb21d9c58922510aee15d82b701790bc62a784d51d3a2e24178845316ca0ecc2b38ba3074622521ccc03f00e50bc61788ba7085e14ec5d483990b190ece2a783b30972133a1d9cb650a9e111c74e8b89085e04c409684af0b4a12942598ba307462e3c1c9846b1e1e3b4c24481370cda193c1d944af8a9e3a62178c42f174e2ea45c4858d0d9e16bc2ad86c70cce1b2431a8587174612bc25284b30b422e3c8b3846b0912125432984f502a616ac18082f1169112be5d3842f1752163436785af0ac20a7c2a784af069217445aa44af8b4a111c74e81310f5a1eac25784551d020baa257cba3085e2ea45c484470b1a1b3c3278b65072612ba74ec42f088e11145b28b8917522e8c1c9858d0d9e193c257c3b300ce280a223cba91d3a111c5aa8ecd094a2e242598b8f08d612bc5d3842f0ba112be5c4845316ca2e8c25790509d9b153c2674e998b42133a2e8ca2b1405111e82c8e9d1146153c3d687ab088e3a645b284450ba20d12752d0af0b493a664518b89074e153c2238e9d0f5a1eac5d183931d3217441d183411faa15cc2854e998a9e12dc26745d186463a0406f85ce888f3a742e8844708a62e245b28ba307460e4c7d045d1975217445aa8e9d085e2e9c74c85609d3b153c26a4e99855a280a748c1ed09d13a1e0e78e808a9f3a1c5aa8ba90a9e2e9c2988a9f03561634369863f0c4e280a2a7cba91d0e2d545d181ab0b1a1b4c31f840b153e14d429b8b9d16e60a1c1ad836508f62e022a6c54d0a9d3a1e0e489489d030c8c19080bc9cbb073c1a34e5589661342728ce911c4604d47624125824a38da71ecfad090e3e8271ac30f065d034e069809a9c5307240c24e1d832e415a0b0c02902c20c02704cf371c6e087c7ad425f845a097a700c24d065d37be1b984809b9b37347b28e6504aa3c8a6e6cdcd049a096c72e4dcd9ca2094478e4d83814602cc1604d73851a091a640c0bb1901354e1688fae99e302dc83a4c8181520b0263fc1e9049131ee19d830098e70c248a940f5833e03d40944c6f8342415a319ce351caa3d62318cc611d0e42946f7454994b208246994317862e15243198630824703a40914c6198b237d409c8ea498b304cc09a8e008ff30c2c3fc4c499c463df41108f469887113c86f45bf9e2a38dc7c88edd0b7e3d6a0b1c1631886464c2514c43893a) (ReplayFast.packedGroup 6 0x106e3e587db0b1a1b2432e806100b60f141ad82870fae0dec3e790310fa107663a881d90166155c05182c90836017c02d863283b31fa43e8858d0d8e199c364865d08361f2c0ec84b30fa6122c3e7847d05d61f2c20d87e90fa21634364865d0d8e199c0ec84b30fa6122c08787ce891711ac030805d00b644bc818848b01ee0d6c1e084cb0296316438141d9883609643f487d10b1a1b4434485e70f9a1b2432e87cb00ba016c31187cf03b211948978e171d25106e3f487db094a163436486c70cba187440f853d0fc2106c12c853b0f3a169418687d100c201742a18703023e0b9c357c4f91da5150e3e887cb0dae1f342a187cf0e4e149c3eb454388fa0514267441b903e14f43f0854308361634364865d0c821abc09887d1095a14a42c686d10d121bac02887cd203e10e406685d68d5f12943e884a70fa6076424e83d507961f34357835b0902044c39441d98fa202c426080a303b21c0c02e805b0f9e3184877481f8fa23b7c2c686cf0b5e12947eb881f04b13f5e2ab80b3016a15542528e03094e1f341ea87d29dbf1f44030805d1dbd207e2c686cf0b5e207c2ad4edf9fae121c76f511d8446385288bc10f08f9443e0b290d2a10b162470750658976127a7c7c30912693e0e02d8f829f170c244914435886a2f0c21c8bd2886b10d421e8be49f0701740a645158a7a14542ad46cd8eda0e34127408381061b3212fc61704bd3c7e2938fc69dcb3f2c7ea83a91fb935ee75f8f871f063e3c7c58f8d1dca0fa478f4d0d9b3635ec69e917f1a19413e1e69064a0370a9c1568b349daf16242c58d3e9c9f03140678e4e8c930ab415589008833016420c864898a711ac6294ecb9f6215647be4e439756324c1878c2c9c8339047658e4307de3b5a7dac4d5033a13323dcc4db0a7a1ee233ed0610781170e2ca8e0e813f121c04f426784ce170c33e4461814a02e4230451587d214523c4c58d0f1245ca41bc05500ae3ada328cfb5106e3d22220c411088106960d28199068a33c21a7c0e508c109ae1358651069d3a1e1a18e8706910fd61b283f50e893efe17c91331ebd3cce2c4901a8c4b0c3c31282f881b7036c8444eed89b6447a744c91b055a275a05fc0bf228d38b63e281d1099d0be618782f892ff3a243ae8ea68e733bb4240465590d2258c0d8897e88273ccc25143d1894e10e432a40118046004200fc4e1003d09ae20983d084cf103484240d784ce035a0cfc26b209d00ae05f802a813305f404c40d582ee03520bac19f02e9100e06c840282f3162c2c741638b161ce2008c01102c505a62c98178824712f40b4409f813e048a715ce2b1c5a3efa09fc4d7027d443684984e88c730d9431c432d865a1fb2152c2a50a861572733c42f0ac117de26b87270bee1d12262c30f21e511b608f8e66827f3f4481840f988ca163474986c90d8e1b4432e86670d1243bc818848b08da131401c8187026603e406785d3027d3f9e1e48fe7078d43ce166904290af162c42b50d1a1e6434224ac467104e1254884c0f72391400e1ad9002a1f7135c88f4fd18bee138a716ce2d1fa143e63e2845d099943b610d82fea1c302f425d849ca1bf16242c58ca88c0f01f430350dd8412433608f82e49deb086c10c829b05fd384e77a8eb3026e384a865c2ad1efd36a608f8da8a19304240a850b78b2e0b343174fc58d661a4488f4f5da06e0d1a2c2c4d70b09247e7ae8921060e247a7aec30b0612253a799c16d02e6068c24e4ecb9c823b2a207c40f1e66292a7abc0130046045a79cc027070a14cc1c44f33a246103c1af8a3c881f103c8914f1185d20b4a779cbcb03622eb21eec41d07b90ca603f83289dd708b48b94ee98d7e15ec2714d0586ca3412350c6190d42447a6ffc0f302dd37f60228f1081ab03cc0cb816e81330354022809899fb02ec149828d21f91f1e3e3911719f937ee6fd8dfd1bfe087c7794dfd844608746fe4dfb9dd637ec1108ee89df714c47e24ef1804600441014e3b808201da701c4390ab520ae4158ef11e72130c799482b9056380c10f8efb09863d72701ce03098638ea415c82b1ead394e0888e52a12f16341569096a16b15ec7fe4e1781ee385a733c58d027617843684e5f809601040a6406780ce3892729c1fd05ad094659a8b2108722bb2126c2511cce394c1268e5e9c5b38ac1d78e2c8cab0f3432a8f80a027039480950b39e623c0a858c53d0ab511fe1bd847ea15f3d6c16f8edc9d230d6c748472788ca1c9a856c30b0911040e00881032309429608a90b505ad427e29485370061419e0cb82d501e6432a28bc53d09b6145a082c05b02093c7e248906684a309447b382551e49094612d82511e3d42461a9839e9e1f0a3478745cd88220a2c2e65085875242122dac3070b693c3e13282c4885b10b41d24521834a04ba220c559088110a602d80dd017901b6065806c800b0a642148521000a0f7c013853104890346068828904420eb400143f787ee3c3a7e2c52f0ec538ae8488e2b075a3f12848c3a9075638c2836c59320d9421e0258116a0f7088c79b507589ae13fa836c5950b2e302a14ec42d053a009c1d24407880e3662835c04f07153ca67948f49043e389282fc30503420bfa82cc1bd09a539660de84ce9bdb399c72c8deca0a34144432505588ce43242495051922206c44824e8b9d1e37c41108e8a8733))) (q (q (ReplayFast.packedGroup 6 0x14f48cb409380c2016c04940ff86160c3c7008fea818b018402f805d0d5e3ad2035c05f00b6088c10e8e148057000403587fd000201ac0158d83018a1634364865d015a0b5c07b810f0cde43bc3f740c580d600ac000879f0b1a1b3c30180c5053e00043aa81ed1fca1fda062c00100d61d5402f805b1c1100ae000806b0eaa00ac3cf81d9018a17e418582a70196076402f805d0b1a3d1476086d305be2332065c52d0a110316298802a815b07fc28440518a7a440a015c05100d600043fd879f03b204c405980a300be016c3aa82c90b1a0ab436486cf0da6184430185af0c7e02b4015850b056502b600087fb0eaa018402f805b003600341c4850d1f0a3e247a28e210bae103410485da80a301ac00087fb0f3e04c40ec80b30146018402f805b00a21fd43aa850d05920ab41598f891e8a38842eb81ed081a0824065834d22210146035800100a21fea045c5950d7d0146000806b0f3e04c43aa858d021e1b2436786d30c22180c2d7863f05ae00ae0ec82ad00021bb402881ed03fe08a42fc830b04c6465c7f687f9018a00ac18885bb0b9901ae0e381d7015a112c0f681db058e161c16881ff00d611fc0ec87591026046c84b406b814602cc160813100020764030805f00ba016c00683770a0611fc400809b0eb21de46f68e8b06160a9c019808b01fe17542de806b1be6369c70882df200d0b1e0ed80ad07ce140c2d8881483b7112c0f680ad0262071c05980a30036003400c820305a21bcc3b58815108e4394241835b0a620b2443081db1d1a13a434b868f0c0a1ac4114856101960b1a379c00d0032112c10185310896071c16881ed026202cc05182c90de64394241835b0e3a4444422471d86b6076400d800d2222200c3af858d055a1b3c2eb8e8d0c0610ec16382288de7003400c844b0406092c05687768b63018402d87988a9f141c159444b8c5202b488b8730841f129c2f340ad841e18a4056420f815a083c81a80ad0212083c225846f00c2017402d800d003209642c686d10d1216c410183770a9d16c6298820e8a9f052c0d584c9085e106a107c44b03b2083c05681310002016c2c686c90a9e1d9c153879103fe21147ed8809012a141c3f5454f83b20aac156874b03fe1d7c7ed85370ead112e107844b03b513de22f87688897083c0ec876b054e14c43cb420f815a075c22580b30146083c27b444b889602b4412846f0a9e06ac0e182590b1a1b4434484c9085e14bc20d454f8212017402d814a8897112c05681d70166028c16484f782120764030805f00ba016c0a581ab038609647c38f431d7e121c16f84c70b620cd2225c825015a208c40e858d0d9e16bc225881b1cce018402d83c7078213bc314444b80c2016c14387810bad02b6399844b03ae163436484650a9e02b42c5916d00c2017c02e8f871e86374475f82dd0c5e13dc39d454f83b202b438e82ad0e85112e05683e783ae21540ed80b30146017c3b582c9145d076e43081d9055a1daa056c3e710aa076c1f3806100b61634364865d015a140c41d880508960f041ad87b50a4a212a056c06100b602b480183c4815b02c4051806100ba016c056814a87cf076c030805b0e5a0ddc22587470e6a153c14341db87ce11bc030805d00b6106c22981db029603dc37983c506b645943a346f38a061d1c31c87348837018402d83c70a061da20ebc72303ae016c02e81c320a5075e0eb805d00b6052c07b841b0f42016c02e810f0295106e3d190ef0cc61b442c687b283af1e8c0e38145035609643d9806100b6163436486d10cba1a2423e87d50f41071e0e3877503ae1c2420d91810de5106e0e381d70e32106c3ba870906b60dec388879d850e1c4a381c11305a90be618382f883af1e7405880a303ae1c0a3cec05b00ba053c0e18f83021e1cc43bac1c70eea1e7438c47bb89ae44fa3cec2d502121d1a3bac1c70f3a1dd4386479d9f0603dc377908f0e651dd62c684650d92197423a80f705a91d464168ec4838f1ca40e38825038e116c328c11f0f65071e05880a3026207443a8817701ee06ac0ec80b30ca216340e386d10da60b4c18083050bc218fc186826d218604ec19a8525023e45c20e3c58d0da2178409d811f038e1eea328c75101ee19443ba477783da20443bc8fa703fe203a3bac7a30dde1e823a8c05d00b63942328c1310162028c02e805b0e5207440898e508837106c328472980ba016c859465180ba016c328470380ba016c0a7441b88360d6c74280b101461ca40e891810e0619ba394c5430cde3a14381c0010b1a1b2432e82d50fe61fba0ebc1d70dd704247c14543821e3e0a20dc00100ba016c2a187f5083619460a790b30e09106e74280010f3e07640d5805d00be106c2c68ec51e8e1b4c16f8e9888370a7c000875508360a9c0ff87768a87000427085430cde1fbc3cf845b023e411438246339f2a017c16f8f468a87006c006846f07123e7220dc05f00b62c320ecc7db0fd2106c2a185070fca1d4405980a305920764030805f00b6213c0ff877505523ddc79f84f92205150e20d81d90166028c02f805b0ea20b24510448b80be016c427441b8fb6106c0ec82d2883707b43e5841b0a061f5c7d387e88837076420d806100be194220dc79d03b2017c3a8856301d907663f487510f9607643f287db0b1a1b24347841b0a061f5c89e85310ee9) (ReplayFast.packedGroup 6 0x2f3c59c8557013615fc2bd858d0d9e1b1c368869f0c3a1a245048209223e0b841458edb03120c5a051c5970b262f442948597086a130422c8de28137165c5ea85970b262f4429285970b2a2f2404d80b1178e028c282849d093e37a41ce90a91bc2121c6d940b18b2e164c2938bd0814716542cb8bc9094a12cc7498bca813716342cb859317a2149c5e68529178615ec2cc86c90d1e0ecc3a281ed10522f12049c5970b262f445ea80930a4a14ac5e98aa510a6102a049c597141206ac2ca859717920cac04988a700563bca049c0930212165c049818501122f542c98bd10e7a185c293852b179a056c55240938b2e2542035c8190a95018670e8184806b00d412a81e1011a09bc117405f890e099a02ec00102221b7202dc4db0cd100ae25984ce804315f4897401988ca215a006c2e9004100060008a63001a00043b58019005601ac04982e90df2163436486d10cba1a2412c842f00c2016c1e2835b00ba017c3ac405d80ba016c23c84c903563182049c00100321dac006806b04b210bc05880a300c2017402d80930df20f148598e511e620d6c0e980f7022606d43ac4093885e150c3ac806100ba016c1e2814d029e0d6c07b81ab036901ae12c842f00ba016c1dc806b01261be40a781ab0fd9024e12c805d00b63cc43f6406b88f600ac2c686d10d121b2432e825905d21be402e805b0eb21d6c3a684c921de04e46fa400d80021dac00c842f001a114c0eb87670b1a1b3c2d7855b0ec21d340624069879a1f0200cc001001a0064030805b078201a43ac835b0daa1d6a034c35b00bf0dec3af858d0d921a3c8938760803300043b5400d94c600060068e8500be0034000879f000200643f7405f80d20034015805d00b6017c035858d0cde1b24232865d08ea03dc174814c80d700343df406980be411c015405f801a1c1200cc05d023e3b141bb81c6802f119485b400d802e11ec0068019002e150c04980b10146017402d835b00be42cc7938e5080bf1c443ce8718803314b400688390166028c02f805b058a122c2768a20801b005c04980b50146018402d800d00320dec326827a8037047c72040198032141c006c00d0032005c28185310a4a20a404d400d802e00341688482801b006400b837b001a141a00cc017012602d4051806100be016c1e283c706f60dd422f800d0ae20aca006c00d003214c410140178146024c058801b002e074c01582e90126028c05a805f00b6003400c80690242288427682030a6201aa090c0b3014609c40ec82c480d3024c051802b016a017c02d848b1e5201a429a82bd00d714dc27b40698166028c09040178126006c12c80b50146018402e805b002e003403481170c621c64384870d0daa0d6c1e283c1085e15b422f84630a6e0d32034c02b00ba016c174814e8037006c034806b05821eca035c0690056006c0e0833f0e32209432881c680d300ac00d81ab0126096405a80b3014601ac19d81d91d2612942d2855500d2149c27b406b84b206ac030805f00ba3a4c7d08f471d8a121c719401b8056006c17486ea803702cc051806100b6006c006806b0e321c242c686c904c60a7c16285710a5a14bc2b79018853f14d429b87111fb61c1a131c02b10b21c042cb915306121bf429a85370e2218e4383406b8e52098c1bb806a84c7017402d87b30dfe1e843d18c610ddd090e292803083b70b34103831305c1024e0ed85310125026e3a3871f0e6a195c39f409383b6114c05980a300c2016c00680190a5e1494296809b048a080c049856f07820d6c6e687970f0a1ed43c641db84861c8c01581c900ba016c13181db21661bfa131c02b04861ecc39181c9058e0f9c13182d104ea38a2131c2430f5e1ecc39182c7005607241f3805f00b6098c14f854e84c714ac13187aa87cf1ebc3d3802b0166028c02f805d00b6003400c82c50ee2080c1a482a903e237ec7558e0705d204dc37f42c78f5e14d429387710f560aa4131c0510f51090e015826305d20b1c206802b016a02cc051801b00321c5c38c858d0d9e1b1c34f861d083612cc225853b0e2645ac38a83e721fa14ac1628243068e409c0e4861a87cf00ac186831f07cd112e2c686cf0d3e1c4c8b5911f0e2a135c29387108837017c42f8f58881b12940eb87190e1a163436786c70d3e1874206853b0e26217c88f85010b06121c172440d80561694186831f0e260f9e30c8700869b1c5c05980a300c2017c02e82c50dfa0aa442f8ae28593045c16b42c785920d34131806100b60ddc03584cb078e0f041ad84eb104a206c2c68ffb058d01ae02f805d00b618c41688dfb1e5a01ac41743778056017402d833f06723d8431882d11ec637d416f8e268593098c015805f00ba016c164434d869a098a0e3c05d00b6071c6fa434d80563f3c02f805d00b61ccc164c11f1bea3ad40e38f63067e0b44318426384c6076c02f885f1e8d0b06015805f00ba016c6248ec5067a18ca131c2c103b600ac05980a300c2017c02e805b002e003472890b304c6072408b858d0d921a3c164837b0a6a0f1416284ed109d0b2640d82c706b611ea163c76d22962084295877c8583076c38c882504c7047c22d422386c6135c7e886e883b700ac02e805b039a053a0ecc52f0a5a106c2b6876483af00ac058805b039a0ba42e741c780be01747a08ebe805700ac17581c68237)) (q (ReplayFast.packedGroup 6 0x4839445b80024272225c001214510d600090808837000481b440d8002401205ec00101790f9e0008ff28053000401443d5894a433a18bc4d707e90c4e352869a84cf095c1898c370a5e099a189c257016a14bc1898377062e0c4a1bbc5310a4a007a189ccd504ae024c298910715ad095e12b8cb10126454c12b8cb1186232bc1858ad10a5632b451a82ad00a232aa160c50d03aa195478a425f900e3dca12bc2571312437c12b825f0126213435f82638a6e0ee212fc25f04ae0cdc160898084af097c12b909f0169095e131833704ae18e464b425784ce095c232863906250cde22c838306ed095e05a90df0126213435f830b0c72163464d8acf0d92434c86d910f02a642f412b4263816a335461b8cc904c6427c64e426399a610e45158a3c84bf437c12f8263066e14a4049853707721afc4268cdd19b62b6c0b48cd8877340e44b1439d89660f5219bc26304be0c5e4c482c18c7225da131c25f016a09bc13141b9800206e2137c5370a52007a131c0b5217e097c1318cb31866325c1b281c71972437c2958cb705822b4a131c25f04de11941c1850504c6328c189c5dd194109be29583830a0a09ba160c30b0b8509be0498263194630bc8838ace84c70d947e5425f99aa30dc4c090df04be32740498537109a450456b425f816a334c86f8093109a1a9c35f830b15ae14ac668825f033632fa12fc3cd0502333a05ac0b50a5e02d4131825f06260c2419b425f816a149413190df0582097c18b8093045e32ec66d826f16ce119426c8663059a1ae218bc09306122b3c56c8ad306ca13642328a91059a058a160c09319aa14c46398ad684f70c1c4b1425f8a6202d212ec4d70b8d05c60b884a0816b098c12f80b504ba2d9c16682c11962024c65d84651c8a336212ec0b504be098c86f822f04f60c242c686c90a6e0c5c2948ad909b242dc2328ad283af12cc26640b584be098c05a8caf192a32c4049915303ae32b42c684d90f6a1b2436786a50b5e145465540b5870602d422c825d06ef328c66e80b3199a10e46da425d84be098c86f822f061218e4567852b194209742328c96816b02d4163c4b3096243e2137cca30e4e32ea133c267185d097e13190df04de3354049825f0b1d0a7e08490f484df098c64e8cd519a60a7c664809322a6163436785af1c0609bc668853d199d0a7e86f8263058e30dc05a84b31f9e2602131cbd5179a0a7c5e68bd5178a18e45e140b5816a098c5e2827b062708bc658427b861214dc5684263816a098c189827b198e0b0423390df01262d9c16683770a52336a1bbc4d90b810b06184853715b509ee86f827b05810d3625b85e484f702d41318313061209ec29b8ad484f702d4233830921be14a418b853715b2136413d43178a6e2a42189cbd5053f14a45e88537154a195c5044263816a2f3466a825f045d055601c815484bf0c2429b8ad683b344f40f882a704be1a5a05ad0df04c602d414f831303b20c5c18943378a622b4218bd0df062e0cdc2358ca4866f2d741668cab09ae437c04985f10d2643c451a853103e22b4218bc09306ca119c31c8cd916ce135c16686468627437c65f8ca90a4a3344667846719aa136c13d8b6285eb13641e6846706ca413c39381630cc20bd474142e1879a1b32163ccd5060e0b06049858e853f2f345ea8bc506ca2f248c48bc482af119485540b5816a437c0ab8c9919462f0c6508c95193a119c12ec4d904b909ee85b8830830f0b345194157816a061c6538cad19620f3413d8caa82ab05540ab85a884f71f046574187816a061a0e3c46715d5061e0c38365038e331c1438cc0838f119c0e38aeb19ad071e1b2827a830f32fc6688cd519a601a466740b5a1be098c0e380b51962075c117414d826603040c3906e816b053405a863919b109ee3de9126816b0d9489386930d9e1ef405a426f861214ac56b4267987a3bdc61c41c7979a071c5e242639932328c5e18c95193a327c23384d704bb163436490b716b5096621784a50bc908be049915283b3329c6638ef71981075e184852b15a10536295814c838f2f5477b8bce836b0c1c842414d81262f3456b8c7319a902c61b28e0e8137090417f40938b2602c466b85930162336c0498cad013630ec2be8b650b1a1b24367865d0c0611d407b814d19a20b5c86c81ed15b21a0451f414d81ee04868498fa6818b1af401040b39962097466a40a380022e24014409388fa028c04d8093021e02cc259819b024638b2059c0a3012642fc087809b03aa19546db40a38b2a164c66180b3014502d62c68cc68167155c2ca80b3197a026c61a85931986331c2c686cf0b5e14ac56a8fed0a521f1a059c5950b26330c2958ad5013630d4663859901660aac2c685d70da610bc31f833703561352059c5950b26330c051c5251989026e000809b014612cc2ca8593198612dc25c8093063e0c0c7e18b61198208fc10d80bd039e0d1c81b8a390a1608246e240a38b2a028c6638593198632f404d84a508c614a429287c68147028c058c5251bce149c28240a38002026c25e84bb094a024c18f83030b26332c66d8e9303560d1c81b850b1bcd026e049831f0b4a4454813908305fe086c6f28ddd1b82377c6d8848705be2d7a002c31f0b4a0bfc24e8e4d0a5e0012049c09b035616542cb8bc9012600ac5e540938b2e164c04980a317aa) (ReplayFast.packedGroup 6 0x1da40ab863912cd055e270830b12520e440ab89268ed325943b3c30b12491d964b8830b12611d8e5f9830718b51d865fa830718b91d7e183895c8eb7265431c89a2884f16c41ef80b921ce109a1c5c04d07151d6683691528e871d0c23d47579d22460215fc1ed05a20afa3aac46b216d0c66193832506311d36690811f11b11d2e6298c508e8f165c2c9895c8e870db439fc10708f91cf68d983be8e7727d418489d88e7321f44fa8a112336283a35cc6b912051cd652b919b14a903ce0e48e2901e60602399c46702c5066e68e85910336353a1eacdab03560f54263473192b20c24496472d91320c24457472391e61c8c643472988ca42dc36446e980621ba2391c1b1098e04ec252811f219e34744138d4e8e3f00c42d1471d92be0c24499471983f60f6a0afc0a502bd1c5e0e1877f1c5205fc841814b0a6a00f238ac8bd007631aa389c0250255148601283de81e3053c078852082a33a941a340f182a203c40a7415d86020bfc0ae883501791c4626d80168e1b136c4e2416785fe0c0411b81670179160e0fe810d05ad06de0528323036e3bec0d185828b87170c185830715651bb637691528d5f136c1e6857e8b8f165c2c98a188b471abc2e341978b46065a384c5cd12d91c1e497830912b51c16497830b12dd0b260138025002a080c16441a18342439c16a470186122eda37fc36502c51bf602e82d4896b12d41858307151912d659b8309151d06fe0df84b48df30b4c86182fe8de70b4c16a8ef1210d15fe166857e8ddb165c2c98c2287030e041b980288dd70b5c169810f05d506f60de814a8dd31ba4183830b156d1ba65658309177d1b76550830916951b362cb859318511ae618489008d5f0c1c1858ab08cdf08b46e346698b2e164c55a4655807a0612328c49908e918ce023804b0309186e2cb8593177917f684589f08bf30c343fc445b868a133c22d84d48be302dc05282c48bb7029c05d845e8bab446c81f845e896b12d426845cd861624b22e3cac506122ee22e1cac706122eea2dec027002a080a244c5970911109e24f84270b61057e0db815f0ec516c620980f30945163e40583c28a2304740414107822a041a1bbc3e706ee02f20b9c0f302e5072e2cb81ca8a070aec1a34107820e00a2244c59318390fce0798116877338dc704907b042a3e42181cecb1f510b0622784d483970c2424440b58a220fca049c1c91c96140c7e740838106072c4c440838772020c11780b501260b0418182531246260c48381f11f4d0ee6041822f016a024c1dc83038a5e0c7c1818005204e163c0f5906902de37fc39c458f863e12e479a85838b4a15941a34093810602d4049904d12a214c47c591528aff08b434e43b98582090c4c042c18a62020a13dc4b91cb108be04185310126072c4c483b922a5020e11780b5208e020c0e5898684c70c7c1808fc3000a09a4136834701aa0b5a041c1cb04c62624117858d0d921a3c352827b1f8608ac4c19173130a08ec041890684f7072c4c4893b10d21634363861d12a20b340e58983120e0824172811f12f5098e0e58980845f08bc05a810f05ae07b40e5898913023e9c4c1422f83960b040e5822f1302024c4c4897b0b1a1b2431a86a522a60ee4131852b12ee0b1c4c2897d079a42e42359010845f072c4c481cb045e410413d8bac8ad7029c807455b833204b202fcfa31ce23ecc7d58ec700be3e7a2a7c0a9017207422a6c54d0a9e0fac1f48e688a9f3e641f78e6a8a9b39b47d283ed1f3502ae05584c8889712e421ac5550b4901860308182866f14543b640498216070c0c284d500921202198c1652076419429585fc857f020427442b9861e06c419890f284af08b42da41cba09a02d20dcc0b90aa9065e25c81eb1cba12c205ac0b504ae06e40cb80b504ae0ae40dcc257016a06ec0dc8ca50372230c05a8257063e14341808b5d023e03d476e41b9816a095c0e58337032f06e418f8fc3060206ec15f80b70352065c2a590c708690afe18f83011f860c0c22582bf057a106c25882670a0b12ec2d2444b868e14940e980a70a6210d6861824507b73d5c16b4337816a095c15c81ca83d70afc0f542b9800a06e418f83010a62099c0df84b9068e134c2b585a484cf05bc6ff8ef105ad06e60dc82538a4a3f8a0dcc31f060607241a382b9037107ae20d84b104a5072e05a8257037607ac05a82570396427c18f8fc3060203d4286821b0a9d072e13380b504ae06ee18f83031f860c041748f1121063c6c8ba82d504ca397c0f4828d0376072c08080d5005209141ed850484cf07ac19b8267016a095c18f8fc3060203d4286821b1f7618e476e844b1eb5099e05a8257063e0c0407a826686ef073c26a41b99f9e06e425c843483d702d412b831f001a3f0c18080f506ee153429b852903d614342a7cf5b1f763b7416f893a800b12cc002454d84ae02d418f800d060203d41338fc30706143410d8fcb1eb63eec76e836508970b7c5ad437783923f3c42c84d5051a112a133ccb516c6231c08f850d1db9095e05a825704ce32a41bb89788107260c89e892280030004041454380023a1a282c00121c1140e00090d08a0300047ae44f780023f4a15dc001057513260008e808637000418d44b1800215320b0c00102c112860008af287fb00041fe426180020982245c00122310c6600083188907))))) (q (q (q (ReplayFast.packedGroup 6 0x81613682fe835b14dc175802d0b1a14c438180a10da618fc3678603062229ec420883f1a1634ec4218d9b055a28ac16982d5035a10ec21881ed03f203dc02e9097045244bc1a58205040e018c23485a886231634364868f05d60c4416982d503da03dc2728581225d0c46016858d0d9203ec05086cf0c060bac6a382d3055a07b47f28d4081f729747ed8a4e814300b417580a1159203ec16182eb005a28b42508c8e81f714b407d8c84814300b417580a110723212050c02d0b1a1b2434782eb0142316c7ed819b8a6e312a07dc58d0d921a3c0508c5b1fb614bc62540a18eae289a016c02d014203ec0cd8545201503ee050802d05d603ec0cd42b185a60bfc0f6833281f70ac407d8593220e0b0c3e88aa081f714b42c98703220e16343648a950a5e03ea158c593220e27620cdc0a1005a0bac4fb8a8f03362d5c16184a0833727dc54786570a5a2d4a050c2eb10720bac016819b014225120cdc2eb1072066c01682b10a621ebc5cf82ad00a22e6a158c2eb140213647fe81ed05ae289c29b80f713fa0fd44fd419b805a0bac0cd883916a5066e26c82eb1ffa07b416b8a2701ee2d441fa875a805b00b40cd82b106220cd43e982c305d6192416984ed1efd0cd6188802d066914fe1bd847a866b1634367869f120a45ac4b74311805a0ac43e98fef201500b60cd82b105d600b419a87130a6a0b0c3e8858d0da618fc36785af0df619bc37b887b00620c2c20582ab232e3fb4260832f019e150429f83110bd11c4e19a802d05620bac43f87d30586223c250c2a91ef90cd6016819b0562164c17588bd1072441c44f402d85620bac38984a10fa60b0c3e8802c835b0c440d68334805b0ac43e982c30e2612840cd858d0d9e16bc175802d0a163dfc15589ed13be14cc858843713c100b61d3819b0e2612843e982b105860bac0164715823e2792016c02d05561c52016c9e5005a27b238acf7f09da4742250c2b10e261f4c38a82c303360bac25082a71ef912863c98b09165a128408f8209004e009410b812b1d651c562c9910713e11c4e0cd82b10b1a1b3c34f82eb0fa60b0c38a875322d61c4a3eac2a91efd1c4e63387dd158e047c25082a90e263af23a9c19b05d61d4c250802505d604ac01d8a228e2b0bac3f384a1004a0bac09587148fa714d40cd47d1855a3df23e7c1fb23a11f264ee8c73140d1f1e374900a8f4f142c7d7479da302457c1b984a083371ebc0cd82b1072b1634367869f04172724489916b1389066e3ce819b20161ea41ca858d0d9e1a7c1838a1522d6306a0cdc2eb05aa03dc3ce88930f52082c2c686cf0d3e1b2432e87a722d634e4877819a8f4f296c8778a648f3b224c3d482b10b1a1b2432e82eb1a7a0b5407b90ef1ac51bf6442863911050e56158858d0d9e1a7c3d782dd990e1f24514420b85d6082c0ea87af0f39082e158858d0d9e1a7c364868f04160b743d488f322d623ba16ec7a71111082e37e858d0d921a3c16e87a704150b7615888930f8e1bf43d485370b1a1b3c34f859305d60b74156916b072a34222f0cce1087234c216ec58d0da21a242f086c90cba36348a98307183e0b7416a47cd97ae10e45f64761860e1d8431c8be48f8f1bf415885930f9a00c43e347cd8b1a1b4434487a914fa29cc0d8901f0a6e292a3e5ca0d0c72282a3e4d16b19050ac629682b08f8f454c3dfc3070616276a3dec2cd21b919be43e866f10f50ac63d782b10a621c248054711a0b643b2158c7af0b260bac37e85310562168c80542b18e061634364865d23a20b5481580f702ca441c57a8827161d082e2c686d30c7e1b2430580310e3e082c1588ab1142a216c60846fd8f5e1634364865d05d6161c37e870318ae1ef45dc8c650e22320a3dec70318ae474416a902b01ee05944138c708dfb1ebc17587d923a207e437e802511723194095803a8f67247c8a947af85d602823d5c5930f5618e41d591528f57164c3bb91528f531634364868f0f4f44dc3d1c1ed23a11e863c28f048f3f2a544138a968f132e3c3da475b8a6e2d3a391c0310c3618263b891528b771d6c4e345b9983a18e45f144ff9af218e467d44fd88ce42da27dc71f22a50eae183830b154d0e6655d8309175d0e562eb80510872362216ec0f70e450ac6337830f0f922c62106c53d1c05082e44c808f115d06661cc83ab1c4904e62328138827b047c03940fb95363f6c549406da20e454c1838aaa80af0c2c493402d823e1634363861d098a1b442f086cf0b5e1a7c26d820d072a046c3c4853d00a242c427e82b100ae082c07d9099035a1824236813d0b7600b4036413989b628cc1c984ff05ba16e2039cedd025a3ac403981991d3e38dc09c8f1484d709ac27d454788ca28ca2a2c30b12390cde26d8336872b136c2a2839509f5083626d854704191e763c28f028f3314ec1868a248f2f25cc0d889c082cf114c7da401d803a059a15cc307057102ae18f80aa8f230c1c7df4011804a0042194c5871dad04162c48ee880b30164194404380860412220c27f08810c6e042831a8b0b16242c2478d80263ce2001c2890005128625082d28f0b25b443981b113790ea67cf8fa307523eaa3c0c9530612249a3bece9d05a91de6498830912b91dde3bb8abd06122ec23bbc30b060e2aa23bac9670aef11942bb47718ed62b241848bbc8ed70c2c1838ab482af) (q (ReplayFast.packedGroup 6 0xb4085848106b6066c0038211005a042c2c686cb0d92454c082818a84231634364868f05ba44346cd418b89120cc48d741058d1e04141ad9100819b10e4701901f0bce158476d827f031603320cdc007005a31a40cd8c7d053e14d40038c4b190a413431c8c5a8337001c2988c8f0fc61f7c01681310b1a1b3c36885af0d12066c80f84390bce380c0c58561095609fc0664191805a056608490d881d70c3c789866c8073119c413821122fe0f34249803901d606440ac429f83860a7a0abc1c302120614188817e80db043c86c400782ae01b4003832d0b26454c7f7864900a21c12196c52d02ae01b40d6832d000d055e29a853700da1634364853102ae0e542bb86391319055e03681ad0b1a1b3c2d786c90d4a26944cf898b09b21ed428a89a080db0cbc2998157005a070c084832f0a5e43d400381ad06ce1634364859300da454c3bb85770b450d9e00f858d0d9e1a7c2c9910713d62c9c8b58b22865f055c01681c3021205fc8418185065e00f40a5432f82ae00b4117c1c30212061413a91d082af001c0d68157045e0cbc29a859322a6001c2c686cf0d3e0c2c480852d0e0a45ac7f7432f8a6e0cb62c9832d0b1a1b242c990ad22a6015c2bb8928849f45ac4d0422f800e055c29b859322a600c42c686cf0d3e0c1c18587bf0a5e1ba48b58ab282af001c0ab822f0a6a164c127915285630bfc142d0c50b49093e185876712562404296824f126508be2c99153045e00c40ab8007060e0c2c1d587bf155e14b4374824f887228aa117c02d021243640abc1ad000e164c117824f065a055c8a9424f8b2600c43d584fa845f093c0038593045e14c48a98991137a0b744e4422f805a06b4127824b0b1a1b2434781310f6a444c1ad81ed05ae0b4c0a38285045e0ac4298850685631fac6fe83c8850b1dcc355898a849f0ac4805400b907a093c85c828500150ac61978007060e06b41588c1117be14c416e8c1e85630c1c298876105620d2e5f6863917b90ac6183858d0d920ac43e684390aee2f62197c02d23a242fc00381ed222604240d68531065e054c0c1819f06090cbe2c686c90c6a0cbc68682b1087233ac80b8cf6865f34c4680917f1ae10cb62e69152862300f437842e18bf20bfa16ec43905630cb42eb42078cf21d2a0d6d117005905960fc82d68273164c26c8646800f04e4003852d0b1a1b3c34f859322a614d47f7890522d61c1209cc007005a445c2c686c912d21dd44b640f584720286182905f1bfd001e003802d014202d60e18109030a05fc841814b21b214cc01e40a18b1a1b1c33386cf0d3e02d405080830ee6319409c8c828143001c01681c30b1a1b2405a86cf0d3e435c3bf802d209202842bb82dc816b00b48248c570b1a1b24347913703da18a2050c0f518c9001e050904d000e3154631900b0b1a1b2432e90ef01ee436401887011585001e2c99153000e1634367869f0b2614dc01885c30f9245ac29787c6800f164c8a980a1209a00b4084816521b200c405a90d900620e642c987c90b1a1b2432e903101f20d9c25284ad094e001c5da83091581001e2c686d10d121b24320802d0262127429683cb0f8e407c86091b1000d059629a80310eed028682680a10b1a1b242c38c5518c631e431c846509b2311485b8bb70a6e007a050d04d0b2602848a9858d0d9214dc018871f0eee15dc05acbb306122afa050c5930142454c826858d0da21a2436785af0d921974320802d0262161c0b28c5718ca1c7c62380f9206211941258367095a129c63883d50a622ee464390b7203e10e47018007016905962c686c90d1e03ee849913681eb31047ed8c5081430424016406786ca0b82016c02d00ce280c5aa88a30b1a1b4c31f80a1153e189c0d882f1172d02860168067129200b4033858d0d920bac169870303fe2e045ce8fdb0a6e2dca033c02d05d61634369863f00ce22ec44580a1113a0a9c3fc830d061e22c416987110df20bfc180828d01ea1d22050c02d00ce0bac2c686c90d1e0b4c0f681ff11e243c447b40678b1a1b4c31f802d0142019c3b280fb02ca0c3c4ae802d0b1a1b4c31f80a100ce1d9407d8165061a0bac0d682d30e220c0407a84ed1f2d06b617582d305aa0bfc025838e82cb0cbc48b82a7126103ee01680a112e1019e050858d0da618fc01680fb00ce245c298875f12ba0c3c19782ad13a5019e050802d05d60b4c0ff80670a6e16ea033c2eb005a028416981f903fe021429889170e86020c2868e3b00cd03ee016858d0d920bac16981ff190a07b434790f1191502862c686d30c7e00b417580a1035a03ec0b2876b040e14b41618335061e2ad41538dcb22a5081e3b5858d0da618fc296833282cb0bac0d6870301f602842c686d30c7e00b4169871105aa40ac29680f701ea0594161820706160ac419a82a70fe10ac652e859114dd081e57c8591162503fe4f780ff143103ee0d680a10b1a1b4c31f86c9005a0bac3818207062203ec1588333066a0c3c60e8ab503e20eca19ac7f922f20cba199c9ef150e28641558e348563007c16982d5205603dc0b285911af103ee175802d0b1a1b24369863f014206b429787030622081c30880fb14f62c9415387f9061a0c3c1588c1c81f7007c07d8fdb15d22f8c18787f8862334ec52e8af9003e1fe41878bf2840f1dac185801f164906b617588390359) (ReplayFast.packedGroup 6 0xb6401f864b00ea03741a4433383a602dc16241a5829e06942e740db81b644c2198c04d009e0b62197c33f1e421084267432d899a04742159090862313ac2864303810a1c6a17cc88d14d6281417c811f1da90be6535839315090bce07282f2803722345358a050036294a170c42b09990b763cd8e3b05b10ad605d80a920463922064c10705a900ee064803b13110a4e08f8a6a8423359447a819d823e2e82070cd25023e2e1201dc9d7007603843d3413d94a60f3453840e18a1604f438c8533042e0b1c070819d1eb601cc1088b8b1ad608245354211823e25320cec8e311f6233c4748393086e0d7c1d8413d8a16038409e80731366119408f9079174104f6471909511e9038646e8d25027a2e1201dc03b136621e44a6811f0a1601ca01dc03b04220a4c1a2902301c2074c05b819d08690a4e01d8323025a3b144d98989053e10f47d482932026107c71e429f91da047c5cc421186860d24190902305261554181403b91fe35bc3be803b1755032606482e90f0608442f680dd05b2043403a4289845a2bf2064c2e91bae164c33a81bb01923ea41448ccd1a6e36445cc8d5d1832365426d853d08ca0e4c16685ea8513275c21e8988819314cc22c40bf9f62388c7be8f471cde0a2406482b5017d0a4e1a78e5b069109fe26d853d0d4109ae149855484bf0c343bd911e845f23dc5d1811f1acd089e5c08a5d04123502108c2e9039a03c400641ad85d21e9a0c8c79b1c760b5a0c5c6030c4105e67648ec30ab23af2090c1e705a503167e28e0280db1f0428a853d04d5007e1f483ef1cf1001e003801f129200b600f800705e2001c00f802d16e614cc003801f0b1a1b240168b73173a14dc54f803103962d22016c007003e00b45d38b9716aa10e42e8402d800e007c016806d20922e02036c007003e163436480c50a6e2a7c0188b49039601b2062c007003e2dcc31c806d8a5a2e7200fc007003e06b403685350242164c0bc893e80db007c03680b5005900e62328d04803f402c01c806d000e00b400f8b530616251414f8a9a803f00e40368007005a007c29b8120803f0a7c00f84b48073164c8a981ad00da001c0168131018a2d4c5b883070b1a25145a286c903860424347865d0c6a36ac01c40c5835a001c3d4858d0f6a1b24347818b06ca24f2036d00b00da001c29b80c483172dfc89b87a3127d056e4a2857712810316062812080db402c036800702b614d4090415b80da001c0c880c480db01b400381ad01f504862a2893881f724f44a28639127d01b6805800700da031601884b480db00b4003806d060e042409880c5020a42fc07d4105967a2d1431c8b3a81f71634364868f0cba18d401c8b6916e215dc5b5403981f62dfc01c8b8c818b00b4003806d021212041ad85310b1a1b24347876d172a2dc416e8b9e80db2d3c5a9863920922d42003c0c50a66056c082806d000e04840c5858d0eca161c36586bf04220b0c2ca8227054e3742113c58d0da618fc5378a87005606ac20542118b1a1b4c31f8b31237e12cc4f78335055a0c343bd9102831714b4062415b800e25c40628533024300b4082806d02ad042e0f68224820b001c085806d020a1d948a981ad12621634367860302b603dc16b81ed0241056e01089a28243245c34089cc821704140038970820b01b400380310ee20314082858d0d9e1b4c301863f0a5a0ccc19a91d1061e07b455a86810dd9041603680070e4503fe21c8fec818b01b4003802d0216031407f8765020a454c8d79117164a163436786030d92048416b8d9703da1a0453d4105805a001c03680c501fe1d942c686c922a60ecc2ca81ed05ae0b4c0a2810503e200ac5374105805646fa07fc0c502161634369863f0d92182c0368007005a070c084818502fe054c17c80ff164a307416b8a7b033e0b8207fc10b0b1a1b24305802d021203140e1817f02a60be40c280890c2201b4003801f02b50316085806d000e00b40c589c7018a1d942c686d30c7e1b2430583b322a619a40f880fe818b1d942c686c90766041410881f1018a2972108c0c515f1062e085806d000e00c43b5818b033712248a9418b800e01b408580310ed6163436483b322a6165c33481f11431056e55a815b1431042e0038c8500da2b24016818b0eca042c62d8c6908ca19aa0c5c06d003e001c30d806d0c11042e0878481145a0d6c28c4105821e00c416b876503da44aa036c53700d903168a980c5076501b629a8007020a1634364802d00da042a090c0f70cba048469d90ef1ac104861d981ed05a60514015410b8d1e26544e389a306ca13a435e812080db1634364868f00da042c4e341218d1e1974271858108ed042e087910d06b636f2082c537005a08bc29a8105000e042c677858d0d92197487780f71a220484685410b83361634364865d020a001c0858d590e4e362a085c58d0da21a2436786030d92197431c8d6121de464407b8d970216454c1838c1d07aa0b5c53d84ff03da082485e825f0c1a089a085c48907aa46ba082c19b000e00b4082806d1a6a338c2968d47087228ac52e41058b1a1b4434486c90c6a1a3c003802d020a34d46718d211a76042408583d517e61d8c8aa410b9a563fa406983e922190416003802d021612041ad81051a160a1c6884105805a042c240835b0a621634364868f000e04148868d8a820b))) (q (q (ReplayFast.packedGroup 6 0x11442868e29030238dc78a82d1034602fc0fb86591c1100be05781f501ca02bc0658537005d039601184610196004c6e78405015e14dc041812d024a107c1a781f68197004c8c08023019607247e7863d0842117428680d901ca38dc7e58e291e9a3e4483d840e8197008c22c81f5015f1434011c013209a14b410a8022813b290451b8a3b01f228d2011c0cb0a5a008c298802f8b7a0692011c013019620a42968083024a14bc1d18fcb081e008c2ba828f1c11008e14e8e08802700bc82381910026049c168847d005d004e0179047024e1c8409581e10046004c181852f013a11f42968531020e02bc1a985110ae207da131c75d1bed0786009852d00460fa209bc77922261cc204ec52f0a5a383202dc88d05262812011c0cb0027016c13182bd0a160784131802f208e049c02d8083004604ac009853506fe027471b8edd03ee0cfc78a813710d10af60fd808284c700bc093825504c50a0e7dd90af0b7d098e02d81e10506098c2008e0c84c70784141840304c600bc02d9047004604ac29a837f05e607de73e8f911e6e38dc76e825b20f607da141c1e104c60c7408e4263862207820a8c4c902a1016e017812703c2016c12a826284fb116403a8fdd1192230421c88c484c700bc09383030e420e04041405b805e049c02d825585a211f202dc02f024e0c0c39f802f024e078412a831d023a085c8238721025609f41ad837108b23c5c19782b300b6098c813800504cd016e17c858d0d9e193c364868f00b614ac35c828309c615ec7b4428394f229f4525885d14c9016e367869f0d921a3c02d91270eda2a0202dca7914fa299402d8a7a84fb0784017812706e60c0c39f4255860614342778373020e0b5a0fac1f50105049e017904705ba049c1694201881208020efc2c506420d120d6ce411331049e093825503be00bc0f081ad0a5e22fa0efc127005e078412a81ad024e077c0f088bf0a1a1004196808284ab021400740bb848a092405380b701760c6a04bc09720b9077e0ef82d2840315345bb41f59f9638dc1d78fdc83bf077c297812703c214b445f41e188f600ba0efc02f0a1611ec18e867503f619341b984590192047439541ad83f60dcc064412785a614c40ff8674815b3be475a8f511ea63d6477184c3090e12446a640739d523abc12a8e3e807706b40c8402f805e06440d6802f807614941958073015a0f6c2858e3707723cdc01781271e2a1e9c19d833f1f763e4413e81f51ee2086c7ad81df05be156c76e41df83be27e450289fd13fe04d61b186d4824f02b428580731c6e0f6c1dc80bf05b201d443240bf81ee3a7476e8137110e2214377888c815b01cc788407583c238da039c50b00761e9c17482d10a4e07b40418e371d3e04d443988790cfe21b201dc07500e600ec3cd82d6807701cc03a83db0076049c05682d305ae205c63d8531017d02b6056812683ef276438a887a824f00ec03a807307b607dc09382011c1214bc1c1840f1f9508562978382840314b401d40bf81aa09140028392815b02fc039807507b60924056833f042e053c06d8dcd20420b5a0fbc21520fa0d1a0a7c14f1ed6382c1108f22829f3d0c88e8f1881b7036c4f784db13d9036e4f989e513b627644f185870e521632056c2d300eb01cc71d8073007601d405680bf01b60cfc0a785750a5a0b243098510829f00ec29680ad017e00ec0fb83a3024a020a06dc0ad1f5d02fe298803a815b01d4039803b015a036c296852f05920e0c05f839f05c2408a05fce2b010501d6039803b017e049c03a83470d7618c429882010a5a15d41648613029d080601d8073017e049c03a83470d7618c429883a310d204940fbc04f0a5a01f203ac12700ea00540278201034b020c1d0812480eb00ec15e81270a5a01d20a7c11d10d1049e065803a81b715b401d40bf807601cc1688fdf0a5a1bca03ac07d07d101ce1748faf05d201cc06d807480e70ba416982e905aa0ba4093834300e606ec0d04073809600ec09382e906860d2482d80ad00e64084624902b0b8e1ae405f9153148102fe17481310656212462485570ace02fa093c2e905aa00ec15e82e9029e049c0d2414f83ee19cc174814f067a1d4449d41f7807615cc15e804b00e60ba4424407389de01f201dc03b00e606420d6c2e906ce01d2039c2e9007601d41b3803b807606b40fb83db0a1638dc7d789d50772222c5018a6700e604dc09a846c83ef00ec0d6850b1c6e3ebc1688e9f026a21d20f0c1351d3d031e3bc875880fb22dc1c440538ce6416c1a1403b835a064401d81ad0a1638dc19583b109c21c6421584311e6e0b4c29a839500a609247b881f51f220cfc10a8f151c12220409b807280a70b4c71b8f37005e014c195839504923dc403e81f503c23e4419c833f042a3eec78a8e0903120a0c06381f70bfa17cc2eb84330b9110c621584f1076110ae1d8850b09e606b42858e3707aa3ebc1688e9f10d204d609a807287eb144c7f043e987aa020a1d8c03b035a142c04183e907aa0d6c169858d0d921a3c32e876d07610fa604183d5009e0e0c1c480270a6e080a1eace371f9604941d783a31fb9045e0128015022d0ec616b80f71d6211e47f88edc872b0b5c14b804d07e50e4e05380b703a50d9e17480da8683086c7ad43358a7a1572078c0f10689069607881a50681037635c915280eb) (ReplayFast.packedGroup 6 0x43c44e845158a521582262c329123e12ae35f865f08ef269c87789b2875341c423b41999f463e7c0cc83a887ab0f5456643958a7a0e5223cc91f09561b0c23c861d0989122648f8879081612243cb45138e9e3f9a24bc5150a2641c423a86610cb61a4c7ff85590ab60cc2197c30505fa0bfa170c589065d02ce17080b2875715ec1d54389923e138436189d51ffe0cc424b83888b23309c6018be7184217dc5fb45819ad635143938d148afb35948778d3e824f049c68c4575859a09722b6cc21061e2e822b3cd9d1b3e36641b991728ac332246ce8c21174240cc594437386e636722adc36509cd15665d08d9d1842023c59442238446020a2a6cc89191a313c63685f718bd088e4e889b3134e088c4e54545898639cc36143ab8b2a165c2be81f517b60eac5f541b992ea06e443c4541937226944cb8c4d139114861b284d70e65102e19e86d90816390a1ccc329073114462c5851111b913fe27f88a48a3f05dc7664519969a2e845518b93229e2ea227fc8b5059a13fa289c215170a34bc6a28d3f17ee144c30a82cd0c5a161228ac215159a2d646468c4f18be2f041038c771922162c3574513970a352457e808f17ed14462c58d2f1a92038467383cd1b59139e273910b09ae368227fc8cf11f6238c46e84fb89ae119437f42fd85fa167c29144f391fe233c47d88e311d223b447e846b094e1ee2275c2ff09cb098426843d595460f54590445786ca115a271c521106506e64a689b312c20ae44e1412d825a169405b81b8827706c409d82631d4d04ee0d88db9027506760ce8d64898b25344d984c512c10c5e6ce8d3f1afa366441390ff22e506ce4e88999062e269a09dc1b10ca6177c09d8f010366270a04cc0991bfa1352270c5970b2630aa261c30712c1122624484aa896b2bb45978afd062e2ca2255d1051269124e0ea85891aca1e1447a8da9174109468a1839504a1124661688ff19262eac6b782b91b290e66644839918bd122620581b108f101ee2cd86170c5a01ec55c8feb1545068e637905703461692243cc89191a313c18b8c5e8817166c36c863f08162ae41878aa288f322d418788a4819712f458f40039f26387c7c380cb1e86191400140d19cfe39946f58e7b1cee034472b446d87ba1342234c58d0d921974347911321e2359c68887271a81118683680ae88bf3ee42c6445d9a2635a43938d4288b31a64361445183aa1e842c6912b0d921a3c2d190f10b8510f62cb84098812307a21dd0a11d9910ce21987b2886f37643d944338b2e16544ab44318b2a165c0fa842b97d618e45ed441f822616c21fac4d707e9103e26b90b68637168c3bb8639063510265f2863917e9101638287690e123bdc02b44039f922a6a200c02f11310fd62c3846722c50f5655c88a105722c2a1dcc975036306c44e141d188a607421d8c297075a37fa16ec2dd12690eb605b824520bd0eae1b286c50e890e7e2c691530d921c248758704873332340588c4e872b0c2c8d543899a922bf45fb8b85011e317a1c2cc0f17ee17d460143679b3e441464442c9855616d2131c2c911fd00be01782631be10cf61b3833c865f1b043dd832e8703389c7de8f4b00063eda1bfc45509a907467da81d109a90dce610822d16510cc61988be686cf0c241858bc086c3352c00c8d6e86bf0c2c7fb434f8a3e0bfa1a6c22f15ee08b45f8433d95720c1c5664331989e2ddc576808f1a2d0cbe2e18f331b410a266a4828917ed0cb606f845e863b324c1838c2c86370eac1cc431183524162179cd371a9610e467342e185c234fc1af83631a1d0b861b0836319cd015e02b896685bb0c2c4ba42d989ae0af2164cbab023e35ba15ec5891d2d0a7626483e706990a4e89b90f11b4109f68388856846713a487883651a2504fe2db88e111f2236c09f88f2843f238c46e88f511f617dc467417d8b1a05f436485990b2a165c1d98c06842b16542cb8c0e83eb16542cb8c0683c344dc4ea41c19b4a31d46cf417d8b1a454c364868f02f906460d6854d023e33ca0bec73121e21c1a08ec11d1a2d04f660e8309164904de1ee9009077d04d668c8d9f1b460c5c6a5412786ca352a092c43921c504766a48da1062e3672083cf5b1ee23b7477382331f7503961ab873c81b32cac57c831715d102fe7c78960815f04dc8a9409d8e3a454a049cfd907ea3dc203ec13d151100d66fc8e271c6237ac70c8e0b1c9e00d203aceef043e3cea01dcf6704423cf2017c86312fd008e44486fd1119004e01d80230a6600bc03a804f0026008c03e870307120d4c049809d010501f603a82d1004600bc29b8533009e11f403e4075804614cc01780750662004c414809300460e240418353013b100408e4075804614cc00980af105200bc049878d00460ee404e8075010622244468885026a221a04ece371d6202fc78a833f02fa14dc0fb4023802600bc06c84f101263ebc009802f00463f3c31e832f0b4241a2011c013015e00bc826902f0256024c1c280230656116418e811d07723b747ea809d090e28da06cd04d0705032e70f8f8d075a3e1a04dc09b006100be0498faf005e14cc009802f012613cc16880af07aa008c065863d04f9032e22c8fcf0842117406c8e2905a213ca057c2e903824322049c0230a1500be00991810046373c0658537005e072472580931f9e18f421081a7080a)) (q (ReplayFast.packedGroup 6 0xfda1cec58b085900de01b82d481ff001c07f438983b22b32119c1ed0a0e08cc21b8ddb0a2908ce283832903da027c2a685910b2e1b04349836307be352c1198d9e86c729845298a8514fe17dc535409f9bb60e7a01bc09f0a5e00da0eccb59191a31b45e082cd09ae11cc89e414d83b22c8201bc14d006e0ba488b832904ae0d8c0038561126a07c41c441d983b2364a1b1c525013d095e48f825714fe29ac50e8a5314c211942cb903c84af163436489131202072c481417194e6292431c8a58829b14b404f40ff84ae24d2059c2a70b69027e01b814d013e05c4059850705d20b0c48f80ff123611f41708c8918be2d646468c6d1782119416685971c890b8619482e106ce104c28a40ff8a0e0ba416180ff0f66165c4a782e18b2e375415682a7156d03fe28382c30f66165c6ea8a1b140e0aac4ed40b385d2247c059891b08fa0ca42a685910b2e194c35f83670c3e1a2c32f85811ebe44f455140b38a0e0ba4161891f0b0e163436480b308fa194c21e8dd50c9203fa059c2e90b1a1b3c2d780b2858f282c50a8a0d142e17dc5074171806e149c174800709c2247c88b82891236162c329869b02e206560038b59191a324c8b58c9082e33a241b740ff92ca25cc4b591b1124102ce48489191222240407f8904813f123c1748131098212cc23e81710a4a001c0eb844f1d9a420c296845307460e0c05985091f823a547e68ed1082e065404f417188fa12cc17484b102e20e7413d86d7010509ee0038289123e001c2ac836309c20b820b8c50708fa0b1c259802b04f605240b88ecd06ae20cc0f183c48963149c29984b3058e00ac13d84cd02e211142718ecc883b001c49a841d123507666c881d91b1d10ce2928007096225d20a6c14d0a5e00dc174814d08661494003893508fa0ca421644b1926a246c12bc2a712c2253412b89d4886714b40a643f787ee24d2216c215137626644b089d1129a275430a86ae87ef25d410a83f7083b0a9c1b743f7951229845028a1d045a162c2a2418b8a4e001a0a6c03705d205340c583f6882707c449a43ed842a31dc6448a31159a2d646468c6d178211ac2c483ec87ef25d410a891f139616242cd85b313a2246c4b08f5f12990fb60f885748317062c01b41f58b1a454c36485950af6165c0fa868f17d61d145ed43df855a0dbe4d38961129a162c79541bf97222c543408d7e83170ba4219414d85ae07b401b82e9123e14cc293800720da25d44eb851708fa0a242c586c10b361aa4316833113a246644ea4037806e0b52074c2a9220500de16b80370a5e11f4292852d03da03a44cc89cb13aa26cc2f189a681d316ec2c980ae810312cc22984d1037e073c19d84b10b4900de17582d708fa07b4009832b01023bc42de850702563b7474f8de7006e14a463f8f71015e02fc4ea8c7506e500de0748f4f20d639f43728fcb006e40540a68f1482db062c225816d1d99062e20984b30a3a169424f832302d9020604082eb05ae004c299818b0a4e0fb41ab836f0bf20cb61df83c5083a0cb21b7c36f09de0fdc1ef80a90dc50fb6216808105d60b5c299818b0a4e01444ea812d1e9e17cc2fc8fcb1dba39f47ec83ed1e0117e627682d68be7233c47f888d11f6229447685ed8a7a136c062442d89e20b5a04ec42d0bda02a421186e280a31634367869f0e8e454c04e87070ef2014435c45ed8aaa167c13585df87260d1a0d6c2c5068d062e299801309663b3424e84ed09e2149c1ab844b02da009477f8e550dce0f0a040c2d505ae0bac00980810316177c29681ad0a5e17ae0f685250b6d06b6778812b0b7a07b429784531e9e149483583e310f226ec30a89a7139617ac0d68aeb1e0117ae4d389bb1396313468b45e994e22e4c6c08c0f162e3614104822d1e79177e0f6852d0a4a11822e8c5cd226e173e7f88e4119c117361788ce30e9a3902112c9b50c72263a0c5c2d703da08940c5852908c227544eb891b139624d42a0c96105523cba0c5c2d703da0204112817d042a13fc0c5854089ff13fc47a418b83da062a112c2d703da149c2e48224889702dc05c8323089517262c686c70c3a031c2e1422590f2275c0c5c935123626cc4b089d1129a0aa41668209023e08940c582e48b8721dc4d8895f1232252c3de89ce8b6f118449a88791396270c48d89d50b6e1a3489b45b78c3a16dc5c98d81181e1ef46aa45b78d46199c2db914f16ee466c67945b7969a466c601412d8d76069c0964435816e02e4191843488ff41b404e80c78b1a1b3c34f906d0b6e454c063870700a301448b582a91239020616b81ed08fe02022dfc2151aba35d423585c2810305f404085be8b872e646c88c191b1e0b3472245bf842a02fc80e89ca88ff0b54175847f002516de35c91530b2a165c50844799b9211e22d8c2eb0106142471d83a11c4a14bc45f86e087bb11241ee43679652156c1b3416388ca13640b1429f853e35722d4c3011bfe02e40d484348a3f162c6d784cf81c223720e0c6bf03821a2c1498c211b322ca42678d9c8a2f36046078b171b0a133e1558516862f367c1b98316859312cc28f84ce85132fdc5c28c5f15fa352c14482c88acf30b459a8e43224236922accc890ab218ac2b345a3966a098c6d2822d1d71166619484e117ee2e1462f82890a89156e2b68c888987130c4ba45158652247c36086930a2a) (ReplayFast.packedGroup 6 0x8cc1694053806a10b401b4035803e00dc0878035037100e60ea905100b63a8201ac0370006007c0c7810f058600d4283803909220f543ea891a8073043c16981ed08a100d6161810f0a4e001c270849107aa25d424482ab1b91007e001801f006a004c1698ef1007212cc702816c8073000c01a800f002600e47028167096e106c2a14039806a003c00f800300721bcc0e6800d00e61e0a01cc01f0a0e00dc001803505a6012c2de8053001e004c823862306fe14e401c8a2104ae246a01cc45b19fa073c1624035806e014400f8037006a043c19480390a5e0e8a01cc037006a043c00f8507007203640404039821e00e40ec822281b31dfc2248143018f144c2664039923e07d41114035803e000c01c85bd018e14bc292800707c616c44cc893512ea246c0e890d713aa0a9c05382910069031e01b80390006007c379804b071e16f40f38e9d02e60b0c28380c70c460dfc29c8a2101b2148c1ab83dd078d036628785070b3e041a063c01f0a0e0b0c01b8039000616f40f3804b1d3a020c3cd83a114420be40038529070e066201cc00305a5007e0018037003e004c00782d3009607ec3a180c707e63b3401c40c7839a00343c1852d00e703c4190832322ee10a201cc037003e004c007800305a607ec3a185331d3a045c29383e30a5a104a00fc533006e007c08785270072014621d802a8073001c49a839d134d007e00185270a5a007a01acf79079a26ea00fc2c3000e13844ba89d712360ab423c4003806e0b440288003018e3c440ee826b003e14bc29280350f5a0b447888eb101ee03747ab8249123603640398afd15da2c2c01c8b3280e707c40398f1d045a275206ec7ad05a23c44758841f084e0f2c01382491236036449a81f113aa1364039822d0a3646f43534073984e2d3445a8073180503666cc8d65174223d41b98209023e3aba01ac52f0a4a0b4475880f701ba1634364868f03ee066c01a80d907221db20cdc731033507de35c85c722a5037600f852f0a4a107c213835508f502b60d5833b144a131a03ac89716362c0454c87bd155d007e297801e806b07c489e8ead226e08ba00fc0c703ba004c1688525006a007c06e803f04b615bc0a74035926a272c48d81f10b6d007e06e87ad02e63ac412d85b70b1a1b2413c81f1015a0cfc19c86df0ae635cc2b485a5006a12948db915b00ea07dc00f8890815b053c0a1829520ee0edc1dd807101520f8425f8d7b043a02b47aa4279a0da0eaa06ed06d01b909ae01b800300a2031c1688f1103ba3ac42838edd04b6095c02d425b9eb63cdc704821d0dbe3e4212bc6b90581085e8bb833904d617c434341dd851e086414d85de818f0b44175810f018e14bc07b82c30a0e076448d82e1098a165c5e041d98a52001a063c0c7031e24d406382570a4a0ca42cc84e10ac203fc0ec418f8a4a001a063c329123e0b0c28382c10a9a16441b189d70b2e0ab449a836703e23c92040c43306dd000e028803705a23ac407b827b0606004c78880c70a5e020422987ad0006045c1c5852520da0f8c0c7891b1396269c0ee86610d26065c55c8b0b16662bb417a8b1683bb43bc1d4836519e5065e0f8843509cd063e194858d0d921a3c32e86a5031e065c0ee80d90f3e136410b8443104e42dc554421795c218e457841dd83e2452c89e91370ba20d946884197887e173a0c7c0db121a43bc52d8a430b9a28348a78a56800709ec1818013010205cc29787ad08a60e9c1688eb1022a1d0c702816721ae0dfc292802703ba129425b819720c2106c19d83c106b6000c48d818f1269000e001818f106207de347863503ee1db48938b2a83ef2c945728b0f1f022c0a0c7c14f04363732001c003120103461c6914e8007373410d800301a2030c12d83811e323ab47708279031d031e01b82d100a209ec78880131d6203dc28383ed03ee14a43118f570652085c12480c7062e27544eb85e909b218541fb843708c32a8c5978ab9216e1a6c8b5443783e215021fbc05b13e628741168eba818f1184836858d0d9219741fb80c703e20eaa063c0c714fa2a1c52f857714d10fde06383f713710eae398915283ef00dc028827b06060fb41688f111d6203dc0fb83ab123612d44d3907108ea198434989cb229610d689e840687db12cc7b2816c875700dc02880f702fa0eac2c686c90cba0fb48a987310f0207c4877882715fd0fde4138afa87db0eac06e41f78f5a141c00981150e86009c1bf86e507da07dc48d43ed86b60b0439882870e0d07de704828f03ed0dfe0a1837f20ed0b066f3915284f70bac0a2810f00560ca413d82c10747149400383f684f7043c1b785290efe09ec041436f923e07d44eb83ed126a0aac1b74051806e0b441d184371e2212ac2968f5705a23ac4293824900a22754260836b0a6612c21b5d0e706d610d2260c5a3185912c675887ad12363d5c10b85f308ee373419f917706721b7c88d8075006912ae1ef843688ef2a8c5978b210bda2bb2239c2a90a7a157435886b30d4a1a44775916b1699113e2cb85930cd21b3460a843da3622f8a039c11f041201ca21bc03705d6043c216c52d123e03dc2938007051213842c584aa882f198c23b43a3806e0b4429983a31e220f7c293852d022e3ac421383e30827172428883f7885a24d21efc53f00250e8e01b82eb028a043c0158527000e)))) (q (q (q (ReplayFast.packedGroup 6 0x3c6140831322d50316166820909b6398c85b853d0c3e098c172400f81e201b408a822701f6003c2c6815b0d91003e036811503f6003c113800303ba03c406280fb8b1a1b3c49f869f134245ac4d240f183f625240fd806d022a003c113800303ba268c062c5870a6e03c2057c17d17e5003e00181fb00da04540ee8537044e16ec06280fb0b0e163436486cf0d8e1a7c30e800f096602bc0e689c4815f136c12f8618801f163436382cd0b2e161c057800e818b07ec03681150006031429b80870322089c10e85ba844f14d400142258b1a3ee48b5421d927e1634367869f049e1634363861d0b85082e113874d05c9077629b853503ba05f449b858d0d921b3c34f820b18363f6c5f0420ba2d6257a0bec45f02f907765f98c1d17c6308c2fb8bfe82fb2fd459e916b17e1045648d81fb000614dc29a8115122505ce50d8a131432285c1068a0a81db119c1f240c5800614c406240dd980630ac6108bf70bc62f9a062c1fb000e1384261806d0006026429a8329017e194c34d86b1032a03145d28ba917560ab419a40c5800e138426180eb17ee162c06e409989c22a245428a05143a29ac53084db059a11942c585c080a3014416a406d800614c40fd806d000614d4283809901da411c29b81dd025a246c07f894d13aa17cc4e884d704123adc14f82630a7a031478040ff9b3a367c6c78d99174217b468740ed8a6a246c4a680bf0b12130c27080dd01d7162432986bf0c3e18dc34d868b032a03ac14940dd89c2309c6158c2d08b245aa05fc0bf18410266001853503f60374043809881bb000c29a850700da246c88b894d05d604847a480c78412274205fcd9d1b3e36645d0855b04fd01b60018531000607ec0038535010e0264283853701da01b42c686c90d9e252449e894b128e1a3c35285af066d01b600390470a6e031c076811503ba04b441b8013074e021c19582cd0b1a1b2436786c70da21a3c34f85af0c3a1a2405f848f00da03744c980ff139e26bc2f390430f32380a036c9bf0b1a1b3c2d7869f0d921a94347858709ae082489390b720ea3adc2428d5900da356a05fc007025a077419580be822b163436785af0d921a9448b891512321e2448440bf906e02fc0be40ed8b1a1b3c34f89c704162512063c007208e04b429b81dd010e25640638937208e240c0b9858d0d921b3c368868f0d3e1a244ad80dd89ae03b488f82bf0a760b5c056836b093e419425e85a10a05031e06e817c813314dc82380130a6211f404c844b0a0e04543a1837f004e07e4064821d04ee08d41f380c6843b0adc19f83e709a908066038c1f183a306c0348bde83f714ac00141f7970a2e940588b7683c30d9481e8e0f08ca35aa0efc9fd0c7227ea0ecc5870c7216345228a4d0d9211948d6416794fe059c6cc41d1934e272c4d989d10bee2662078c58d0da21a24363861d0d9e16bc36481cd01e227220e6cfdb131a07344c940f1859a3b3c4c88913137a1cdc4e280f11ebe04c406641cd89ae005a0dcc8af1fb622a20d0c4a701f1066e46e8d4514c203842c282090b660b920ccc0b117cd064600981cd001a0ba43c1832106460aec1f384b709a5063e52f8a690bee2a0a057c2cd0b2e163436480af0c7216343648587044a264c23391ac815f0b342cb8587133a266c05789a0812f19742c3845d1a5a025c69140f1938a26b486e8872817f02fc2c686cf0d8e1b442d7861d0cce1a2407840dd82721634363866701b905f64a18871084a0b6c4d5417398262fe4456820905b505b688b82ea81930b4c0fc80c882cf1e44644413996822d2c59f8b3b020f10e406940f181e203fc8cd89b1135e263470186190f32179a07fc8770dea033443540f1859a21bc4db90dd135103764ab89552336219a05fc58d0d8e199c487886523362432057c46b2359025e26b87548103301c5fd919b115d014e1758fae806f0fec1ab83f9077d00d62338afe80432bf45768b0b16660d9400fc4650271003e4da84670b561c344e34003801e14bc0078003006e0b4c0f680f7003e14b42928021017e138419486db0d82198c349857d21e2160200fc003006a0b4c01b800f0a5a16f400f90470a4a109c2f5400f806e000c169800f00a6020404b80bf03da03dc29484e106521afc345865f03c215f204bc1ed01ee14a4010c021015d0206299805280e741b413e836115fa35142398d4880a7003c001803505a6004c01b80530de616f4283838b0dca050c03781df069100862cb859300422fca029c00305a613b47d7400f800600d4169800f0026007c01b9047056a0204029864d06ea16f42838073074a11341e14053806e000c01a82d3208e020400f82b50026175402985bd0a0e0e942c7405380a600d400f8003208e0ad42ea803705a6020474e809700260dec29380dd083e0d5c27683c281bb0f842798191040102060a18ff480e70ad4264834306660d12029c0350006007c82382b5006e0b4c0f6800f00a616f40be841f084e14740398343068a16941c9848a80e716840d0849e80a700d400f8003208e0ad42ea82d3006e004c1bd852708fe0dac20f849f06ae13b42d083c302860d1201ac03500a601cc0c780d9010214a420e4081806a014c01b80f700e6063c06c80810a4a03fa06cc329191228c45e08c5f0b2e0e22040ca53143a29fc2238a6080e7014c01a891f0006) (ReplayFast.packedGroup 6 0x1a60c3816700d208940c482a9156901a65a08b3b00d22d220c4c2250bae423460a41879432285c5058a131422060e26d825e82cf304c076cab323622f82059caa917ae2fd48d88bec812b165c8a9830913d2279408389e680e7000c01680ed00264134293906d0a5a14d403980b3012a042c0b38c731539059e067858d0d921b1c31a861d22a60b34184889b15ce2c44582904305de45fa085cc731655033e6398af6812b025406782f102162a4c5ba853d01d1042e26d810b15422e4411683cd1c5d042e8a987c106120f3454b40cf8412033c1128499030d025604a8b6919ca089467140ed8026042438b40cf859a16348a986c90d8e0c2432e861d160e43bc17280f7023e1c5c44e4095812a0bc45c18a950a7a0aa418486b4812b161c067822509b6348c696809515f5033e6398af88167149c29a852d00e602cc5f08b3b17c608945f240b38a4e14d42968073039202cc6118bfd18122fc42c684650d9244bc31a80ec816714b429380b3019e0bc45a080691695033e293852d0a6a033a076d10922fd033e2c686c90c6a033c1128c0d180245fc37791a502a6463a067c6350cba072455a8c2918160aa42eb8259092902ce5f98bf5044a2cf2039d06d0b0e01cc05a80b313f6290c4f08a4f059a03b418484ae816b31cc4f640b3a0da161c05980b50e76454a05ac0ed059a31cc51989ee816729744f189fd14ae295426d8095879a11ac2bf40739432285c5058a1b00d22842016c0730a6200b2047c4d708ce0b343a0407d8f962852016c00300e614bc067802d067a02d403e8c8d18ee2f046278c89159a32441e6810a80fb0cf403e808f0b1230845d0837301662ca2047c33d20da158432986bf0d821b0c30f868b0d523ffc14983310a32059c047809482cf309c89e8ab880fb2a1450e8a7f13e601f4544810b8b12183a067c52500e502d629680728163136c23383cd0b1615fa04acb2f1ebe2a8a044cc2d17560b342b3407b9516294c53b8a7114d60f445444073831608540018073016202d403d8c8d18ee2f045ac8c89059a063462f84671c8a14dc19e407ba09201ec1948c2d17562a2c6c38da31a96367c7af846709ae42dc30f407ba0920ca4084821500f6025487a81830356054c16b81ed01120ab4067810b184e3cac5d2410b855a135c87882bd0d2e0c1c3028fe51699033e6108167174102265028a1d060e189203dc3290a0e0b0c19e8367059e0afc20586c1055a135c84281ab0d2616bc7478291200e438c15e8185227a157415284710312033c0f780890f2a1184208860700f502d60018073021202c40c582150a6a193419e80b5192632345ac8a31159a317c10482a90b161b0416b8603021502d6326853505c20b3c15f80b50b16149c14440b5855a0cf436186c10c3a16bc2ae853d0a4e0a4a058c18b042a01cc00180b50162323463b8bc116b2313c64484d7059a16240c68c5f08ce1d020c6cc890b122d645e082cd191a135c63b8215021231b4235848106b6191a058c0b503160854039800304a206d414080b11a32352c6cf836505b502c619482ad052202c41838be7184e30646108365031902c61948291200e15b40fb830f17ce02c4613428186520a0453f41b58a0e0854084848106b606d416dc31d1b4642146cf41b5842a06d415682e905b60c1c5f38c27183230840c6c439031a449a16dc21505b616fa174c5891ba62e846cc828f0412370a16dd00721c615b421c8e0f1a2906d65428a1d036a29fa0ccc33d06521b0c30e82e106ce0b3c15f82db03ee3d7c0cc4251800601cc08481c3030a055c13a82d6816b062c00180730212436405a8c93191a28c456684730a4e324205ac0b5000601cc08490d903160adc10a833d05c20b3c15f852705b6162c36182510c3a14f4149c29318550afe6138ba51a8a0afc59742e1985a2eac5458e431b462cd43fc904b0c310b6e5fb8b8515fa0bcc187863a859f281450e8a6113e60afe18782b98b16441215bd04d000502d600180b500e50ad62c582ad1eda438c1d78e20853729cc7d38a748317001c29480730006062c8248431000e454c295831a852b2ab45ed91b118090a4e5d48f5f1b41053619480dd07aa05347b784fe80e709f4001802d05d601cc381852f052614c416981ed05aa03dc24b42938a5a01ca148cbf71e562e120e8d06d143a074453f407380a614cc00182eb0f3a09f40168839044e3c2407b802d067a01ca140ca85143a294c5308307016109f6292827c84ff003c24882eb058612841ea427d8a4e014e283805284f70824387913c84f32ad45568ab10d0a2aa213bc38b20d60b5a135c913121618e4484425f8a7a0f3421c889484af352468b8b33049f162c124c43911a508d66c98d911a0e35d4119c3cd01e1089e2708a85140a28745448a6114e201f44f984db0b16119c2bf421d8d9a454a0fdcb4916862cec1068b46824b162c09241f388e62e92007c00f1119077661f8d851a5e2bac67f41d1951229ac5308a7105ea294a005d06d0b0e01b421591130f6a07cc00541cd97d205f631c8bd880171a9426c824b08d615dc31787b717ae0b3c1e6835d0015056e7238742822b13640f882bc801f29dc5028a1d14d60ae45184003800614c4007406794a629c453f8a8900ce298207dcb9d170218e45b9406d8b722fca007c00300da003c113853703a1)) (q (ReplayFast.packedGroup 6 0x8e47a8d7d1a7e17d46b2401594c2223453885f514d5003672581c90bca1154229844502a202ac83485a50aa60b12005c02d0006373c005852920da14cc29b8023001a01840359153002a0c2454f8a970d0a2a52035c00300d200b2030c73b1ed100d61128c14802b163413c86c903e21a3c88990f118450036001802d001614cc297850700d20034011852920da14dc2c3812d1f5e3b742c682170d921b1c7c8868f0c3a199c00a806b059a018404080950aee00d42ee4095845e0fd45894081a2ba44f4117406b84f20aa404a4015802a072c06d4069a342004a006c02d0006002c006801280c30b3434780f322ba082a011c00b0a5241b4299853700462d146398a9a8047002c29485330a5e14dc01140478b0e28544f583090ca5008e8369153027a008c0178225201a0c2460f402f96460c2460d4023942a31cc4f5400d83921dfa005c003005a01a40058dcf004600bc006858d0d920cac023810500c201ac0e581070a622a52035cb8716fe06845c6406182322e52023cdcf0b1a1b4434486c70cce1874364858706560184023806b0b2e072c074853101e501ae215806b037218e48cd8bd880d72fa48cd88aa808f19742c38047059a020421f8ea301a642dc46f8d5f09b6082430c8d6105ca0c34099806a8103235c693919b1a390186030834b0b2e0b3406b4061808e00ee1668060804701a4006802f007601f41668597004500f669986391a05002e01680031b9e00f4034802f001a00b42c686d10d121b1c30e86c90cba10c4195800b0102033408c8097020f18e45b581a116d9025e04b8b7b16d2041c5bc411996fa18e45b740cd8b1a1b2432e86c70c3a1b4434480810d9e16bc34f868f059a076c06b80e9019a025a074c2cd0c7203a467683f519d103a62c3846501f242dc25384d719f1033630e8ecf019a03a468f8cdf101a082487d8fa7224e407c1ae836905ca3b6c0f781af0231033638580cd119503a6333861d023e466c17282091a51035e06b86391a060fd467a40d791aa346c2a490cc810302045cf8b95171a2dc40838b8681030b3403080811a7a034c6b1408180c2020421f80d311be33ac6af901f041204cc17240d381f2129c6bb90dd11c902062f08d2701a63472030cd571b124374475400b8b1a1b24204810501ae14ac005404781023042005c2010016073201ec00d005e01a4218802d00060b1c01d82cd1b9e008e01d858d0d8e199c0b88023007a076439a403d94da466c532403b83be2802017c00d00d200b40018113005e14c40db803b00c2415c8c28047105100ee7788720805f004c3818113208e021c1958507005e14ac240835b06da20a40b281ed03ce09c41368275008606142c681ab06761b24368868f0d1213a4100803d0eb22b74176803b1c3500f653e829b203e292a017c02f0b1a1b24363868f0c3a199c01e8095227601d45508b15113e466c5844095956e307c89e8c24807b29f450d81cb13e100be2c686c90d9e1b1c36886410b5e1874333868901ae025489d8075007a2a4c3b7802e807b0b34767802f15c22b7c8cd8890805f2144066901f035606140bf803d02ea00ba04ac59722a60c2404a89e081af163436886890d8e199c364868f002a0a540aa80d701d204e20aacaaf154e083c55540e981ae46c4040913d17c1035e60881f10ffd005639c8a12801b000c016904d1c960724034800d002a0644298852b0a0e112c04880738f8609d4139909b056641a41908218802b000c0168069209a003400a80131c9607242c380d7206a114c0db85250bca129425b8501061a163436486c70d1e197431a861d00e603a424a813f05e22e348008b6c827f0b3430c82e311ce047c6a840e98c161a3c07480f3152903a618480e905e245745bf40e9859a1864171834d05ed01ce039849514de291c8008a6c81af000c0168069209a003400a850701ae03dc2c686c90cba194404b40d7839238a40bf803d02ea373c017813e812f34f404b8b82812329f40c78a50802b004c72581c9002a114c0db85e5096e16842804015983e30045f28bf50bee3092006c02d0006392c0e480130aae0034295844b0f860244139906906420a72006c0690aae141c0168003209a00542cb800d22a60c2454d8a950c722a4a006c0e90b0e163436480d701e600345738ae515c2135c27e400d8b1a1b1c30e86c90cba072431c843f164603dc30c8e2902fe0c3401e8175001a1002079caf515e22bdc221840e81d302d406bc30903e902d64f589e10c72278a00ac557058e14e42c686c90cba00545588aa715521c9c55540158aae0aa407485d70a7610bc2f280b5096e168483480d70596005487e40b5839203cc0d1818080d314d4034407394aa29745218f8114ad01a62938073000600b4826832b00d214b405a8155165a0c2410e41558eb20c2436e8b3115f62bbc58a40b58a5a0cac0348c2917ca303460b83cd0b1a1b2431a8fe9180101a6836858700d202d40b3807918e62cac57b8ae70f0e2a745888b1b079a0b342c684670872118c36486c7225e16ac2eb84a90c8218d426e84df05460abc1f8815522fd059e89d8167030e2a6454f8a9303062a5a0c3c2cd0b1a082411286c90d9e1b1c3688b13163a1e3c3c58ae90cba16bc30e8689104e0b9480f81330199059e57c8225152902d605a8c7313b2278c4f38aef13dd) (ReplayFast.packedGroup 6 0x101c6b5801f1a8900861668329041200bc26d80350042136c10482cd065208b40cb85d903e209ec346806500c63cbc0f2861d0d4616ac150861905ca42e4077831500b100d61948d3f1aca067423287a4805f345c6ce8d6d09f63522011c02d001e005c00180230a4a141c039904d0652164410f8de71dba3c0404a829f04c603847ed81e10d060c2480f8133096900b600b800f000641341b1400f802e003c001800b02be008c296904d0a4e0044094851f005a018401780aa806717cc47e402f89c202c4166802f0612194c0198d150492368a019c69b0c3e0824172826322d60f4a017cb991b2234dc6c98d5d08ca0312016ca05143a29844f98a8514d62a24166830908ca12ba00bc00f0006002c0af832b004600cc01a8525002204a415b802d007a163436886890d8e1874364868f0076005c23481f1005e03ec5499001152900be2cb9153008e0c34176802f1dba3dc416f8340805f158c2b7802e808f186444d90f3160900be1a380ad0685005e2cb858722a604f4017830909b62bd45818017153500f62c686c70c3a1b3c34f86c90d1e0414036803d22ba1db45538365155100f65f788af17f6306c0288c10805b01f42e3802c806b00cc00780030046141c039904d1dba141c6f3858d0d92011c01a803d0a0e379c2c686c9008e1b4434486c70c3a1b3c34f868f0076379c0e5806b050e01a45498365152901ae067863915cd01a67d790fb0412186429d8f5b061a02b41478346807b454c3968309080500ee03a803b227a00f201ac58d0d92041405981b9006a047c0be404780fa02d40e58046807700ec5ca4035983e2f7c60891b1156100ce011852d0a4e00cc22785c68067000c0078023209a149c2968013074e0cac019803500d2454c36e8309059a2cb45988afb0a8e2c22034c0330b1a1b4434486c70cce187436785af0d92454c184807500d201ac54e820d152501ae8a983090b0e08940ed8079019e226c5738b051c06179c80f811f08ca123425681af216e0d4420c4069953e227408587bd160d00d62c686c70c3a1b3c2d7869f015e00d45a58c25182e30044598c2900a3082477680f9023e14ec2528f0b05cd00d60fd803500a208940764051887a2ad201ac035182500ce2c686cf0b5e05cc016d1530612036a007c02300060bac381802d0066014429284e1001e053406c4051867a141c6ed8199073100ce296827e805b09f400340238016000c2598023001a004a011c00b05d60142005c003005a373c0058003005a008c29b85290a5e14cc10a8069065200cc035808f012e1364061808d166a361c5d580d722b9023626c8215011a2c5c2338460818727cc54581691509025e6d08ba91b0a2ccc166846706123912047ca6115fa3524046c309022901ae50e8061812e2ae2019ca7f1b322ca46ce84731b3d008e001802d0016008c030808f0a6a021c019853100d6037419482150a0e023468a8b7719fe34646738d170f6214f410482cd2329023607f80d30086119c1b2812d1dba42ac11785f71ad9010e5c28d4b1a8a08cc6a440338496004c23781130a621204279850706b60df41b6807b1052059407f81ed03ce09c413a8029008613a47458ded01ce1a5c019860501fa174c2e2808d00ca030c114408f8a560182035c329042a281450e8a5314c229c453f808f150901860058003209a018403580cd15da2bf458b8b33038e2ca2066c06b00c2000c826800b042a089c06e8329019a034468a8b7719fe339c68787b1227a035e16684670b590346066822d0652034c1e680d11742366469f82cd09b6119c34e40d181a2065a069c1dd1af9033668b8d491b3a3fe46c2406b801601840018023209a14b4113806b154602c65d581f3175101ae113806b01572cd423b8b3280d7085404b830900d602ac6d28d4b1b4602c468c40ab842a08d412b82a908e634540928d44812f30b46138473185502061798d4b1a8a025c15482091b7636fc8bb911a80d7361c67f8d2f049e35d2030c0030046413400582150a4a149c194806b00c202045518ba1061207da030c06b0652085404082cd00c202540558aed15fa148459740ab861207c404b8c4d05b2345204bc2f311a6352a04acd8f1b3e343c59484390612234a040cbe717ee303c6108ff9157101ce8418103025501ae10a8a1d14a6298453889f314fe119c184903c80c3361c67f8d7d162e35d421c82a90b120c2487140238016000c82680230a6a14ac0e8802d000614ac29885350392141c2258072804700b4001904d00260724005800d094a008c5a68b77170a2e4c5518b8b061201845d4822d079a3e0482a86770cf603dc354862d02fe146c0a982fa80c3002c5518b93000641345c28a050a4e3fe45d04023800600b4009800d097212dc252800b1c96413461f81c9042a005403082cd00d614b428085250652008c18680210336065c34686950ce218743318495027d01ae001800b005a0724009904d001a12940308015034e085403591b70a220b3461f8081012a025c05584db216e172c34d83cd22d63462055cd6b0bea23ea04bc8fd0bea35b204acd81018a3612040cd2f1a96351467387b91a9101ae001800b005a0724009904d001a129403082cd002a30fc10a85270652008c0cd84ff00d607c458b85f5161501ae61f806b189a17d4679406b84ba3602030c3851169))) (q (q (ReplayFast.packedGroup 6 0x1741c7902d05fe0cbc0bb85a108d90056012800a801f14b42998003001647440ff803b0006002c8e8803705a215e483f8113021207fc16191a50f9e1c44042852709da13c40039169052e157c0bd801505fe0c34192804f0022288480d807720ee3cfc75e83e7015200bc1318555001d013e4f98a6115160ae45184015848a40a4053829920ee169451084a5002a2812023c30b20360d7c2c58081170900f62858f90806f000c01b800b23a207fc01dc527006100de00591d103fe009616a815705d500762848e088033298400c8a6a80170074297800a803b007400180250a0e00dc6a980a10476001c283821b05a60bac0a38e09123500de00e850700060094050821b00160b0c294800722d2005c0f482d30dd60f6c0a3832905662a2454289f315160e545184025801614bc0058537004900d604183a107d23b9406f9088804b000c16b801d006a141c2de838f009e010437283e8803b14cc0054017806e0a5a005c0170a62002c00e810f002e000c050823b000e03d42c18085020200a411b80f70a6a010c01281b301fd0096283810f010a16a4193802504460f9c1df83c9073601bc05e4025864e043c042838306a60f9c2d083c70286134a00ec0170a620b5c0f6801721b211f400e852b000e00ec1b1802d01fe0d944cc401d88fa000c00b90d90a0e0b5c0fc82d5001614ac003803d0446039400e8047004a0e6c028806f076a0c641888e3880a30f2422a8319060239d40de816e808f1b948308149076a134a00ec583010a0f141df806f088a0c6400e83590051010e5448067151614f4542403da1b2078c74d826d05ad00ee003807b01fe139c34689d50d32275c4a6916b13a1005e0058003002e00f4050810f0436010c296852500760ec400382d3004e05140a3838b1236053c6788c810ae215bc25f83a51dca20ac7f38ccc8087002c01e810f0006028400b80430762009c0f482d30a5a05140a3838b008e14240d2404788a619f426940438a4a005a01ec01700060b5c01dc52d0a4a00d481581e9006f0eb4133402f965e082455140218ff224d200bc00b00060b0c00b80a10456008448d8975005e07b416882dd203637246e5859b1fee18145978fe5154500be001800b002e043c050802112360b7410d82c3005e0ec4008823d203600b42c59169200e0c342d4402d9a5e010c67340218142086c11587ad021e03dc1618007005a00bc1688faf03da0b0c098850b074e00dc2c686c90d9618444b982070b0e00848978056806f161c2c686c90d9e184430180371fde06fc2ca8652806f0ab43568e610c0208a2017c2d3028e13d4159402d800e241401782c30a4e101404880b5005a454a017c4f5000d005e161800305ae07b40f38017005e149c003916912360044011d01b05ba008c11582ff061a374c8034011800e32340088c92805f005c00182d703ce07b4161802f123600d41158022806b0c1482f8266805f07b4161839f0b2a375485a8b0f0cca31c2016c2ab1ba9008e4ba8023166a2eac6d182a704123d12011c2dd055a37547a28dd31fee031c551402191a2022c56040178bf2141a008cc9116b203c46278c91079a31da005c00305d6002c00882d305aa09b4050401180060bac16982d50142012c296838e8017000c17582d51d3a028409082d3001607fc11d82650a0e001c7bf8ec71e92016c13180c722c1002e00182eb05a60b5405081e900160ec2007c17905523c347ba8e6107de3dea005c04b1e3d000e00785370006002c08490e900060044007852f002e07b4010904d000e15642c4833d09c2070406c40218a66003a00bd1d10005002e008800f0a5e002c00b812d004231fc0f3852f0a66141c2de8013065600dc7b88f5b1dba127483085a10b3a3f547dd8fe109f2084a010c00f0a5e005c00985330a0e00dc001800f0a5e002c00b85330a0e004416b8f37093a00847b885a10b3a128c7dd8fe1012605dc0bd828b1e2a39f406082308043091c831828d068e428425140178022000c007852f0016001c175827f05920b52008c529001f000c0078dcf002e14c415b80210046001c00880dd09c20ca42a680bf060e03ac0fb40238006003c6e7852b002d0086001800f1b9e056400bc017056e008400380110652158419e84e101b2037436d86c303ee198c30e8f5f0b0100462708011143900860108017056e14b4003833d0132001c0558007067a1384144858b01121b0c360861d0d3216bc0ca829302360afa00bc003001e149415b85270a0e0b0c08480171f2247440f38f5b1f5e088471b81490ca9005e1b1801700f90086001800f0212002c0e18e55030a3eb48e8401f8aa6154405e4011940a294c53f8a6b14c22a24166836502c5003e01080030016003c29580110256007c298850700a6004c04380231dba015400983a70a62032c016849d1fb2168425d859d00fe3eec15d84f71fc2064c7c883470bb643dc7ee8e7d07d61102016c357065a0d5413b4023822612041be836d02ca00a2010c00b22b212cc007852b0006008400981c90bca115422281508043007c001800b001e14c4283852b002204ac175800723a2224c16a827101ee3b1c7bf8487026a0ab402d401f8a6a003a00bc59718e602d2007c003002e003c016802309c2413406e84ff003e2ddc5c28ba11752178c5c5401f86520b340108da11b32) (ReplayFast.packedGroup 6 0x2ea004c001000e000c7e181bb00260024812918d001e14948bb911b0015003e00180071f860004004918d063e0214007854b035207aa007cfc3051a004c0428f0f22ee02941bb400980060b5400080071f8607a418f801303760d1c79a90150012408c1c981d3048a038c292800b89ea3f9a004cf35204e004c00281cf04ce002426584ed0a25002618f80850562007c2d240018006001c005852d063e004c0dd82d7001214948138fc30436021400a812300320d1c0d590230726050c00085ef093a1294007814f0021006620d85650a09005618f80130376149481380851bfe035400b80a5017206a40388347004e0e942d281510ad20f1a005c003000e004c0dd82d700120c7c8138fc300160fcc1ed8117007e013437285070a4e09148ab85de8017002c29c83df000d004674989108017000c16b80070026409c18f8fc3047e09040ad8dff01aa02940d64009863e409c0028dff01aa02dc05281a9068e381416240078006002c85f80090a6e0024298802505aa03dc00c8023002a00440f68021000e007407f811d226e105c34a4025801214c400a801105a20bac00c8023000e008400480030a0e15347448205064a3e4435b85a70de21052010c0090022000c042802104aa03241b8847a8043002429880150046001c00c8021208a07542838f05077200ca010c255002100560018085001200440fe800b03f212cc783849d04da00a41eb8034802300242988003002a0c9400c8023000e0b5c169891b0432004200ac00305a60b5c00482ff0032008c29880071236086c008c50704b500260118007003200540f68009061a272c010891a8013000c004800b004600640088025002a00ac0918ef1025e0bfc861838f0ad6012c016402b8246021425982b1064a0ff4266401580320044011800705ba0b5c07b801500560c344e5893503e20082015c0030032004401282d305ae00242978023000e0b7407b8015028e0b0c17f821b029d004600480190006002c09186eb214a3bc41c7812f05fe1684297849d072e141c1fc83fb07fe0d5c24082d10e4a017a004c0190046001c001801103da002400e802b05aa012c1c7803705fd00ae00c8023000e00440f680090006002c012802b003a048c778812f005e00de1868021139500be168802f05fd008616e8c750766324431b8020805f430c1c7856b005b01040a5402b824612cc29c803d05fe0c9413081d6804b0bac379401d9512294c53f8a6114d6435439340098006002c091801900223bc409785bd0e22008c00390a502da0e3c82282ff064a168424e8539001202a4640854f20ee13ac01c88791c2625d40d890bb005d00460018ef50022008c00382dd00320b5c07b86eb05a60bac00a8147003a053c64080250ae23f9a012c023000e1bac16b82d305d6051c07b82dd002a053c2b780118046001c00c82d701ee1bac00582d305d6051401587ad028e275c161800705ba005408e850708ee004410d824c804714ac2948019000600940f687110a4a00b401b82c30a0e15340118362806f009400c85250a0e07b46f3839e8047406c6ea8022805b1494001800b024600640128ef1025e07b48528fc7065e0bfc28383d9063200b40b682d5208a03dc0ea809f09260b744ba813b10f100b6005800300324294101902d09361f12012c0190016000c16982d70dd60bac0a385250586009417f83250a0e086401682b306c500b6283840505810096001808505ae043408082d3028a051c0a0821b0482028c2d08507050500662998003010a002c00c81ff0a4e40ac0b5840d2106001c388802d09da14b4278803712ea00ec17f85a1093a3b64003832d004900f68148284807707b4003891b015608ac023859313a900de0ff82c31bde0b44087887912ea075401c901b03623bf2016c527003207fc0018085001640ac0b5840d096614b424e83d7005a00d617f87c5063100b68148642804b0b0c48d8975203600f200cc5350a5a000c16b82d305d6149c00382dd01ee051c37580151dea0b0c0a740159512164c00c4011800e0b0c007c14f1235002e0128531004a14dc005800323a2003c012852b000e07b42bc801101ee0424089907f05a23b1478683d3099e0f3c10840118016474400780250a5600540f682d505d641240038c3f008600b400880ff006a101c1b281271a2e14f41de40358e5e139a012c015001e000c00591d1010a16f40188243004a017401b902d0136429c28382fd026e00d2012c003002a002c01280378a5200c2012c01500060b54175800b001e474401885bd209209dc2838035004a000c17f83050b7a04dc17e40258b7a0e3c02085070dca00d200ac00f0006002c8e88579002a14c4292902b004a04440bb838f05fe168419284e4804b000c00591d1001e005429882d505d6070c0c286331886067c50f85a105fd0056001800b001e47442bc80150a6e09bc29483971de2001c8b4812f1652367c53f8d651afa0aa4235802502120b4447a819d1d790096001853704de14a40038b2919120c2c53f8d9f072e0b5417581c3009206143bf8d3f0bfe020c28682b4802b000c005800f23a207b400a826d04ea14ac1388305000e054c01280f702260b4461f80370a0e121c8658134806f2a245298a7f14c2115c53840259e12070c0c240158006002c00791d1010a16f429c80150222)) (q (ReplayFast.packedGroup 3 0x419c0ae801f05ae149c2d290150a0e108428940058006001c000831f0af23f0c0098085001a41a425b828d06ed00060018007000214dc29781bb204e004c004800505ae0fcc08b8379007e1b942998506800b0c7c0dd8fc303d2001429490c3231a177a002c5330a52001400b40098c46004a000c003000e3f0c000826d000214c400182d7000e3f0c0008239046e08ec8139083043606ec18f8013010a0024002812302b60fcc08b8045007e013429a800f0976126c15d8347029e120c005801a801f0c7c2d285070139002e0a7826a80133f0c11b823b063e16a2000c003000e3f0c00081e90012012c168838f0a4e) (ReplayFast.packedGroup 2 0x6021400380131f860c7c0008579000a394c11b823909ee0584054839b0012002c12981bb002614d428386e28017108c21085a4801309a483440058006001c000831f0bf615e400280310a4a002442c9177069e1a1a004c31f0bf615e481380310a4a004c04281c502ee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27505 : (runProg 6 (evenMask 217) (s27505,get4 s27505 0) p27505).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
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
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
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
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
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
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5987 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [57] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6429 := (m.poolC false [18, 39] [57] 0 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6441 := (m.poolC false [18, 51] [57] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h28 h44 h46 h52 h54 h64 h84 h90 h94 h108 h118 h123 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u124 := (R u127 (R u123 (R u121 Z3045 121) 123) 127)
  have u115 := (R u127 (R u123 (R u121 Z3055 121) 123) 127)
  have u107 := (R u127 (R u123 (R u121 Z3056 121) 123) 127)
  have u91 := (R u127 (R u123 (R u121 Z3057 121) 123) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u110 := (R u126 (R u118 Z3207 118) 126)
  have u63 := (R u127 Z3211 127)
  have good : Claims4 f s27505 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4514,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u90 Z910 90),(R (R Z5096 u84 84) u91 91),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u118 Z1962 118),(R Z5556 u107 107),(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z3509,(R (R Z6789 u44 44) u108 108),Z3509,Z3509⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4756 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5183 u84 84) u115 115),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z5636 u124 124),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,⟨Z3758,(R (R Z7049 u44 44) u108 108),Z3758,Z3758⟩⟩,⟨⟨(R u90 Z469 90),(R (R Z4904 u14 14) u84 84),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),(R Z5278 u107 107),(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2638 u52 52) u59 59),Z5732,(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,⟨Z3994,(R Z7446 u28 28),Z3994,Z3994⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4996 u14 14),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1758,(R Z5469 u91 91),Z1758,Z1758⟩,⟨(R u57 Z2945 57),(R (R Z5830 u115 115) u124 124),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4226,(R Z7703 u52 52),Z4226,Z4226⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4606 u107 107),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z976,(R Z5117 u84 84),Z976,Z976⟩,⟨(R u71 Z2012 71),(R Z5575 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3577,(R Z6837 u52 52),Z3577,Z3577⟩⟩,⟨⟨(R u71 Z318 71),(R Z4782 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1183,(R Z5219 u91 91),Z1183,Z1183⟩,⟨(R (R Z2345 u110 110) u125 125),Z5659,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3792,(R Z7192 u28 28),Z3792,Z3792⟩⟩,⟨⟨Z514,(R Z4924 u14 14),Z514,Z514⟩,⟨(R u127 Z1588 127),(R Z5296 u124 124),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2761,(R Z5757 u107 107),Z2761,Z2761⟩,⟨(R Z4056 u14 14),(R Z7512 u28 28),(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5016 u14 14) u115 115),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1815 u107 107) u115 115),(R (R Z5497 u91 91) u124 124),(R (R Z1815 u107 107) u115 115),(R (R Z1815 u107 107) u115 115)⟩,⟨(R u127 (R u123 Z3256 123) 127),(R (R Z5864 u115 115) u124 124),(R u127 (R u123 Z3256 123) 127),(R u127 (R u123 Z3256 123) 127)⟩,⟨(R Z4330 u91 91),(R (R (R Z7750 u28 28) u44 44) u108 108),(R Z4330 u91 91),(R Z4330 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4679,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1067,(R (R Z5136 u84 84) u124 124),Z1067,Z1067⟩,⟨Z2053,(R Z5599 u107 107),Z2053,Z2053⟩,⟨Z3620,Z6909,Z3620,Z3620⟩⟩,⟨⟨(R u7 Z336 7),Z4838,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1229 u84 84),Z5239,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2454,(R Z5682 u115 115),Z2454,Z2454⟩,⟨Z3840,(R Z7246 u52 52),Z3840,Z3840⟩⟩,⟨⟨Z575,(R (R (R Z4957 u14 14) u91 91) u107 107),Z575,Z575⟩,⟨(R Z1653 u94 94),(R Z5423 u91 91),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2829,(R Z5779 u115 115),Z2829,Z2829⟩,⟨(R Z4108 u14 14),Z7581,(R Z4108 u14 14),(R Z4108 u14 14)⟩⟩,⟨⟨Z796,(R Z5039 u14 14),Z796,Z796⟩,⟨(R Z1866 u108 108),(R Z5519 u124 124),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z3372,(R (R Z6435 u44 44) u108 108),Z3372,Z3372⟩,⟨(R Z4403 u115 115),(R Z7801 u52 52),(R Z4403 u115 115),(R Z4403 u115 115)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4722 u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u54 54),(R (R Z5155 u84 84) u124 124),(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2081,(R Z5617 u107 107),Z2081,Z2081⟩,⟨Z3712,(R Z6982 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z368 71),(R Z4873 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1363 u28 28) u59 59),Z5260,(R (R Z1363 u28 28) u59 59),(R (R Z1363 u28 28) u59 59)⟩,⟨Z2560,Z5711,Z2560,Z2560⟩,⟨Z3877,(R (R Z7316 u44 44) u108 108),Z3877,Z3877⟩⟩,⟨⟨Z631,(R (R Z4977 u14 14) u124 124),Z631,Z631⟩,⟨Z1724,(R Z5446 u91 91),Z1724,Z1724⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z5803 u107 107),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4170 u84 84) u115 115),(R Z7633 u28 28),(R (R Z4170 u84 84) u115 115),(R (R Z4170 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5062 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1921,(R Z5537 u115 115),Z1921,Z1921⟩,⟨Z3437,(R Z6647 u52 52),Z3437,Z3437⟩,⟨Z4454,(R (R (R Z7851 u44 44) u52 52) u108 108),Z4454,Z4454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4542,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R Z5103 u84 84),Z926,Z926⟩,⟨(R Z1972 u110 110),(R Z5561 u115 115),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨Z3521,(R Z6796 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z247,(R Z4762 u84 84),Z247,Z247⟩,⟨(R u7 Z1148 7),(R (R Z5188 u84 84) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2210 u44 44) u59 59),(R Z5641 u124 124),(R (R Z2210 u44 44) u59 59),(R (R Z2210 u44 44) u59 59)⟩,⟨Z3762,(R Z7080 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u90 Z478 90),(R (R Z4910 u14 14) u84 84),(R u90 Z478 90),(R u90 Z478 90)⟩,⟨(R u62 Z1509 62),(R Z5282 u107 107),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R (R Z2716 u84 84) u115 115) u124 124),(R Z5738 u115 115),(R (R (R Z2716 u84 84) u115 115) u124 124),(R (R (R Z2716 u84 84) u115 115) u124 124)⟩,⟨Z4010,Z7461,Z4010,Z4010⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5000 u14 14) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1762,(R (R Z5477 u91 91) u107 107),Z1762,Z1762⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z5838 u115 115),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4235 u115 115),(R Z7716 u52 52),(R Z4235 u115 115),(R Z4235 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4631 u115 115),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5121 u84 84),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2019 71),Z5581,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3593,(R Z6854 u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z322 71),Z4815,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1195,Z5225,Z1195,Z1195⟩,⟨Z2403,Z5666,Z2403,Z2403⟩,⟨Z3806,Z7202,Z3806,Z3806⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4928 u14 14) u107 107),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1600 u91 91),(R Z5301 u124 124),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 (R u118 Z2806 118) 126),(R Z5763 u115 115),(R u126 (R u118 Z2806 118) 126),(R u126 (R u118 Z2806 118) 126)⟩,⟨(R Z4070 u14 14),(R (R Z7529 u28 28) u52 52),(R Z4070 u14 14),(R Z4070 u14 14)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5021 u14 14) u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1819,(R (R Z5504 u91 91) u124 124),Z1819,Z1819⟩,⟨Z3319,Z6173,Z3319,Z3319⟩,⟨(R (R Z4350 u91 91) u115 115),(R (R (R Z7759 u28 28) u44 44) u108 108),(R (R Z4350 u91 91) u115 115),(R (R Z4350 u91 91) u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4688 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1074,(R Z5141 u84 84),Z1074,Z1074⟩,⟨Z2067,(R Z5603 u115 115),Z2067,Z2067⟩,⟨Z3645,Z6919,Z3645,Z3645⟩⟩,⟨⟨(R u7 Z340 7),Z4846,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1233 u84 84),Z5243,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z5687,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3859,(R Z7256 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z589,(R (R Z4962 u14 14) u91 91),Z589,Z589⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5427 u91 91),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R Z2849 u63 63),(R Z5784 u124 124),(R Z2849 u63 63),(R Z2849 u63 63)⟩,⟨(R (R Z4116 u14 14) u124 124),(R (R Z7595 u28 28) u52 52),(R (R Z4116 u14 14) u124 124),(R (R Z4116 u14 14) u124 124)⟩⟩,⟨⟨Z800,(R Z5044 u14 14),Z800,Z800⟩,⟨(R Z1870 u108 108),Z5524,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z3382,(R Z6493 u28 28),Z3382,Z3382⟩,⟨(R Z4416 u124 124),(R (R Z7812 u44 44) u108 108),(R Z4416 u124 124),(R Z4416 u124 124)⟩⟩⟩,⟨⟨⟨Z162,(R Z4739 u14 14),Z162,Z162⟩,⟨(R u118 Z1106 118),(R (R Z5162 u84 84) u107 107),(R u118 Z1106 118),(R u118 Z1106 118)⟩,⟨(R u57 Z2093 57),(R Z5621 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3718,(R Z6993 u28 28),Z3718,Z3718⟩⟩,⟨⟨(R u1 Z389 1),(R Z4881 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u90 Z1432 90),Z5264,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2586 u52 52) u54 54),(R Z5717 u107 107),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3895,Z7398,Z3895,Z3895⟩⟩,⟨⟨Z641,(R (R Z4982 u14 14) u107 107),Z641,Z641⟩,⟨Z1731,(R Z5454 u91 91),Z1731,Z1731⟩,⟨Z2911,(R (R Z5808 u107 107) u115 115),Z2911,Z2911⟩,⟨(R Z4180 u84 84),(R Z7647 u28 28),(R Z4180 u84 84),(R Z4180 u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R Z5066 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1925,(R Z5542 u107 107),Z1925,Z1925⟩,⟨Z3469,(R Z6703 u52 52),Z3469,Z3469⟩,(R Z4462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4570 u115 115),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R Z5107 u84 84),Z940,Z940⟩,⟨(R u7 Z1987 7),Z5566,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3528,Z6807,Z3528,Z3528⟩⟩,⟨⟨Z287,Z4773,Z287,Z287⟩,⟨(R u71 Z1163 71),(R Z5210 u91 91),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2310,(R Z5648 u124 124),Z2310,Z2310⟩,⟨Z3778,(R (R (R Z7133 u28 28) u44 44) u108 108),Z3778,Z3778⟩⟩,⟨⟨(R u90 Z483 90),(R (R Z4914 u14 14) u84 84),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨Z1559,(R Z5287 u115 115),Z1559,Z1559⟩,⟨Z2731,(R Z5743 u115 115),Z2731,Z2731⟩,⟨Z4026,(R Z7472 u52 52),Z4026,Z4026⟩⟩,⟨⟨(R u7 Z720 7),(R Z5006 u14 14),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1771,(R Z5485 u91 91),Z1771,Z1771⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R Z5845 u115 115) u124 124),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u59 59) u64 64)⟩,⟨Z4242,(R (R (R Z7728 u44 44) u52 52) u108 108),Z4242,Z4242⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4655 u115 115),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1046,(R (R Z5125 u84 84) u124 124),Z1046,Z1046⟩,⟨Z2033,Z5588,Z2033,Z2033⟩,⟨Z3612,(R (R Z6874 u44 44) u108 108),Z3612,Z3612⟩⟩,⟨⟨(R u71 Z327 71),Z4822,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1202,Z5229,Z1202,Z1202⟩,⟨Z2429,(R Z5670 u124 124),Z2429,Z2429⟩,⟨Z3827,Z7216,Z3827,Z3827⟩⟩,⟨⟨Z546,(R Z4933 u14 14),Z546,Z546⟩,⟨(R (R Z1629 u28 28) u64 64),Z5307,(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨(R u126 (R u118 Z2813 118) 126),Z5768,(R u126 (R u118 Z2813 118) 126),(R u126 (R u118 Z2813 118) 126)⟩,⟨(R Z4082 u14 14),(R (R Z7557 u44 44) u108 108),(R Z4082 u14 14),(R Z4082 u14 14)⟩⟩,⟨⟨Z777,(R (R Z5026 u14 14) u107 107),Z777,Z777⟩,⟨(R (R Z1839 u44 44) u52 52),Z5511,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z3337,(R (R Z6219 u44 44) u108 108),Z3337,Z3337⟩,⟨(R Z4360 u91 91),(R (R (R Z7765 u28 28) u44 44) u108 108),(R Z4360 u91 91),(R Z4360 u91 91)⟩⟩⟩,⟨⟨⟨Z88,(R Z4699 u115 115),Z88,Z88⟩,⟨Z1079,(R Z5145 u84 84),Z1079,Z1079⟩,⟨Z2071,(R Z5608 u107 107),Z2071,Z2071⟩,⟨Z3663,(R (R Z6955 u44 44) u108 108),Z3663,Z3663⟩⟩,⟨⟨(R u7 Z344 7),(R Z4859 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1328 90),Z5248,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5694,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3863,(R Z7270 u52 52),Z3863,Z3863⟩⟩,⟨⟨(R Z598 u108 108),(R Z4967 u14 14),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨(R u1 Z1675 1),(R Z5433 u91 91),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u127 Z2865 127),(R (R Z5791 u107 107) u115 115),(R u127 Z2865 127),(R u127 Z2865 127)⟩,⟨(R Z4138 u84 84),(R (R Z7614 u44 44) u108 108),(R Z4138 u84 84),(R Z4138 u84 84)⟩⟩,⟨⟨Z805,(R (R (R Z5049 u14 14) u115 115) u124 124),Z805,Z805⟩,⟨Z1893,Z5528,Z1893,Z1893⟩,⟨Z3413,(R (R Z6519 u44 44) u108 108),Z3413,Z3413⟩,⟨(R Z4434 u107 107),(R (R Z7823 u44 44) u108 108),(R Z4434 u107 107),(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4744 u14 14),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u118 Z1115 118),(R (R Z5170 u84 84) u124 124),(R u118 Z1115 118),(R u118 Z1115 118)⟩,⟨Z2145,Z5626,Z2145,Z2145⟩,⟨Z3733,(R (R Z6999 u28 28) u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u65 Z415 65),Z4890,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1453,Z5269,Z1453,Z1453⟩,⟨(R u118 Z2605 118),(R Z5722 u107 107),(R u118 Z2605 118),(R u118 Z2605 118)⟩,⟨Z3947,(R Z7409 u52 52),Z3947,Z3947⟩⟩,⟨⟨Z649,(R Z4987 u14 14),Z649,Z649⟩,⟨Z1743,(R Z5458 u91 91),Z1743,Z1743⟩,⟨(R u118 Z2920 118),Z5817,(R u118 Z2920 118),(R u118 Z2920 118)⟩,⟨(R Z4194 u91 91),(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z4194 u91 91),(R Z4194 u91 91)⟩⟩,⟨⟨Z877,(R Z5070 u84 84),Z877,Z877⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5546 u115 115),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3477,(R Z6746 u52 52),Z3477,Z3477⟩,Z4482⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4594 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R (R Z968 u84 84) u91 91) u115 115),(R Z5111 u84 84),(R (R (R Z968 u84 84) u91 91) u115 115),(R (R (R Z968 u84 84) u91 91) u115 115)⟩,⟨(R u7 Z1996 7),(R Z5570 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3546,(R (R Z6825 u44 44) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z295,Z4778,Z295,Z295⟩,⟨(R u71 Z1171 71),(R Z5215 u91 91),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2320 u46 46),Z5655,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3784,(R (R Z7163 u44 44) u108 108),Z3784,Z3784⟩⟩,⟨⟨Z496,(R (R Z4918 u14 14) u84 84),Z496,Z496⟩,⟨(R Z1578 u63 63),Z5292,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2743 u54 54),(R Z5750 u124 124),(R Z2743 u54 54),(R Z2743 u54 54)⟩,⟨(R Z4042 u124 124),(R (R Z7497 u44 44) u108 108),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5010 u14 14) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1788,(R (R Z5492 u91 91) u124 124),Z1788,Z1788⟩,⟨(R u62 Z3183 62),(R (R Z5855 u115 115) u124 124),(R u62 Z3183 62),(R u62 Z3183 62)⟩,⟨(R Z4248 u124 124),(R Z7742 u28 28),(R Z4248 u124 124),(R Z4248 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4668 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1054,(R Z5130 u84 84),Z1054,Z1054⟩,⟨Z2044,(R Z5593 u115 115),Z2044,Z2044⟩,⟨Z3616,(R (R Z6880 u44 44) u108 108),Z3616,Z3616⟩⟩,⟨⟨(R u71 Z331 71),Z4832,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1217,(R Z5233 u124 124),Z1217,Z1217⟩,⟨(R u127 Z2437 127),(R Z5676 u107 107),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3833,(R (R Z7234 u44 44) u108 108),Z3833,Z3833⟩⟩,⟨⟨Z557,(R (R Z4953 u14 14) u91 91),Z557,Z557⟩,⟨Z1637,(R Z5419 u91 91),Z1637,Z1637⟩,⟨(R u118 Z2821 118),(R Z5774 u115 115),(R u118 Z2821 118),(R u118 Z2821 118)⟩,⟨(R Z4100 u14 14),(R Z7564 u52 52),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩,⟨⟨Z788,(R Z5033 u14 14),Z788,Z788⟩,⟨Z1856,Z5515,Z1856,Z1856⟩,⟨Z3352,(R Z6343 u52 52),Z3352,Z3352⟩,⟨Z4384,(R (R Z7787 u44 44) u108 108),Z4384,Z4384⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4704 u115 115) u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1087,(R Z5150 u84 84),Z1087,Z1087⟩,⟨Z2077,(R Z5612 u115 115),Z2077,Z2077⟩,⟨Z3689,(R Z6969 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u71 Z364 71),Z4864,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z5254,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R u57 Z2512 57),(R (R Z5700 u115 115) u124 124),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3873,(R (R Z7283 u44 44) u108 108),Z3873,Z3873⟩⟩,⟨⟨(R Z620 u14 14),(R Z4973 u14 14),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R (R Z1706 u105 105) u113 113),(R (R Z5441 u91 91) u124 124),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2888,(R Z5798 u107 107),Z2888,Z2888⟩,⟨(R Z4150 u84 84),(R (R Z7627 u44 44) u108 108),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩,⟨⟨Z809,(R (R Z5058 u84 84) u91 91),Z809,Z809⟩,⟨Z1911,(R Z5533 u107 107),Z1911,Z1911⟩,⟨Z3425,(R (R (R Z6555 u28 28) u44 44) u108 108),Z3425,Z3425⟩,⟨Z4448,(R (R (R Z7838 u44 44) u52 52) u108 108),Z4448,Z4448⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4749 u14 14) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1132 7),(R (R Z5178 u84 84) u115 115),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2162 u44 44) u46 46),Z5632,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨Z3739,(R (R Z7023 u44 44) u108 108),Z3739,Z3739⟩⟩,⟨⟨(R (R Z461 u14 14) u26 26),(R Z4895 u115 115),(R (R Z461 u14 14) u26 26),(R (R Z461 u14 14) u26 26)⟩,⟨Z1470,Z5273,Z1470,Z1470⟩,⟨Z2632,(R Z5727 u115 115),Z2632,Z2632⟩,⟨(R Z3978 u84 84),(R (R Z7419 u44 44) u108 108),(R Z3978 u84 84),(R Z3978 u84 84)⟩⟩,⟨⟨Z680,(R Z4992 u14 14),Z680,Z680⟩,⟨Z1751,(R (R Z5464 u91 91) u107 107),Z1751,Z1751⟩,⟨(R u57 Z2936 57),Z5824,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4214,(R Z7691 u28 28),Z4214,Z4214⟩⟩,⟨⟨(R u90 Z895 90),(R (R Z5090 u84 84) u91 91),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u118 Z1953 118),(R Z5552 u107 107),(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨Z3500,(R (R Z6775 u44 44) u108 108),Z3500,Z3500⟩,Z4498⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4530,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z913 u84 84),(R (R Z5098 u84 84) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1963,(R (R Z5557 u107 107) u124 124),Z1963,Z1963⟩,⟨Z3512,(R Z6791 u52 52),Z3512,Z3512⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4757 u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1143 7),(R (R Z5184 u84 84) u115 115),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5638 u115 115),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨Z3759,(R Z7051 u52 52),Z3759,Z3759⟩⟩,⟨⟨(R u90 Z472 90),(R (R Z4907 u14 14) u84 84),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5279 u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2704,(R Z5733 u115 115),Z2704,Z2704⟩,⟨Z3998,(R (R (R Z7449 u28 28) u44 44) u108 108),Z3998,Z3998⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4997 u14 14) u115 115),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1759,(R Z5470 u91 91),Z1759,Z1759⟩,⟨(R u57 Z2946 57),Z5832,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4228,(R (R Z7708 u44 44) u108 108),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4610 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z982,(R (R Z5118 u84 84) u107 107),Z982,Z982⟩,⟨(R u71 Z2013 71),(R Z5577 u115 115),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3579,(R (R (R Z6844 u28 28) u44 44) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u71 Z319 71),(R Z4809 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1189,(R (R Z5220 u91 91) u124 124),Z1189,Z1189⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R Z5661 u124 124),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,⟨Z3801,Z7195,Z3801,Z3801⟩⟩,⟨⟨Z515,(R Z4925 u14 14),Z515,Z515⟩,⟨(R u127 Z1589 127),(R Z5298 u115 115),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z5758 u107 107),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,⟨(R (R Z4062 u14 14) u91 91),(R (R Z7518 u44 44) u108 108),(R (R Z4062 u14 14) u91 91),(R (R Z4062 u14 14) u91 91)⟩⟩,⟨⟨(R u71 Z746 71),(R Z5017 u14 14),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1816 u107 107) u115 115),(R (R Z5499 u91 91) u115 115),(R (R Z1816 u107 107) u115 115),(R (R Z1816 u107 107) u115 115)⟩,⟨(R u127 Z3257 127),(R (R Z5866 u115 115) u124 124),(R u127 Z3257 127),(R u127 Z3257 127)⟩,⟨(R (R Z4334 u91 91) u107 107),(R (R Z7752 u28 28) u52 52),(R (R Z4334 u91 91) u107 107),(R (R Z4334 u91 91) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4680,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1070,(R Z5138 u84 84),Z1070,Z1070⟩,⟨Z2058,Z5600,Z2058,Z2058⟩,⟨Z3633,Z6911,Z3633,Z3633⟩⟩,⟨⟨(R u7 Z337 7),Z4839,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1230 u84 84),Z5240,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2463,Z5683,Z2463,Z2463⟩,⟨Z3841,(R Z7252 u28 28),Z3841,Z3841⟩⟩,⟨⟨Z583,(R (R Z4959 u14 14) u91 91),Z583,Z583⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5424 u91 91),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2832,(R Z5780 u115 115),Z2832,Z2832⟩,⟨(R Z4110 u14 14),(R (R Z7584 u44 44) u108 108),(R Z4110 u14 14),(R Z4110 u14 14)⟩⟩,⟨⟨Z797,(R (R Z5040 u14 14) u124 124),Z797,Z797⟩,⟨Z1867,Z5521,Z1867,Z1867⟩,⟨Z3373,(R Z6441 u52 52),Z3373,Z3373⟩,⟨(R Z4404 u115 115),(R (R Z7804 u44 44) u108 108),(R Z4404 u115 115),(R Z4404 u115 115)⟩⟩⟩,⟨⟨⟨Z155,(R Z4724 u124 124),Z155,Z155⟩,⟨(R Z1102 u54 54),(R (R Z5157 u84 84) u107 107),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z2082,(R Z5618 u107 107),Z2082,Z2082⟩,⟨Z3713,Z6987,Z3713,Z3713⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4874 u107 107) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1364 u28 28) u59 59),Z5261,(R (R Z1364 u28 28) u59 59),(R (R Z1364 u28 28) u59 59)⟩,⟨(R (R Z2581 u52 52) u54 54),Z5713,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3878,(R (R Z7328 u44 44) u108 108),Z3878,Z3878⟩⟩,⟨⟨Z632,(R Z4979 u14 14),Z632,Z632⟩,⟨Z1726,(R Z5448 u91 91),Z1726,Z1726⟩,⟨(R u118 Z2905 118),(R Z5804 u107 107),(R u118 Z2905 118),(R u118 Z2905 118)⟩,⟨(R (R Z4172 u84 84) u115 115),Z7635,(R (R Z4172 u84 84) u115 115),(R (R Z4172 u84 84) u115 115)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5063 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1922,Z5538,Z1922,Z1922⟩,⟨Z3439,(R (R Z6675 u44 44) u108 108),Z3439,Z3439⟩,Z4455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4548 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z932,(R Z5104 u84 84),Z932,Z932⟩,⟨(R u7 Z1981 7),Z5562,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3522,(R (R Z6802 u44 44) u108 108),Z3522,Z3522⟩⟩,⟨⟨Z263,(R Z4764 u84 84),Z263,Z263⟩,⟨(R u7 Z1149 7),(R (R Z5190 u84 84) u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2212 u44 44) u59 59),(R Z5643 u115 115),(R (R Z2212 u44 44) u59 59),(R (R Z2212 u44 44) u59 59)⟩,⟨Z3763,(R Z7105 u52 52),Z3763,Z3763⟩⟩,⟨⟨Z479,(R (R Z4911 u14 14) u84 84),Z479,Z479⟩,⟨(R u62 Z1515 62),(R (R Z5283 u107 107) u124 124),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R (R (R Z2717 u84 84) u115 115) u124 124),Z5739,(R (R (R Z2717 u84 84) u115 115) u124 124),(R (R (R Z2717 u84 84) u115 115) u124 124)⟩,⟨Z4011,(R (R Z7464 u44 44) u108 108),Z4011,Z4011⟩⟩,⟨⟨(R u7 Z714 7),(R Z5002 u14 14),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1763,(R (R (R Z5479 u91 91) u107 107) u124 124),Z1763,Z1763⟩,⟨(R u62 (R u57 Z2971 57) 62),Z5839,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨Z4237,(R (R Z7719 u44 44) u108 108),Z4237,Z4237⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4644 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,(R (R Z5122 u84 84) u115 115),Z1023,Z1023⟩,⟨(R u71 Z2021 71),(R Z5582 u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3594,(R (R Z6859 u44 44) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R u71 Z324 71),Z4816,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1197,(R Z5226 u107 107),Z1197,Z1197⟩,⟨Z2406,(R Z5667 u115 115),Z2406,Z2406⟩,⟨Z3808,Z7204,Z3808,Z3808⟩⟩,⟨⟨(R (R Z543 u91 91) u107 107),(R Z4930 u14 14),(R (R Z543 u91 91) u107 107),(R (R Z543 u91 91) u107 107)⟩,⟨Z1606,(R Z5303 u115 115),Z1606,Z1606⟩,⟨(R u126 (R u118 Z2807 118) 126),Z5764,(R u126 (R u118 Z2807 118) 126),(R u126 (R u118 Z2807 118) 126)⟩,⟨(R Z4076 u14 14),Z7547,(R Z4076 u14 14),(R Z4076 u14 14)⟩⟩,⟨⟨Z758,(R (R Z5022 u14 14) u107 107),Z758,Z758⟩,⟨Z1822,(R (R Z5506 u91 91) u124 124),Z1822,Z1822⟩,⟨Z3321,(R Z6195 u28 28),Z3321,Z3321⟩,⟨(R Z4354 u91 91),(R (R Z7761 u28 28) u52 52),(R Z4354 u91 91),(R Z4354 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4694 u115 115),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1076,(R Z5142 u84 84),Z1076,Z1076⟩,⟨Z2068,Z5604,Z2068,Z2068⟩,⟨Z3649,Z6923,Z3649,Z3649⟩⟩,⟨⟨(R u7 Z341 7),Z4849,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1234 u84 84),Z5244,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2489,Z5689,Z2489,Z2489⟩,⟨Z3860,Z7266,Z3860,Z3860⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4963 u14 14) u91 91),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1659,(R Z5428 u91 91),Z1659,Z1659⟩,⟨(R u127 Z2853 127),(R Z5786 u124 124),(R u127 Z2853 127),(R u127 Z2853 127)⟩,⟨(R Z4122 u84 84),(R (R Z7601 u44 44) u108 108),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨Z801,(R (R Z5045 u14 14) u124 124),Z801,Z801⟩,⟨Z1871,Z5525,Z1871,Z1871⟩,⟨Z3384,(R Z6495 u28 28),Z3384,Z3384⟩,⟨Z4422,(R (R (R Z7813 u44 44) u52 52) u108 108),Z4422,Z4422⟩⟩⟩,⟨⟨⟨Z163,(R Z4740 u14 14),Z163,Z163⟩,⟨Z1108,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1108,Z1108⟩,⟨(R u57 Z2095 57),(R Z5622 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3719,(R Z6995 u28 28),Z3719,Z3719⟩⟩,⟨⟨(R u1 Z392 1),Z4883,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1445 u84 84) u91 91) u124 124),Z5265,(R (R (R Z1445 u84 84) u91 91) u124 124),(R (R (R Z1445 u84 84) u91 91) u124 124)⟩,⟨(R u118 Z2598 118),(R Z5719 u107 107),(R u118 Z2598 118),(R u118 Z2598 118)⟩,⟨Z3923,Z7400,Z3923,Z3923⟩⟩,⟨⟨Z644,(R Z4984 u14 14),Z644,Z644⟩,⟨Z1735,(R (R Z5455 u91 91) u107 107),Z1735,Z1735⟩,⟨Z2914,(R (R (R Z5809 u107 107) u115 115) u124 124),Z2914,Z2914⟩,⟨(R (R Z4182 u84 84) u124 124),(R (R Z7650 u28 28) u52 52),(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5067 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1928,Z5543,Z1928,Z1928⟩,⟨Z3470,(R (R Z6727 u44 44) u108 108),Z3470,Z3470⟩,Z4470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4578,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z943,(R Z5108 u84 84),Z943,Z943⟩,⟨(R u7 Z1990 7),(R Z5567 u115 115),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3530,(R Z6808 u28 28),Z3530,Z3530⟩⟩,⟨⟨Z288,Z4774,Z288,Z288⟩,⟨(R u71 Z1165 71),(R Z5211 u91 91),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2316 u46 46),(R Z5650 u124 124),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3780,(R (R Z7148 u44 44) u108 108),Z3780,Z3780⟩⟩,⟨⟨(R u90 Z485 90),(R (R Z4915 u14 14) u84 84),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1564,Z5288,Z1564,Z1564⟩,⟨Z2735,(R Z5744 u115 115),Z2735,Z2735⟩,⟨(R Z4030 u115 115),(R (R Z7479 u44 44) u108 108),(R Z4030 u115 115),(R Z4030 u115 115)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5007 u14 14) u115 115),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1773,(R (R Z5486 u91 91) u124 124),Z1773,Z1773⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z5848 u124 124),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,⟨Z4244,(R (R Z7729 u44 44) u108 108),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4658,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1049,(R Z5127 u84 84),Z1049,Z1049⟩,⟨Z2036,(R Z5589 u107 107),Z2036,Z2036⟩,⟨Z3613,(R Z6876 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z328 71),Z4823,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1203,(R Z5230 u115 115),Z1203,Z1203⟩,⟨(R u127 Z2430 127),(R Z5672 u107 107),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3828,(R Z7217 u28 28),Z3828,Z3828⟩⟩,⟨⟨Z547,(R Z4934 u14 14),Z547,Z547⟩,⟨(R Z1630 u64 64),(R Z5308 u124 124),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u126 (R u118 Z2815 118) 126),(R Z5769 u115 115),(R u126 (R u118 Z2815 118) 126),(R u126 (R u118 Z2815 118) 126)⟩,⟨(R (R Z4086 u14 14) u107 107),(R Z7559 u52 52),(R (R Z4086 u14 14) u107 107),(R (R Z4086 u14 14) u107 107)⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z5027 u14 14) u107 107) u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R (R Z1843 u44 44) u52 52),(R Z5512 u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨Z3339,(R Z6227 u52 52),Z3339,Z3339⟩,⟨(R (R Z4362 u91 91) u124 124),(R (R Z7766 u28 28) u52 52),(R (R Z4362 u91 91) u124 124),(R (R Z4362 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4700 u115 115),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1081,(R (R Z5146 u84 84) u124 124),Z1081,Z1081⟩,⟨Z2073,Z5609,Z2073,Z2073⟩,⟨Z3672,(R Z6957 u52 52),Z3672,Z3672⟩⟩,⟨⟨(R u71 Z361 71),Z4860,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R Z5249 u107 107),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1336 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R Z2505 u108 108) u128 128),Z5695,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3864,(R (R Z7274 u44 44) u108 108),Z3864,Z3864⟩⟩,⟨⟨Z599,(R Z4969 u14 14),Z599,Z599⟩,⟨(R u65 Z1689 65),(R Z5437 u91 91),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u127 Z2866 127),(R Z5793 u107 107),(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨(R Z4140 u84 84),(R (R Z7619 u44 44) u108 108),(R Z4140 u84 84),(R Z4140 u84 84)⟩⟩,⟨⟨Z806,(R Z5051 u14 14),Z806,Z806⟩,⟨Z1899,Z5529,Z1899,Z1899⟩,⟨Z3415,(R Z6525 u52 52),Z3415,Z3415⟩,⟨Z4438,(R (R Z7827 u44 44) u108 108),Z4438,Z4438⟩⟩⟩,⟨⟨⟨Z189,(R Z4745 u14 14),Z189,Z189⟩,⟨(R u118 Z1118 118),(R Z5172 u84 84),(R u118 Z1118 118),(R u118 Z1118 118)⟩,⟨(R (R Z2157 u44 44) u46 46),Z5628,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨Z3735,Z7003,Z3735,Z3735⟩⟩,⟨⟨(R u65 Z418 65),Z4891,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,Z5270,Z1461,Z1461⟩,⟨(R (R Z2610 u113 113) u122 122),(R (R Z5723 u107 107) u124 124),(R (R Z2610 u113 113) u122 122),(R (R Z2610 u113 113) u122 122)⟩,⟨(R Z3974 u14 14),Z7412,(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩,⟨⟨Z650,(R Z4988 u14 14),Z650,Z650⟩,⟨Z1746,(R Z5460 u91 91),Z1746,Z1746⟩,⟨Z2923,Z5819,Z2923,Z2923⟩,⟨Z4200,(R Z7688 u28 28),Z4200,Z4200⟩⟩,⟨⟨Z880,(R (R Z5071 u84 84) u124 124),Z880,Z880⟩,⟨(R (R Z1948 u46 46) u54 54),Z5547,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3488,Z6753,Z3488,Z3488⟩,Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4598 u107 107),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z969 u91 91) u115 115),(R Z5112 u84 84),(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u7 Z1997 7),(R Z5572 u115 115),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3547,(R Z6827 u52 52),Z3547,Z3547⟩⟩,⟨⟨Z296,(R Z4779 u115 115),Z296,Z296⟩,⟨(R u71 Z1172 71),(R Z5216 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2336,Z5656,Z2336,Z2336⟩,⟨Z3786,(R Z7165 u52 52),Z3786,Z3786⟩⟩,⟨⟨Z499,(R (R (R Z4919 u14 14) u84 84) u124 124),Z499,Z499⟩,⟨Z1581,(R Z5293 u115 115),Z1581,Z1581⟩,⟨(R Z2744 u54 54),(R Z5754 u107 107),(R Z2744 u54 54),(R Z2744 u54 54)⟩,⟨(R Z4044 u124 124),(R Z7499 u52 52),(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5012 u14 14) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1792,(R (R Z5494 u91 91) u115 115),Z1792,Z1792⟩,⟨(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),Z5857,(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64),(R (R u62 (R (R Z3194 u46 46) u54 54) 62) u64 64)⟩,⟨(R Z4316 u91 91),(R Z7743 u28 28),(R Z4316 u91 91),(R Z4316 u91 91)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4674 u115 115),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1058,(R Z5131 u84 84),Z1058,Z1058⟩,⟨Z2046,Z5594,Z2046,Z2046⟩,⟨Z3617,(R Z6881 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z332 71),Z4834,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1222,Z5236,Z1222,Z1222⟩,⟨(R u127 Z2441 127),(R (R Z5678 u107 107) u124 124),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3835,(R Z7236 u52 52),Z3835,Z3835⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4954 u14 14) u91 91),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1638,(R Z5420 u91 91),Z1638,Z1638⟩,⟨Z2825,Z5775,Z2825,Z2825⟩,⟨(R (R Z4102 u14 14) u115 115),(R Z7568 u28 28),(R (R Z4102 u14 14) u115 115),(R (R Z4102 u14 14) u115 115)⟩⟩,⟨⟨Z790,(R (R Z5034 u14 14) u124 124),Z790,Z790⟩,⟨Z1860,(R Z5516 u115 115),Z1860,Z1860⟩,⟨Z3353,Z6405,Z3353,Z3353⟩,⟨(R Z4386 u107 107),(R (R (R Z7792 u44 44) u52 52) u108 108),(R Z4386 u107 107),(R Z4386 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4710,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1088,(R Z5151 u84 84),Z1088,Z1088⟩,⟨Z2078,Z5613,Z2078,Z2078⟩,⟨Z3707,Z6974,Z3707,Z3707⟩⟩,⟨⟨(R u71 Z365 71),Z4865,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1353,(R Z5256 u124 124),Z1353,Z1353⟩,⟨(R u57 Z2518 57),(R Z5703 u124 124),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3874,(R (R Z7287 u44 44) u108 108),Z3874,Z3874⟩⟩,⟨⟨Z625,(R (R Z4974 u14 14) u115 115),Z625,Z625⟩,⟨Z1712,(R Z5443 u91 91),Z1712,Z1712⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z5799 u107 107),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R (R Z4154 u84 84) u107 107),(R (R (R Z7628 u44 44) u52 52) u108 108),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨Z810,(R Z5059 u84 84),Z810,Z810⟩,⟨Z1914,Z5534,Z1914,Z1914⟩,⟨Z3428,(R (R Z6563 u28 28) u52 52),Z3428,Z3428⟩,⟨(R Z4450 u115 115),(R (R Z7843 u44 44) u108 108),(R Z4450 u115 115),(R Z4450 u115 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4751 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5179 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R Z5633 u115 115),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3741,(R (R Z7027 u44 44) u108 108),Z3741,Z3741⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4896 u115 115) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1472,Z5274,Z1472,Z1472⟩,⟨(R (R Z2634 u52 52) u59 59),Z5728,(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,⟨(R Z3979 u84 84),(R Z7421 u52 52),(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨Z683,(R (R Z4993 u14 14) u107 107),Z683,Z683⟩,⟨Z1752,(R Z5465 u91 91),Z1752,Z1752⟩,⟨(R u57 Z2942 57),Z5825,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z4216,(R Z7692 u28 28),Z4216,Z4216⟩⟩,⟨⟨(R u90 Z899 90),(R (R Z5091 u84 84) u91 91),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u118 Z1956 118),(R Z5553 u107 107),(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨Z3501,Z6779,Z3501,Z3501⟩,Z4502⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4534 u115 115),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,(R (R (R Z5100 u84 84) u91 91) u124 124),Z919,Z919⟩,⟨(R u118 Z1966 118),Z5559,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z3515,Z6794,Z3515,Z3515⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4758 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5185 u84 84) u115 115) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2204,Z5639,Z2204,Z2204⟩,⟨Z3760,Z7075,Z3760,Z3760⟩⟩,⟨⟨Z473,(R (R Z4908 u14 14) u84 84),Z473,Z473⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R Z5280 u107 107) u115 115),(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2713 u115 115) u124 124),Z5735,(R (R Z2713 u115 115) u124 124),(R (R Z2713 u115 115) u124 124)⟩,⟨Z4002,(R (R Z7451 u28 28) u52 52),Z4002,Z4002⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4998 u14 14),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1760,(R (R Z5471 u91 91) u124 124),Z1760,Z1760⟩,⟨(R (R u57 Z2948 57) u59 59),(R Z5833 u124 124),(R (R u57 Z2948 57) u59 59),(R (R u57 Z2948 57) u59 59)⟩,⟨Z4230,(R Z7710 u52 52),Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4614 u107 107) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5119 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z5578 u115 115),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3589,(R (R Z6846 u28 28) u52 52),Z3589,Z3589⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4811 u91 91) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1191,Z5223,Z1191,Z1191⟩,⟨Z2401,(R Z5663 u107 107),Z2401,Z2401⟩,⟨Z3803,(R (R Z7198 u44 44) u108 108),Z3803,Z3803⟩⟩,⟨⟨Z518,(R Z4926 u14 14),Z518,Z518⟩,⟨(R u127 Z1594 127),Z5299,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 (R u118 Z2800 118) 126),(R (R Z5759 u107 107) u124 124),(R u126 (R u118 Z2800 118) 126),(R u126 (R u118 Z2800 118) 126)⟩,⟨(R (R Z4064 u14 14) u91 91),(R Z7520 u52 52),(R (R Z4064 u14 14) u91 91),(R (R Z4064 u14 14) u91 91)⟩⟩,⟨⟨(R u71 Z748 71),(R Z5018 u14 14),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1817 u107 107) u115 115),(R (R (R Z5501 u91 91) u115 115) u124 124),(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5869 u124 124),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨(R Z4342 u91 91),(R Z7754 u28 28),(R Z4342 u91 91),(R Z4342 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4682,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1072,(R (R Z5139 u84 84) u107 107),Z1072,Z1072⟩,⟨Z2061,Z5601,Z2061,Z2061⟩,⟨Z3642,Z6912,Z3642,Z3642⟩⟩,⟨⟨(R u7 Z338 7),Z4842,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1231 u84 84),Z5241,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z5684,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3854,(R (R (R Z7253 u28 28) u44 44) u108 108),Z3854,Z3854⟩⟩,⟨⟨Z584,(R (R Z4960 u14 14) u91 91),Z584,Z584⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5425 u91 91),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2837,(R (R Z5781 u115 115) u124 124),Z2837,Z2837⟩,⟨(R Z4112 u14 14),(R Z7586 u52 52),(R Z4112 u14 14),(R Z4112 u14 14)⟩⟩,⟨⟨Z798,(R (R Z5042 u14 14) u115 115),Z798,Z798⟩,⟨(R Z1868 u108 108),Z5522,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z3375,(R Z6443 u52 52),Z3375,Z3375⟩,⟨Z4408,(R (R Z7808 u44 44) u108 108),Z4408,Z4408⟩⟩⟩,⟨⟨⟨Z158,(R (R Z4733 u14 14) u84 84),Z158,Z158⟩,⟨Z1103,(R (R Z5159 u84 84) u107 107),Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z5619 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3715,(R (R Z6988 u44 44) u108 108),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z370 71),Z4877,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R Z1365 u28 28) u59 59),Z5262,(R (R Z1365 u28 28) u59 59),(R (R Z1365 u28 28) u59 59)⟩,⟨(R (R Z2582 u52 52) u54 54),Z5714,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3879,(R (R Z7349 u44 44) u108 108),Z3879,Z3879⟩⟩,⟨⟨Z635,(R Z4980 u14 14),Z635,Z635⟩,⟨Z1729,(R Z5450 u91 91),Z1729,Z1729⟩,⟨(R u118 Z2908 118),(R (R Z5805 u107 107) u124 124),(R u118 Z2908 118),(R u118 Z2908 118)⟩,⟨(R Z4176 u84 84),(R (R Z7639 u44 44) u108 108),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩,⟨⟨Z833,(R (R Z5064 u84 84) u107 107),Z833,Z833⟩,⟨Z1923,Z5539,Z1923,Z1923⟩,⟨Z3445,(R (R Z6691 u44 44) u108 108),Z3445,Z3445⟩,Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4555 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z935,(R Z5105 u84 84),Z935,Z935⟩,⟨(R u7 Z1984 7),Z5563,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3524,(R Z6804 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4766 u84 84) u124 124),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u71 Z1158 71),(R Z5208 u91 91),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2213 u44 44) u59 59),(R (R Z5645 u115 115) u124 124),(R (R Z2213 u44 44) u59 59),(R (R Z2213 u44 44) u59 59)⟩,⟨Z3775,(R (R Z7124 u44 44) u108 108),Z3775,Z3775⟩⟩,⟨⟨(R u90 Z480 90),(R (R (R Z4912 u14 14) u84 84) u107 107),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨Z1553,Z5285,Z1553,Z1553⟩,⟨(R (R Z2718 u84 84) u124 124),Z5740,(R (R Z2718 u84 84) u124 124),(R (R Z2718 u84 84) u124 124)⟩,⟨(R Z4014 u107 107),Z7469,(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5003 u14 14) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1764,(R Z5482 u91 91),Z1764,Z1764⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),Z5840,(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u59 59) u64 64)⟩,⟨Z4238,(R (R Z7723 u44 44) u108 108),Z4238,Z4238⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4650,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1032,(R Z5123 u84 84),Z1032,Z1032⟩,⟨(R u71 Z2022 71),(R Z5584 u124 124),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3596,(R (R Z6865 u44 44) u108 108),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z325 71),Z4819,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1200,Z5227,Z1200,Z1200⟩,⟨Z2408,Z5668,Z2408,Z2408⟩,⟨Z3823,(R (R Z7211 u44 44) u108 108),Z3823,Z3823⟩⟩,⟨⟨(R (R Z544 u91 91) u107 107),(R Z4931 u14 14),(R (R Z544 u91 91) u107 107),(R (R Z544 u91 91) u107 107)⟩,⟨Z1620,(R Z5304 u115 115),Z1620,Z1620⟩,⟨(R u126 (R u118 Z2809 118) 126),Z5765,(R u126 (R u118 Z2809 118) 126),(R u126 (R u118 Z2809 118) 126)⟩,⟨(R Z4078 u14 14),(R (R Z7548 u44 44) u108 108),(R Z4078 u14 14),(R Z4078 u14 14)⟩⟩,⟨⟨Z764,(R (R Z5023 u14 14) u107 107),Z764,Z764⟩,⟨Z1825,Z5509,Z1825,Z1825⟩,⟨Z3326,Z6209,Z3326,Z3326⟩,⟨(R Z4356 u91 91),(R (R (R Z7763 u28 28) u44 44) u108 108),(R Z4356 u91 91),(R Z4356 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4695 u115 115),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1077,(R (R Z5143 u84 84) u115 115),Z1077,Z1077⟩,⟨Z2069,Z5605,Z2069,Z2069⟩,⟨Z3653,Z6939,Z3653,Z3653⟩⟩,⟨⟨(R u7 Z342 7),Z4856,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1248 57),(R Z5245 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z5691 u124 124),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3861,Z7267,Z3861,Z3861⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4964 u14 14) u91 91) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u1 Z1663 1),(R (R Z5429 u91 91) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u127 Z2859 127),(R Z5789 u107 107),(R u127 Z2859 127),(R u127 Z2859 127)⟩,⟨(R (R Z4130 u84 84) u91 91),(R Z7603 u52 52),(R (R Z4130 u84 84) u91 91),(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨Z803,(R (R Z5047 u14 14) u115 115),Z803,Z803⟩,⟨Z1879,Z5526,Z1879,Z1879⟩,⟨Z3385,Z6509,Z3385,Z3385⟩,⟨Z4426,(R Z7815 u52 52),Z4426,Z4426⟩⟩⟩,⟨⟨⟨Z164,(R Z4741 u14 14),Z164,Z164⟩,⟨(R u118 Z1109 118),(R Z5166 u84 84),(R u118 Z1109 118),(R u118 Z1109 118)⟩,⟨(R u57 Z2099 57),(R (R Z5623 u107 107) u124 124),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3721,(R Z6996 u28 28),Z3721,Z3721⟩⟩,⟨⟨(R u1 Z398 1),(R Z4887 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1449,(R Z5266 u124 124),Z1449,Z1449⟩,⟨(R u118 Z2599 118),(R (R Z5720 u107 107) u115 115),(R u118 Z2599 118),(R u118 Z2599 118)⟩,⟨Z3927,Z7404,Z3927,Z3927⟩⟩,⟨⟨Z646,(R Z4985 u14 14),Z646,Z646⟩,⟨Z1740,(R Z5456 u91 91),Z1740,Z1740⟩,⟨(R u118 Z2916 118),(R (R Z5812 u107 107) u124 124),(R u118 Z2916 118),(R u118 Z2916 118)⟩,⟨(R (R Z4184 u84 84) u124 124),(R (R Z7663 u44 44) u108 108),(R (R Z4184 u84 84) u124 124),(R (R Z4184 u84 84) u124 124)⟩⟩,⟨⟨Z864,(R (R Z5068 u84 84) u115 115),Z864,Z864⟩,⟨Z1931,Z5544,Z1931,Z1931⟩,⟨Z3471,(R Z6729 u52 52),Z3471,Z3471⟩,Z4474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4582 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5109 u84 84),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),Z5568,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3531,(R (R Z6814 u44 44) u108 108),Z3531,Z3531⟩⟩,⟨⟨Z293,(R Z4775 u107 107),Z293,Z293⟩,⟨(R u71 Z1167 71),(R Z5212 u91 91),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2318 u46 46),Z5653,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3782,(R Z7150 u52 52),Z3782,Z3782⟩⟩,⟨⟨(R u90 Z486 90),(R (R (R Z4916 u14 14) u84 84) u115 115),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1565,Z5289,Z1565,Z1565⟩,⟨(R Z2740 u54 54),(R (R Z5745 u115 115) u124 124),(R Z2740 u54 54),(R Z2740 u54 54)⟩,⟨Z4034,(R (R (R Z7484 u44 44) u52 52) u108 108),Z4034,Z4034⟩⟩,⟨⟨(R u7 Z723 7),(R Z5008 u14 14),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1782,(R Z5488 u91 91),Z1782,Z1782⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z5850 u124 124),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,⟨(R Z4245 u124 124),(R (R (R Z7737 u28 28) u44 44) u108 108),(R Z4245 u124 124),(R Z4245 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4662,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1050,(R Z5128 u84 84),Z1050,Z1050⟩,⟨Z2041,Z5590,Z2041,Z2041⟩,⟨Z3614,(R (R Z6878 u44 44) u108 108),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z329 71),(R Z4824 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1207,Z5231,Z1207,Z1207⟩,⟨Z2431,(R Z5674 u107 107),Z2431,Z2431⟩,⟨Z3829,(R (R Z7223 u44 44) u108 108),Z3829,Z3829⟩⟩,⟨⟨Z548,(R (R Z4935 u14 14) u124 124),Z548,Z548⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5310 u124 124),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u126 (R u118 Z2816 118) 126),Z5770,(R u126 (R u118 Z2816 118) 126),(R u126 (R u118 Z2816 118) 126)⟩,⟨(R Z4098 u14 14),Z7560,(R Z4098 u14 14),(R Z4098 u14 14)⟩⟩,⟨⟨(R Z780 u14 14),(R Z5030 u14 14),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1851,Z5513,Z1851,Z1851⟩,⟨Z3341,(R Z6255 u28 28),Z3341,Z3341⟩,⟨(R (R Z4364 u91 91) u124 124),(R (R Z7768 u28 28) u52 52),(R (R Z4364 u91 91) u124 124),(R (R Z4364 u91 91) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4702 u115 115) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,(R (R Z5148 u84 84) u107 107),Z1082,Z1082⟩,⟨Z2074,Z5610,Z2074,Z2074⟩,⟨Z3675,(R Z6961 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u71 Z362 71),Z4861,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),Z5250,(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u89 89) 90) u94 94) u122 122)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z5696 u124 124),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3866,(R Z7276 u52 52),Z3866,Z3866⟩⟩,⟨⟨Z615,(R (R Z4970 u14 14) u107 107),Z615,Z615⟩,⟨(R u65 Z1692 65),(R Z5439 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2874 u115 115),(R (R Z5794 u107 107) u124 124),(R Z2874 u115 115),(R Z2874 u115 115)⟩,⟨(R Z4142 u84 84),(R (R Z7623 u44 44) u108 108),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨Z807,(R (R Z5052 u14 14) u124 124),Z807,Z807⟩,⟨Z1905,(R Z5530 u124 124),Z1905,Z1905⟩,⟨Z3417,(R Z6527 u52 52),Z3417,Z3417⟩,⟨Z4442,(R (R (R Z7828 u44 44) u52 52) u108 108),Z4442,Z4442⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4747 u14 14),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u118 Z1121 118),(R (R Z5173 u84 84) u115 115),(R u118 Z1121 118),(R u118 Z1121 118)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5629,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3737,(R (R Z7012 u44 44) u108 108),Z3737,Z3737⟩⟩,⟨⟨(R u65 Z424 65),(R Z4892 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1464,Z5271,Z1464,Z1464⟩,⟨Z2625,Z5725,Z2625,Z2625⟩,⟨(R Z3975 u14 14),(R Z7413 u28 28),(R Z3975 u14 14),(R Z3975 u14 14)⟩⟩,⟨⟨Z651,(R (R Z4989 u14 14) u124 124),Z651,Z651⟩,⟨Z1749,(R Z5461 u91 91),Z1749,Z1749⟩,⟨(R Z2929 u128 128),(R Z5821 u124 124),(R Z2929 u128 128),(R Z2929 u128 128)⟩,⟨Z4202,(R Z7689 u28 28),Z4202,Z4202⟩⟩,⟨⟨(R Z885 u26 26),(R (R Z5088 u84 84) u91 91),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5548,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3489,(R (R Z6760 u44 44) u108 108),Z3489,Z3489⟩,Z4490⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4602 u107 107) u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z971,(R (R Z5113 u84 84) u124 124),Z971,Z971⟩,⟨(R u71 Z2007 71),Z5573,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3572,(R Z6829 u28 28),Z3572,Z3572⟩⟩,⟨⟨Z298,Z4780,Z298,Z298⟩,⟨(R u71 Z1174 71),(R (R Z5217 u91 91) u115 115),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),Z5657,(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,⟨Z3787,(R (R Z7167 u44 44) u108 108),Z3787,Z3787⟩⟩,⟨⟨Z500,(R (R Z4922 u14 14) u91 91),Z500,Z500⟩,⟨Z1582,Z5294,Z1582,Z1582⟩,⟨(R u118 Z2748 118),(R Z5755 u107 107),(R u118 Z2748 118),(R u118 Z2748 118)⟩,⟨(R (R Z4050 u14 14) u84 84),(R (R Z7508 u44 44) u108 108),(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨(R u71 Z740 71),(R Z5013 u14 14),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1813 u107 107),(R Z5495 u91 91),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u127 (R u123 Z3254 123) 127),(R Z5858 u124 124),(R u127 (R u123 Z3254 123) 127),(R u127 (R u123 Z3254 123) 127)⟩,⟨(R Z4318 u91 91),(R (R (R Z7744 u28 28) u44 44) u108 108),(R Z4318 u91 91),(R Z4318 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4675 u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1060,(R Z5132 u84 84),Z1060,Z1060⟩,⟨Z2047,(R Z5596 u124 124),Z2047,Z2047⟩,⟨Z3618,Z6901,Z3618,Z3618⟩⟩,⟨⟨(R u71 Z333 71),Z4835,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1223,Z5237,Z1223,Z1223⟩,⟨(R u127 Z2443 127),Z5680,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3837,(R Z7238 u28 28),Z3837,Z3837⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z4955 u14 14) u91 91),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1640,(R Z5421 u91 91),Z1640,Z1640⟩,⟨Z2826,Z5776,Z2826,Z2826⟩,⟨(R (R Z4103 u14 14) u115 115),(R Z7576 u52 52),(R (R Z4103 u14 14) u115 115),(R (R Z4103 u14 14) u115 115)⟩⟩,⟨⟨Z791,(R Z5036 u14 14),Z791,Z791⟩,⟨Z1863,Z5517,Z1863,Z1863⟩,⟨Z3355,Z6407,Z3355,Z3355⟩,⟨(R Z4388 u107 107),(R (R Z7793 u44 44) u108 108),(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4714 u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1093,(R Z5153 u84 84),Z1093,Z1093⟩,⟨Z2079,Z5614,Z2079,Z2079⟩,⟨Z3708,(R (R Z6978 u44 44) u108 108),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z366 71),(R Z4866 u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1355,Z5258,Z1355,Z1355⟩,⟨(R u57 Z2524 57),(R Z5705 u124 124),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3875,(R (R (R Z7288 u44 44) u52 52) u108 108),Z3875,Z3875⟩⟩,⟨⟨Z628,(R Z4975 u14 14),Z628,Z628⟩,⟨Z1718,(R Z5444 u91 91),Z1718,Z1718⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5800 u107 107) u124 124),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4162 u84 84),(R Z7630 u52 52),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩,⟨⟨Z811,(R Z5060 u84 84),Z811,Z811⟩,⟨Z1919,Z5535,Z1919,Z1919⟩,⟨Z3430,(R (R Z6587 u44 44) u108 108),Z3430,Z3430⟩,⟨(R Z4452 u115 115),(R (R (R Z7844 u44 44) u52 52) u108 108),(R Z4452 u115 115),(R Z4452 u115 115)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4754 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5180 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),Z5634,(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,⟨Z3756,(R (R (R Z7032 u44 44) u52 52) u108 108),Z3756,Z3756⟩⟩,⟨⟨(R (R Z465 u14 14) u26 26),(R Z4899 u124 124),(R (R Z465 u14 14) u26 26),(R (R Z465 u14 14) u26 26)⟩,⟨Z1487,(R Z5275 u124 124),Z1487,Z1487⟩,⟨(R (R Z2635 u52 52) u59 59),Z5729,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,⟨Z3982,(R Z7434 u28 28),Z3982,Z3982⟩⟩,⟨⟨Z689,(R Z4994 u14 14),Z689,Z689⟩,⟨Z1753,(R Z5466 u91 91),Z1753,Z1753⟩,⟨(R u57 Z2943 57),(R Z5826 u124 124),(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4218 u107 107),(R (R (R Z7693 u28 28) u44 44) u108 108),(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨(R u90 Z907 90),(R (R Z5092 u84 84) u91 91),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1957,(R (R Z5554 u107 107) u115 115),Z1957,Z1957⟩,⟨Z3503,Z6780,Z3503,Z3503⟩,(R Z4506 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4535 u115 115),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z5102 u84 84),Z922,Z922⟩,⟨(R u118 Z1969 118),Z5560,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z3519,Z6795,Z3519,Z3519⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4759 u84 84) u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5187 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2207,Z5640,Z2207,Z2207⟩,⟨Z3761,(R (R Z7078 u44 44) u108 108),Z3761,Z3761⟩⟩,⟨⟨(R u90 Z476 90),(R (R Z4909 u14 14) u84 84),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u62 Z1504 62),(R Z5281 u107 107),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R (R (R Z2714 u84 84) u115 115) u124 124),(R Z5736 u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124),(R (R (R Z2714 u84 84) u115 115) u124 124)⟩,⟨Z4006,Z7454,Z4006,Z4006⟩⟩,⟨⟨(R u7 Z710 7),(R Z4999 u14 14),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1761,(R (R Z5475 u91 91) u107 107),Z1761,Z1761⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z5835 u124 124),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4233 u115 115),(R (R Z7714 u44 44) u108 108),(R Z4233 u115 115),(R Z4233 u115 115)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4616 u107 107) u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5120 u84 84),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R (R Z5579 u115 115) u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3591,(R (R Z6852 u44 44) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R u71 Z321 71),Z4814,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1193,Z5224,Z1193,Z1193⟩,⟨Z2402,Z5664,Z2402,Z2402⟩,⟨Z3805,(R Z7200 u52 52),Z3805,Z3805⟩⟩,⟨⟨(R Z540 u91 91),(R Z4927 u14 14),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u127 Z1595 127),Z5300,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 (R u118 Z2803 118) 126),Z5762,(R u126 (R u118 Z2803 118) 126),(R u126 (R u118 Z2803 118) 126)⟩,⟨(R Z4068 u14 14),(R Z7523 u28 28),(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5019 u14 14) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1818,(R Z5503 u91 91),Z1818,Z1818⟩,⟨Z3318,Z5987,Z3318,Z3318⟩,⟨(R Z4346 u91 91),(R (R Z7757 u28 28) u52 52),(R Z4346 u91 91),(R Z4346 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4686 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1073,(R Z5140 u84 84),Z1073,Z1073⟩,⟨Z2064,Z5602,Z2064,Z2064⟩,⟨Z3644,(R (R Z6913 u44 44) u108 108),Z3644,Z3644⟩⟩,⟨⟨(R u7 Z339 7),Z4843,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1232,(R Z5242 u115 115),Z1232,Z1232⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z5685 u124 124),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3858,(R (R Z7255 u28 28) u52 52),Z3858,Z3858⟩⟩,⟨⟨Z586,(R (R (R Z4961 u14 14) u91 91) u115 115),Z586,Z586⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5426 u91 91) u115 115),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2838,Z5783,Z2838,Z2838⟩,⟨(R (R Z4114 u14 14) u124 124),(R (R (R Z7593 u28 28) u44 44) u108 108),(R (R Z4114 u14 14) u124 124),(R (R Z4114 u14 14) u124 124)⟩⟩,⟨⟨Z799,(R Z5043 u14 14),Z799,Z799⟩,⟨(R Z1869 u108 108),(R Z5523 u107 107),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z3378,(R Z6455 u28 28),Z3378,Z3378⟩,⟨Z4412,(R Z7810 u52 52),Z4412,Z4412⟩⟩⟩,⟨⟨⟨Z161,(R Z4737 u14 14),Z161,Z161⟩,⟨Z1105,(R (R Z5161 u84 84) u107 107),Z1105,Z1105⟩,⟨(R u57 Z2089 57),(R (R Z5620 u107 107) u115 115),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3716,(R Z6990 u52 52),Z3716,Z3716⟩⟩,⟨⟨Z387,(R Z4878 u115 115),Z387,Z387⟩,⟨(R (R Z1366 u28 28) u59 59),(R Z5263 u115 115),(R (R Z1366 u28 28) u59 59),(R (R Z1366 u28 28) u59 59)⟩,⟨(R Z2585 u54 54),(R Z5715 u124 124),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3881,(R (R (R Z7393 u44 44) u52 52) u108 108),Z3881,Z3881⟩⟩,⟨⟨Z637,(R Z4981 u14 14),Z637,Z637⟩,⟨Z1730,(R (R Z5452 u91 91) u124 124),Z1730,Z1730⟩,⟨Z2910,(R (R Z5807 u107 107) u115 115),Z2910,Z2910⟩,⟨(R Z4178 u84 84),(R Z7641 u52 52),(R Z4178 u84 84),(R Z4178 u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R Z5065 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1924,(R Z5540 u124 124),Z1924,Z1924⟩,⟨Z3446,(R (R (R Z6695 u44 44) u52 52) u108 108),Z3446,Z3446⟩,Z4460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z938,(R (R Z5106 u84 84) u107 107),Z938,Z938⟩,⟨(R u7 Z1986 7),(R Z5564 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3527,Z6806,Z3527,Z3527⟩⟩,⟨⟨Z270,Z4771,Z270,Z270⟩,⟨(R u71 Z1161 71),(R Z5209 u91 91),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2295,Z5647,Z2295,Z2295⟩,⟨Z3776,(R Z7126 u52 52),Z3776,Z3776⟩⟩,⟨⟨(R u90 Z482 90),(R (R Z4913 u14 14) u84 84),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1554,Z5286,Z1554,Z1554⟩,⟨Z2719,(R Z5741 u124 124),Z2719,Z2719⟩,⟨Z4022,(R (R Z7470 u44 44) u108 108),Z4022,Z4022⟩⟩,⟨⟨(R u7 Z719 7),(R Z5004 u14 14),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1770,(R Z5484 u91 91),Z1770,Z1770⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R Z5841 u124 124),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u59 59) u64 64)⟩,⟨Z4239,(R (R Z7727 u44 44) u108 108),Z4239,Z4239⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4654 u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1044,(R Z5124 u84 84),Z1044,Z1044⟩,⟨Z2030,Z5587,Z2030,Z2030⟩,⟨Z3610,(R (R Z6870 u44 44) u108 108),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z326 71),Z4820,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1201,Z5228,Z1201,Z1201⟩,⟨Z2423,Z5669,Z2423,Z2423⟩,⟨Z3825,Z7215,Z3825,Z3825⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),(R (R Z4932 u14 14) u115 115),(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R Z5305 u115 115) u124 124),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 (R u118 Z2812 118) 126),(R Z5766 u124 124),(R u126 (R u118 Z2812 118) 126),(R u126 (R u118 Z2812 118) 126)⟩,⟨(R Z4080 u14 14),Z7551,(R Z4080 u14 14),(R Z4080 u14 14)⟩⟩,⟨⟨Z776,(R (R (R Z5024 u14 14) u107 107) u115 115),Z776,Z776⟩,⟨Z1831,Z5510,Z1831,Z1831⟩,⟨Z3335,(R (R Z6217 u44 44) u108 108),Z3335,Z3335⟩,⟨(R Z4358 u91 91),(R (R (R (R Z7764 u28 28) u44 44) u52 52) u108 108),(R Z4358 u91 91),(R Z4358 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4696 u115 115),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1078,(R Z5144 u84 84),Z1078,Z1078⟩,⟨Z2070,(R Z5606 u124 124),Z2070,Z2070⟩,⟨Z3656,(R (R Z6942 u44 44) u108 108),Z3656,Z3656⟩⟩,⟨⟨(R u7 Z343 7),(R Z4857 u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1251 57),Z5247,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5693 u115 115),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3862,(R (R Z7268 u44 44) u108 108),Z3862,Z3862⟩⟩,⟨⟨(R Z597 u108 108),(R Z4966 u14 14),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u1 Z1672 1),(R Z5432 u91 91),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u127 Z2860 127),(R Z5790 u107 107),(R u127 Z2860 127),(R u127 Z2860 127)⟩,⟨(R Z4136 u84 84),(R (R Z7608 u44 44) u108 108),(R Z4136 u84 84),(R Z4136 u84 84)⟩⟩,⟨⟨Z804,(R (R Z5048 u14 14) u115 115),Z804,Z804⟩,⟨Z1888,(R Z5527 u115 115),Z1888,Z1888⟩,⟨Z3388,Z6513,Z3388,Z3388⟩,⟨Z4430,(R (R Z7819 u44 44) u108 108),Z4430,Z4430⟩⟩⟩,⟨⟨⟨Z185,(R Z4743 u14 14),Z185,Z185⟩,⟨Z1114,(R Z5168 u84 84),Z1114,Z1114⟩,⟨Z2136,Z5625,Z2136,Z2136⟩,⟨Z3722,(R (R (R Z6997 u28 28) u44 44) u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u1 Z402 1),(R Z4889 u115 115),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1450,(R Z5268 u107 107),Z1450,Z1450⟩,⟨Z2602,(R Z5721 u107 107),Z2602,Z2602⟩,⟨(R Z3939 u107 107),(R (R Z7407 u44 44) u108 108),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨Z647,(R (R Z4986 u14 14) u115 115),Z647,Z647⟩,⟨Z1741,(R Z5457 u91 91),Z1741,Z1741⟩,⟨(R u118 Z2917 118),(R (R Z5814 u107 107) u124 124),(R u118 Z2917 118),(R u118 Z2917 118)⟩,⟨(R Z4193 u91 91),(R (R Z7669 u44 44) u108 108),(R Z4193 u91 91),(R Z4193 u91 91)⟩⟩,⟨⟨Z868,(R Z5069 u84 84),Z868,Z868⟩,⟨Z1937,Z5545,Z1937,Z1937⟩,⟨Z3472,(R (R Z6744 u44 44) u108 108),Z3472,Z3472⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4584 u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z967 u84 84) u91 91) u115 115),(R (R Z5110 u84 84) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115),(R (R (R Z967 u84 84) u91 91) u115 115)⟩,⟨(R u7 Z1995 7),Z5569,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3534,(R Z6816 u52 52),Z3534,Z3534⟩⟩,⟨⟨Z294,Z4777,Z294,Z294⟩,⟨(R u71 Z1169 71),(R Z5214 u91 91),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2319 u46 46),(R Z5654 u107 107),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3783,(R (R Z7154 u44 44) u108 108),Z3783,Z3783⟩⟩,⟨⟨Z488,(R (R Z4917 u14 14) u84 84),Z488,Z488⟩,⟨(R Z1577 u63 63),(R Z5290 u124 124),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R Z2741 u54 54),(R Z5748 u124 124),(R Z2741 u54 54),(R Z2741 u54 54)⟩,⟨Z4038,(R Z7491 u28 28),Z4038,Z4038⟩⟩,⟨⟨(R u71 Z733 71),(R Z5009 u14 14),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1787,(R Z5490 u91 91),Z1787,Z1787⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z5853 u115 115),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,⟨(R Z4246 u124 124),(R (R Z7739 u28 28) u52 52),(R Z4246 u124 124),(R Z4246 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4666 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1051,(R (R Z5129 u84 84) u107 107),Z1051,Z1051⟩,⟨Z2042,Z5592,Z2042,Z2042⟩,⟨Z3615,(R (R (R Z6879 u44 44) u52 52) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z330 71),Z4828,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1210,Z5232,Z1210,Z1210⟩,⟨(R u127 Z2435 127),(R (R Z5675 u107 107) u115 115),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3830,(R Z7225 u52 52),Z3830,Z3830⟩⟩,⟨⟨Z551,(R (R Z4952 u14 14) u91 91),Z551,Z551⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5418 u91 91),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u126 (R u118 Z2818 118) 126),(R Z5772 u124 124),(R u126 (R u118 Z2818 118) 126),(R u126 (R u118 Z2818 118) 126)⟩,⟨(R Z4099 u14 14),(R (R (R Z7562 u44 44) u52 52) u108 108),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨Z787,(R (R Z5031 u14 14) u115 115),Z787,Z787⟩,⟨Z1854,Z5514,Z1854,Z1854⟩,⟨Z3351,(R (R Z6335 u44 44) u108 108),Z3351,Z3351⟩,⟨Z4381,(R (R Z7778 u44 44) u108 108),Z4381,Z4381⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4703 u115 115) u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1084,(R Z5149 u84 84),Z1084,Z1084⟩,⟨Z2076,Z5611,Z2076,Z2076⟩,⟨Z3677,(R (R Z6967 u44 44) u108 108),Z3677,Z3677⟩⟩,⟨⟨(R u71 Z363 71),Z4862,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),Z5252,(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u89 89) 90) u94 94) u122 122)⟩,⟨(R u57 Z2509 57),(R Z5698 u115 115),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3868,Z7278,Z3868,Z3868⟩⟩,⟨⟨Z618,(R Z4971 u14 14),Z618,Z618⟩,⟨(R u65 Z1698 65),(R Z5440 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2878,(R Z5796 u107 107),Z2878,Z2878⟩,⟨(R Z4146 u84 84),(R Z7625 u52 52),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩,⟨⟨Z808,(R (R Z5054 u14 14) u124 124),Z808,Z808⟩,⟨Z1908,Z5532,Z1908,Z1908⟩,⟨Z3422,(R (R (R Z6553 u28 28) u44 44) u108 108),Z3422,Z3422⟩,⟨Z4446,(R (R Z7829 u44 44) u108 108),Z4446,Z4446⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4748 u14 14),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1123 u94 94),(R (R Z5176 u84 84) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2161 u46 46),(R Z5630 u124 124),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3738,(R (R Z7018 u44 44) u108 108),Z3738,Z3738⟩⟩,⟨⟨Z440,(R Z4894 u115 115),Z440,Z440⟩,⟨Z1469,(R Z5272 u115 115),Z1469,Z1469⟩,⟨Z2629,Z5726,Z2629,Z2629⟩,⟨(R Z3977 u84 84),Z7416,(R Z3977 u84 84),(R Z3977 u84 84)⟩⟩,⟨⟨Z679,(R Z4991 u14 14),Z679,Z679⟩,⟨Z1750,(R (R Z5462 u91 91) u124 124),Z1750,Z1750⟩,⟨(R u57 Z2935 57),(R Z5823 u115 115),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4206,(R Z7690 u28 28),Z4206,Z4206⟩⟩,⟨⟨(R Z888 u26 26),(R (R Z5089 u84 84) u91 91),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1951,(R Z5549 u124 124),Z1951,Z1951⟩,⟨Z3498,(R Z6762 u52 52),Z3498,Z3498⟩,(R Z4494 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4603 u107 107) u115 115),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z973,(R Z5116 u84 84),Z973,Z973⟩,⟨(R u71 Z2010 71),Z5574,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3574,(R (R Z6835 u44 44) u108 108),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z317 7),Z4781,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5218 u91 91),Z1182,Z1182⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),(R Z5658 u115 115),(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,⟨Z3789,(R (R (R Z7168 u44 44) u52 52) u108 108),Z3789,Z3789⟩⟩,⟨⟨Z503,(R Z4923 u14 14),Z503,Z503⟩,⟨(R u127 Z1583 127),Z5295,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u118 Z2749 118),(R (R Z5756 u107 107) u115 115),(R u118 Z2749 118),(R u118 Z2749 118)⟩,⟨(R Z4054 u14 14),(R Z7510 u52 52),(R Z4054 u14 14),(R Z4054 u14 14)⟩⟩,⟨⟨(R u71 Z742 71),(R Z5015 u14 14),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1814 u115 115),(R Z5496 u91 91),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u127 (R u123 Z3255 123) 127),(R Z5860 u124 124),(R u127 (R u123 Z3255 123) 127),(R u127 (R u123 Z3255 123) 127)⟩,⟨(R Z4322 u91 91),(R (R Z7746 u28 28) u52 52),(R Z4322 u91 91),(R Z4322 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4677,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1064,(R Z5134 u84 84),Z1064,Z1064⟩,⟨Z2050,Z5598,Z2050,Z2050⟩,⟨Z3619,Z6904,Z3619,Z3619⟩⟩,⟨⟨(R u7 Z335 7),(R Z4836 u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1228,(R Z5238 u107 107),Z1228,Z1228⟩,⟨(R Z2449 u107 107),Z5681,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3839,(R (R Z7244 u44 44) u108 108),Z3839,Z3839⟩⟩,⟨⟨Z573,(R (R Z4956 u14 14) u91 91),Z573,Z573⟩,⟨Z1649,(R (R Z5422 u91 91) u107 107),Z1649,Z1649⟩,⟨Z2828,(R Z5777 u124 124),Z2828,Z2828⟩,⟨(R Z4106 u14 14),(R Z7578 u28 28),(R Z4106 u14 14),(R Z4106 u14 14)⟩⟩,⟨⟨Z794,(R (R Z5037 u14 14) u115 115),Z794,Z794⟩,⟨(R Z1865 u108 108),Z5518,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z3357,Z6429,Z3357,Z3357⟩,⟨Z4394,(R (R Z7799 u44 44) u108 108),Z4394,Z4394⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4716 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1098 u54 54),(R Z5154 u84 84),(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨Z2080,(R Z5615 u124 124),Z2080,Z2080⟩,⟨Z3710,(R Z6980 u52 52),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z367 71),(R Z4870 u107 107),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1358,(R Z5259 u107 107),Z1358,Z1358⟩,⟨(R u57 Z2525 57),(R Z5708 u107 107),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3876,(R (R Z7289 u44 44) u108 108),Z3876,Z3876⟩⟩,⟨⟨Z629,(R Z4976 u14 14),Z629,Z629⟩,⟨Z1723,(R (R Z5445 u91 91) u107 107),Z1723,Z1723⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z5802 u107 107) u115 115),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨(R Z4166 u84 84),(R Z7632 u52 52),(R Z4166 u84 84),(R Z4166 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5061 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1920,Z5536,Z1920,Z1920⟩,⟨Z3433,(R (R Z6639 u44 44) u108 108),Z3433,Z3433⟩,⟨Z4453,(R (R Z7845 u44 44) u108 108),Z4453,Z4453⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4755 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1139 7),(R (R Z5181 u84 84) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),Z5635,(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,⟨Z3757,(R (R Z7033 u44 44) u108 108),Z3757,Z3757⟩⟩,⟨⟨(R (R Z466 u14 14) u26 26),(R Z4901 u124 124),(R (R Z466 u14 14) u26 26),(R (R Z466 u14 14) u26 26)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),(R Z5277 u107 107),(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,⟨(R (R Z2637 u52 52) u59 59),(R Z5730 u124 124),(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,⟨(R Z3990 u91 91),Z7437,(R Z3990 u91 91),(R Z3990 u91 91)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4995 u14 14),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1755,(R Z5467 u91 91),Z1755,Z1755⟩,⟨(R u57 Z2944 57),(R Z5829 u115 115),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨Z4224,(R (R Z7695 u28 28) u52 52),Z4224,Z4224⟩⟩,⟨⟨(R u90 Z908 90),(R (R (R Z5093 u84 84) u91 91) u107 107),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u118 Z1960 118),(R Z5555 u107 107),(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨Z3505,Z6782,Z3505,Z3505⟩,(R Z4508 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27505 ok27505)
