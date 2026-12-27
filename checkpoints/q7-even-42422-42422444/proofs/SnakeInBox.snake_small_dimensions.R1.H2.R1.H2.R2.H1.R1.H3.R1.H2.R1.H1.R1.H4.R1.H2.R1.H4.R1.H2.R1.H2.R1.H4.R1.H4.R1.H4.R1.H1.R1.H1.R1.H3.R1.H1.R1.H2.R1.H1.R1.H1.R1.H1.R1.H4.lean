import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s39713 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 837755301926486044) (lf 57349) (lf 57349)) (node (lf 1302679) (lf 12080578612) (lf 1302679) (lf 1302679)) (node (lf 106115691405471) (lf 1130488178931875862) (lf 106115691405471) (lf 106115691405471)) (node (lf 123710025195679) (lf 828747003763834900) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 1187977) (lf 14630838362) (lf 1187977) (lf 1187977)) (node (lf 12282290339) (lf 12483166266) (lf 12282290339) (lf 12282290339)) (node (lf 98531217821735768159698950) (lf 134702523793446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1957999) (lf 8781505953182282924068) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 954846691403137048) (lf 14026940557) (lf 14026940557)) (node (lf 3288719399) (lf 14630469718) (lf 3288719399) (lf 3288719399)) (node (lf 1062963875027697860) (lf 134706147819630) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2007277) (lf 8191327257303536304202) (lf 2007277) (lf 2007277))) (node (node (lf 711652314142883974) (lf 837764096744439852) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 1098979476296319124) (lf 1103478674856214536) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311307530389) (lf 882806691161735176) (lf 119311307530389) (lf 119311307530389)) (lf 3309867))) (node (node (node (lf 1597573) (lf 1053936880133685292) (lf 1597573) (lf 1597573)) (node (lf 12953297049) (lf 8634031089679745056822) (lf 12953297049) (lf 12953297049)) (node (lf 532528) (lf 1103503964563554326) (lf 532528) (lf 532528)) (node (lf 15101321425) (lf 999900282278887444) (lf 15101321425) (lf 15101321425))) (node (node (lf 95117487743109) (lf 15704612970) (lf 95117487743109) (lf 95117487743109)) (node (lf 1515685) (lf 1053947873974894656) (lf 1515685) (lf 1515685)) (node (lf 1777861) (lf 1103478677137915946) (lf 1777861) (lf 1777861)) (node (lf 7584202832) (lf 8191210143922015158310) (lf 7584202832) (lf 7584202832))) (node (node (lf 14161207443) (lf 10201366552) (lf 14161207443) (lf 14161207443)) (node (lf 12819226791) (lf 983126) (lf 12819226791) (lf 12819226791)) (node (lf 14027448523) (lf 1130512371275055172) (lf 14027448523) (lf 14027448523)) (lf 3211529)) (node (node (lf 101715094462601) (lf 119858310889516) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 1103503963624030216) (lf 105015642841239) (lf 105015642841239)) (node (lf 65427317907479) (lf 6272559594774731063308) (lf 65427317907479) (lf 65427317907479)) (lf 3211591))) (node (node (node (lf 4630585349) (lf 1008906381418037302) (lf 4630585349) (lf 4630585349)) (node (lf 2617548835) (lf 1053942376416755766) (lf 2617548835) (lf 2617548835)) (node (lf 6644359235) (lf 1130514567479771162) (lf 6644359235) (lf 6644359235)) (node (lf 6778798116) (lf 972878684648833046) (lf 6778798116) (lf 6778798116))) (node (node (lf 385041) (lf 774702704563159064) (lf 385041) (lf 385041)) (node (lf 102815948431523) (lf 13691043916) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385855918090) (lf 1130534359763107882) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2056439) (lf 1071957878195994672) (lf 2056439) (lf 2056439))) (node (node (lf 99516071190675) (lf 100066027552796) (lf 99516071190675) (lf 99516071190675)) (node (lf 106114751783085) (lf 128657893703776) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396644407632502292496) (lf 1130517869235929162) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3326223)) (node (node (lf 85232590957989897477251082) (lf 100067638165556) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288703129) (lf 138001058463756) (lf 106115288703129) (lf 106115288703129)) (node (lf 12691900407449987481624) (lf 7453160222693544607756) (lf 12691900407449987481624) (lf 12691900407449987481624)) (lf 3178841))) (node (node (node (lf 7231862348606289805445) (lf 116557561380948) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10773132750418740527108) (lf 12482953274) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953940561512599404548) (lf 1103489671851704356) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 60480320978986) (lf 8191120065332397817882) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 1433735) (lf 8633913979596758794264) (lf 1433735) (lf 1433735)) (node (lf 24741830492172) (lf 1008922872817385556) (lf 24741830492172) (lf 24741830492172)) (node (lf 8634058124478159274122) (lf 1130525564072607792) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8121147447) (lf 936859785516154954) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822230220957885309074) (lf 10469900316) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12148170915) (lf 15704391786) (lf 12148170915) (lf 12148170915)) (node (lf 6107586627) (lf 6051162634893771505672) (lf 6107586627) (lf 6107586627)) (lf 3293467)) (node (node (lf 1946370060) (lf 98962892308532) (lf 1946370060) (lf 1946370060)) (node (lf 1126004372998078618) (lf 1130494775867523092) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 120410684874907) (lf 7010555458514021908492) (lf 120410684874907) (lf 120410684874907)) (lf 3187075)))) (node (node (node (node (lf 548869) (lf 85771235917852) (lf 548869) (lf 548869)) (node (lf 12819095707) (lf 8633913996089433210934) (lf 12819095707) (lf 12819095707)) (node (lf 105015911309471) (lf 1130496975025029142) (lf 105015911309471) (lf 105015911309471)) (node (lf 1008928926708908190) (lf 828753600833699860) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 352267) (lf 9329115236) (lf 352267) (lf 352267)) (node (lf 12416508069) (lf 954868682172563520) (lf 12416508069) (lf 12416508069)) (node (lf 14564253893) (lf 1103490771497566246) (lf 14564253893) (lf 14564253893)) (node (lf 61030076833871) (lf 828755801064947750) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1712273) (lf 1008889885857857560) (lf 1712273) (lf 1712273)) (node (lf 4228243499) (lf 123153356161110) (lf 4228243499) (lf 4228243499)) (node (lf 1062963875027648652) (lf 1103490773108179006) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 3162371)) (node (node (lf 1253401) (lf 918828890037256236) (lf 1253401) (lf 1253401)) (node (lf 1499191) (lf 1103486371437723656) (lf 1499191) (lf 1499191)) (node (lf 1098997070630109332) (lf 999900281473581064) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3309873))) (node (node (node (lf 1597575) (lf 837768496066019380) (lf 1597575) (lf 1597575)) (node (lf 15101075613) (lf 1008906378532274230) (lf 15101075613) (lf 15101075613)) (node (lf 12953575601) (lf 1103472078994309146) (lf 12953575601) (lf 12953575601)) (node (lf 17248821457) (lf 7674755343157132083220) (lf 17248821457) (lf 17248821457))) (node (node (lf 95118293049477) (lf 1106040) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450121) (lf 954875276960628812) (lf 1450121) (lf 1450121)) (node (lf 14564335753) (lf 1130507971483648042) (lf 14564335753) (lf 14564335753)) (node (lf 974947) (lf 972878685991010346) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 128653061865496) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 119854821326938) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1130525565414785092) (lf 13893198023) (lf 13893198023)) (lf 3326217)) (node (node (lf 12416393365) (lf 94566053871660) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 1103464381473275916) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526426882133) (lf 7231790286609372577804) (lf 66526426882133) (lf 66526426882133)) (lf 3342663))) (node (node (node (lf 2483200005) (lf 918836587893719098) (lf 2483200005) (lf 2483200005)) (node (lf 3422904355) (lf 7527136375461634375738) (lf 3422904355) (lf 3422904355)) (node (lf 14161584323) (lf 1130525562596212762) (lf 14161584323) (lf 14161584323)) (node (lf 61029808365607) (lf 7969849206241004863510) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 385031) (lf 7822230218754297856024) (lf 385031) (lf 385031)) (node (lf 129205167022243) (lf 981901273039814740) (lf 129205167022243) (lf 129205167022243)) (node (lf 129206509478091) (lf 1130507971886301232) (lf 129206509478091) (lf 129206509478091)) (node (lf 2056419) (lf 8191327243009885143088) (lf 2056419) (lf 2056419))) (node (node (lf 117110136283283) (lf 918820093944234012) (lf 117110136283283) (lf 117110136283283)) (node (lf 106114751766673) (lf 7517028452) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448525) (lf 1130534361910591562) (lf 14027448525) (lf 14027448525)) (lf 3277077)) (node (node (lf 120407060603027) (lf 7822338320538517733428) (lf 120407060603027) (lf 120407060603027)) (node (lf 1531963) (lf 1130514566540247052) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 6272586616372495335436) (lf 15101272217) (lf 15101272217)) (lf 3162463))) (node (node (node (lf 581639) (lf 123154631229526) (lf 581639) (lf 581639)) (node (lf 12148121765) (lf 119859250413626) (lf 12148121765) (lf 12148121765)) (node (lf 117111747289283) (lf 1130514568150859812) (lf 117111747289283) (lf 117111747289283)) (node (lf 130307900334283) (lf 8191327230915257237530) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 1695919) (lf 7822284261949826400280) (lf 1695919) (lf 1695919)) (node (lf 95119232770189) (lf 14227898452) (lf 95119232770189) (lf 95119232770189)) (node (lf 42336231399437) (lf 138001461477438) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023606) (lf 999917876880851032) (lf 2023606) (lf 2023606))) (node (node (lf 1237015) (lf 7822230229749414133804) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 1130480481410842632) (lf 12282388627) (lf 12282388627)) (node (lf 14295916691) (lf 828744803935240200) (lf 14295916691) (lf 14295916691)) (lf 3227941)) (node (node (lf 10537361549) (lf 8265123228703135580212) (lf 10537361549) (lf 10537361549)) (node (lf 35738356244535) (lf 1130500273425743892) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020317460381850) (lf 936849886958714892) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 810731505138958360)))) (node (node (node (node (lf 548875) (lf 819749699509993516) (lf 548875) (lf 548875)) (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (node (lf 864796144299262110) (lf 138001058545686) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 53332690018385) (lf 828759098391920660) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1400971) (lf 1106022) (lf 1400971) (lf 1400971)) (node (lf 11879637129) (lf 119859653066816) (lf 11879637129) (lf 11879637129)) (node (lf 1712327) (lf 1103496269055787046) (lf 1712327) (lf 1712327)) (node (lf 13503516619794991923246) (lf 882806693175001126) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1812111379) (lf 83570400608280) (lf 1812111379) (lf 1812111379)) (node (lf 7449600047) (lf 819286) (lf 7449600047) (lf 7449600047)) (node (lf 6376005711) (lf 1130517868430622782) (lf 6376005711) (lf 6376005711)) (lf 3227907)) (node (node (lf 48929945329673) (lf 954857687056285740) (lf 48929945329673) (lf 48929945329673)) (node (lf 34638307581975) (lf 1103490769484300296) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232775721031) (lf 8781505937789120135176) (lf 52232775721031) (lf 52232775721031)) (lf 3277119))) (node (node (node (lf 1335443) (lf 1008905281637974068) (lf 1335443) (lf 1335443)) (node (lf 15101075601) (lf 119858981978166) (lf 15101075601) (lf 15101075601)) (node (lf 141300197695665) (lf 1130496975293464602) (lf 141300197695665) (lf 141300197695665)) (node (lf 7181475939) (lf 6493992586751244533782) (lf 7181475939) (lf 7181475939))) (node (node (lf 6346382602072256233604) (lf 7822122132363240767512) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 58827026571307) (lf 1008918473160179788) (lf 58827026571307) (lf 58827026571307)) (node (lf 1663051) (lf 1130512369530224682) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8191210146121038413866) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 6641602571436743295004) (lf 46731190542357) (lf 46731190542357)) (node (lf 62125695672337) (lf 128657491050586) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 1130514570432561222) (lf 16040714439) (lf 16040714439)) (lf 3260685)) (node (node (lf 7969822186296669536392) (lf 128654404042796) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 9076653869361651826838) (lf 1130493675819008012) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526426882073) (lf 7969660049559096819724) (lf 66526426882073) (lf 66526426882073)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 102263641915450) (lf 10000343173) (lf 10000343173)) (node (lf 12013887651) (lf 8043699252721969889338) (lf 12013887651) (lf 12013887651)) (node (lf 15235342531) (lf 1103475378200330276) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 7674755344256643710998) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1187979) (lf 98966247473176) (lf 1187979) (lf 1187979)) (node (lf 8633913990596238000266) (lf 1053958868151484500) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 120410416439491) (lf 1130512369932877872) (lf 120410416439491) (lf 120410416439491)) (node (lf 1859763) (lf 972881985465417790) (lf 1859763) (lf 1859763))) (node (node (lf 117108257235077) (lf 85768752775196) (lf 117108257235077) (lf 117108257235077)) (node (lf 3691421747) (lf 983140) (lf 3691421747) (lf 3691421747)) (node (lf 14027432081) (lf 1130534362313244752) (lf 14027432081) (lf 14027432081)) (lf 3227927)) (node (node (lf 6862900449933387776138) (lf 954862082821095476) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 32439015923739) (lf 1130525561656688652) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909840411) (lf 7969732107153134878732) (lf 52232909840411) (lf 52232909840411)) (lf 3318163))) (node (node (node (lf 1630343) (lf 704523) (lf 1630343) (lf 1630343)) (node (lf 810742502000967812) (lf 1053944574500454458) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 117111747289221) (lf 1103503965503078436) (lf 117111747289221) (lf 117111747289221)) (node (lf 9224444023324234498218) (lf 828755800930730020) (lf 9224444023324234498218) (lf 9224444023324234498218))) (node (node (lf 3288473613) (lf 7822338305145354944536) (lf 3288473613) (lf 3288473613)) (node (lf 130303739076749) (lf 14227914836) (lf 130303739076749) (lf 130303739076749)) (node (lf 42336164282380) (lf 134703731900490) (lf 42336164282380) (lf 42336164282380)) (node (lf 991320) (lf 8781532989073698357310) (lf 991320) (lf 991320))) (node (node (lf 47832447049751) (lf 8043600165833586163756) (lf 47832447049751) (lf 47832447049751)) (node (lf 29140480991253) (lf 1130485978969063432) (lf 29140480991253) (lf 29140480991253)) (node (lf 1744981) (lf 6272631650169745866760) (lf 1744981) (lf 1744981)) (lf 3227943)) (node (node (lf 1302559) (lf 1008905280631341108) (lf 1302559) (lf 1302559)) (node (lf 35738356211743) (lf 1130507970007253012) (lf 35738356211743) (lf 35738356211743)) (node (lf 53332690034719) (lf 7969849200743446724620) (lf 53332690034719) (lf 53332690034719)) (lf 981868290979348504)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981879286095626284) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953313433) (lf 112162400469046) (lf 12953313433) (lf 12953313433)) (node (lf 4362584112) (lf 1130514567211335702) (lf 4362584112) (lf 4362584112)) (node (lf 6510280784) (lf 891813891221798932) (lf 6510280784) (lf 6510280784))) (node (node (lf 80999653353768227677749252) (lf 128651921129578) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1368201) (lf 12885721152) (lf 1368201) (lf 1368201)) (node (lf 1630345) (lf 1103503965637296166) (lf 1630345) (lf 1630345)) (node (lf 131407344681134) (lf 972878685722574886) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 12013707411) (lf 119856968712216) (lf 12013707411) (lf 12013707411)) (node (lf 16040468655) (lf 128650914381910) (lf 16040468655) (lf 16040468655)) (node (lf 7449731147) (lf 1130525565012131902) (lf 7449731147) (lf 7449731147)) (lf 3293443)) (node (node (lf 119307280507029) (lf 11543429164) (lf 119307280507029) (lf 119307280507029)) (node (lf 105015777091751) (lf 1103496267042521096) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641470535) (lf 5534689831825006821388) (lf 52232641470535) (lf 52232641470535)) (lf 3195205))) (node (node (node (lf 1089541) (lf 918834388870463542) (lf 1089541) (lf 1089541)) (node (lf 1008911880251736208) (lf 100063612010550) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 1597507) (lf 138001058578458) (lf 1597507) (lf 1597507)) (node (lf 15772442819) (lf 7969759134248457289750) (lf 15772442819) (lf 15772442819))) (node (node (lf 7527046286980775231620) (lf 85772107743256) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 90068884532267570048622602) (lf 123158993305676) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979639883) (lf 1130522265135022122) (lf 58829979639883) (lf 58829979639883)) (node (lf 2056437) (lf 855785096081817648) (lf 2056437) (lf 2056437))) (node (node (lf 83417800140907063963435012) (lf 810733701544968220) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11216124826914795126800) (lf 123153356193888) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 53331750412365) (lf 1103503967784779846) (lf 53331750412365) (lf 53331750412365)) (lf 3211535)) (node (node (lf 50031738740763) (lf 7822239241346715402292) (lf 50031738740763) (lf 50031738740763)) (node (lf 101717107974297) (lf 1130496974353940492) (lf 101717107974297) (lf 101717107974297)) (node (lf 66526963769369) (lf 6272568601973985820684) (lf 66526963769369) (lf 66526963769369)) (lf 3211601))) (node (node (node (lf 13221601413) (lf 12483387450) (lf 13221601413) (lf 13221601413)) (node (lf 29140078338083) (lf 8043735281518988918842) (lf 29140078338083) (lf 29140078338083)) (node (lf 1613893) (lf 134702523777060) (lf 1613893) (lf 1613893)) (node (lf 61030076801067) (lf 828753601236353050) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 1302667) (lf 100065759117336) (lf 1302667) (lf 1302667)) (node (lf 26941055131661) (lf 119860995244116) (lf 26941055131661) (lf 26941055131661)) (node (lf 8043708269824413548682) (lf 1130517867491098672) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2007221) (lf 936856486981271620) (lf 2007221) (lf 2007221))) (node (node (lf 117110136348821) (lf 85769960849436) (lf 117110136348821) (lf 117110136348821)) (node (lf 3959873587) (lf 8053981286) (lf 3959873587) (lf 3959873587)) (node (lf 1728595) (lf 1130534362850115672) (lf 1728595) (lf 1728595)) (lf 3162395)) (node (node (lf 8043618172539877081226) (lf 954862085102796852) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911276715) (lf 1130485979774369812) (lf 105015911276715) (lf 105015911276715)) (node (lf 50033282596890) (lf 7010528436916257636364) (lf 50033282596890) (lf 50033282596890)) (lf 3260783))) (node (node (node (lf 1188959098322862084) (lf 1053962168901124186) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 10847144907794593103878) (lf 1053944574903140410) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027664488512300269574) (lf 1103475378334548006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906726093) (lf 7969786163542802956324) (lf 15906726093) (lf 15906726093))) (node (node (lf 5436219409) (lf 8265096191712208519192) (lf 5436219409) (lf 5436219409)) (node (lf 1062944631225090188) (lf 14227996756) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 134704671424600) (lf 112713566560397) (lf 112713566560397)) (node (lf 2105595) (lf 8781587032269226901566) (lf 2105595) (lf 2105595))) (node (node (lf 84023517546408279781031942) (lf 100067101294636) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3557064724) (lf 1103473177297993736) (lf 3557064724) (lf 3557064724)) (node (lf 48384216547396) (lf 6494019600652427411464) (lf 48384216547396) (lf 48384216547396)) (lf 3162411)) (node (node (lf 4228112407) (lf 1053941276905127988) (lf 4228112407) (lf 4228112407)) (node (lf 11732417495893667069982) (lf 1130517865612050452) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12913153249393756454942) (lf 5682272796012252938260) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 83572212826136))))) (node (node (node (node (node (lf 90117) (lf 954848892238331932) (lf 90117) (lf 90117)) (node (lf 1564831) (lf 7527109351664846848054) (lf 1564831) (lf 1564831)) (node (lf 106115691372719) (lf 1130493676490096662) (lf 106115691372719) (lf 106115691372719)) (node (lf 123160269373646) (lf 6272631656766815633428) (lf 123160269373646) (lf 123160269373646))) (node (node (lf 1253513) (lf 14630871130) (lf 1253513) (lf 1253513)) (node (lf 12282355879) (lf 12483231802) (lf 12282355879) (lf 12282355879)) (node (lf 13893165251) (lf 138001058676774) (lf 13893165251) (lf 13893165251)) (node (lf 62129856929895) (lf 8191327236412815376420) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1187977) (lf 954846691940007960) (lf 1187977) (lf 1187977)) (node (lf 4228259887) (lf 123152013983830) (lf 4228259887) (lf 4228259887)) (node (lf 936861435992506508) (lf 138004682702958) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 140754267570412) (lf 8781650096957661364312) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 819738705199775878) (lf 102266124582956) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 1130500272620437512) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 117112149942421) (lf 891813890416492552) (lf 117112149942421) (lf 117112149942421)) (lf 3178801))) (node (node (node (lf 1138823) (lf 94567329103916) (lf 1138823) (lf 1138823)) (node (lf 15100780697) (lf 954863184614424630) (lf 15100780697) (lf 15100780697)) (node (lf 106115691389105) (lf 1130525562327777302) (lf 106115691389105) (lf 106115691389105)) (node (lf 17248821471) (lf 1071957876316946452) (lf 17248821471) (lf 17248821471))) (node (node (lf 95118293082253) (lf 917511) (lf 95118293082253) (lf 95118293082253)) (node (lf 1351817) (lf 128655746220096) (lf 1351817) (lf 1351817)) (node (lf 14564237449) (lf 1130500274902138922) (lf 14564237449) (lf 14564237449)) (node (lf 7584202800) (lf 8781505954281794551846) (lf 7584202800) (lf 7584202800))) (node (node (lf 12013756563) (lf 83570400739352) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 8634085152666482901082) (lf 16040452263) (lf 16040452263)) (node (lf 14027448519) (lf 1130517868833275972) (lf 14027448519) (lf 14027448519)) (lf 3227913)) (node (node (lf 119307280507017) (lf 8634085127377715462188) (lf 119307280507017) (lf 119307280507017)) (node (lf 105015642742935) (lf 1130525561388253192) (lf 105015642742935) (lf 105015642742935)) (node (lf 4353854988144777773078) (lf 6493920523659648335884) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3227975))) (node (node (node (lf 1409392645) (lf 1053942377691824182) (lf 1409392645) (lf 1409392645)) (node (lf 2885984291) (lf 128655075131446) (lf 2885984291) (lf 2885984291)) (node (lf 6644392003) (lf 1130517866014703642) (lf 6644392003) (lf 6644392003)) (node (lf 55531914428452) (lf 999900282413105174) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 647185) (lf 8264916047727113371672) (lf 647185) (lf 647185)) (node (lf 129204227498147) (lf 1053954471044661324) (lf 129204227498147) (lf 129204227498147)) (node (lf 99740291233317385788735498) (lf 134702523875376) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 7969849220534656024624) (lf 2023651) (lf 2023651))) (node (node (lf 117108257235091) (lf 837755300651417628) (lf 117108257235091) (lf 117108257235091)) (node (lf 12953460911) (lf 123153356292192) (lf 12953460911) (lf 12953460911)) (node (lf 12396716465226540220432) (lf 1130522267282505802) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3178773)) (node (node (lf 85232590957989897410068490) (lf 837768494790950964) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12416622745) (lf 1103486371706159116) (lf 12416622745) (lf 12416622745)) (node (lf 15101272277) (lf 7674521151578461880332) (lf 15101272277) (lf 15101272277)) (lf 3227993))) (node (node (node (lf 73735) (lf 1008922874092453972) (lf 73735) (lf 73735)) (node (lf 10773348923200854310916) (lf 981886980193992762) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 11953940565910645915652) (lf 1103490771363348516) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 58830449360938) (lf 972878684917268506) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 1695879) (lf 837753101628162072) (lf 1695879) (lf 1695879)) (node (lf 26391299260428) (lf 123159530176596) (lf 26391299260428) (lf 26391299260428)) (node (lf 1679437) (lf 1103512762401538096) (lf 1679437) (lf 1679437)) (node (lf 7986798679) (lf 999910180299456586) (lf 7986798679) (lf 7986798679))) (node (node (lf 7822230218758660702340) (lf 10469965852) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12148170899) (lf 15704457322) (lf 12148170899) (lf 12148170899)) (node (lf 6107586579) (lf 6272523563778688778248) (lf 6107586579) (lf 6107586579)) (lf 3326235)) (node (node (lf 15944663597068) (lf 1053941275965440052) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126004372998013082) (lf 1103475377126588436) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1126021967331868874) (lf 7969786150348663422988) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3219847)))) (node (node (node (node (lf 286727) (lf 85771236081692) (lf 286727) (lf 286727)) (node (lf 14966579355) (lf 837769594302578742) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 1103478675795738646) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 123160269275294) (lf 6494019607249497178132) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 614411) (lf 1138788) (lf 614411) (lf 614411)) (node (lf 11208532105) (lf 116561118134336) (lf 11208532105) (lf 11208532105)) (node (lf 1630405) (lf 1130512369261789222) (lf 1630405) (lf 1630405)) (node (lf 110620845065368920025317422) (lf 828759099599880230) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14027202705) (lf 83569595301912) (lf 14027202705) (lf 14027202705)) (node (lf 7449468971) (lf 15033172054) (lf 7449468971) (lf 7449468971)) (node (lf 1695823) (lf 1130512370872401982) (lf 1695823) (lf 1695823)) (lf 3187075)) (node (node (lf 13745439023113) (lf 954857684774584364) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 1130507969201946632) (lf 34638307680295) (lf 34638307680295)) (node (lf 1098995421161226388) (lf 1071957875511640072) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3326257))) (node (node (node (lf 1204363) (lf 918833289358835764) (lf 1204363) (lf 1204363)) (node (lf 12953264273) (lf 100063611895862) (lf 12953264273) (lf 12953264273)) (node (lf 141300197744817) (lf 1130493676758532122) (lf 141300197744817) (lf 141300197744817)) (node (lf 1153045214564909264) (lf 6272586621870053474326) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 112710479093893) (lf 983051) (lf 112710479093893) (lf 112710479093893)) (node (lf 1515657) (lf 954875279242330188) (lf 1515657) (lf 1515657)) (node (lf 1712265) (lf 1103489672254357546) (lf 1712265) (lf 1712265)) (node (lf 974931) (lf 999900283755282474) (lf 974931) (lf 974931))) (node (node (lf 29138736029715) (lf 83570937692184) (lf 29138736029715) (lf 29138736029715)) (node (lf 62126769446959) (lf 14630568026) (lf 62126769446959) (lf 62126769446959)) (node (lf 14966972619) (lf 1103512763743715396) (lf 14966972619) (lf 14966972619)) (lf 3178765)) (node (node (lf 14563877013) (lf 94566053888044) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 1130485979237498892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 48934106603545) (lf 7305577262904345001996) (lf 48934106603545) (lf 48934106603545)) (lf 3162443))) (node (node (node (lf 4630683653) (lf 981886982408585274) (lf 4630683653) (lf 4630683653)) (node (lf 6644129827) (lf 8043645209526441345082) (lf 6644129827) (lf 6644129827)) (node (lf 15235326147) (lf 1130534358689366042) (lf 15235326147) (lf 15235326147)) (node (lf 56631493189671) (lf 7453367393773962166294) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385055) (lf 810731501582188568) (lf 385055) (lf 385055)) (node (lf 6862972516324592599178) (lf 1008922871206690900) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 120410282221763) (lf 1103489672657010736) (lf 120410282221763) (lf 120410282221763)) (node (lf 2056403) (lf 8781650074967428808752) (lf 2056403) (lf 2056403))) (node (node (lf 99516339658901) (lf 954848889621086236) (lf 99516339658901) (lf 99516339658901)) (node (lf 12953460881) (lf 8053899364) (lf 12953460881) (lf 12953460881)) (node (lf 123709085573325) (lf 1103500669920936016) (lf 123709085573325) (lf 123709085573325)) (lf 3326229)) (node (node (lf 120409073885339) (lf 918833285802065972) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638576115755) (lf 1103496267310956556) (lf 34638576115755) (lf 34638576115755)) (node (lf 123159866671256) (lf 6493947545257412608012) (lf 123159866671256) (lf 123159866671256)) (lf 3211615))) (node (node (node (lf 1122439) (lf 9060532310) (lf 1122439) (lf 1122439)) (node (lf 11611185285) (lf 8634085135074296856634) (lf 11611185285) (lf 11611185285)) (node (lf 14295867589) (lf 1103496268921569316) (lf 14295867589) (lf 14295867589)) (node (lf 130307900334251) (lf 8781650062872800903194) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 7600842271574581133446) (lf 864774697110732824) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 130303739125901) (lf 1053958868151615572) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535388872717) (lf 134703329247300) (lf 44535388872717) (lf 44535388872717)) (node (lf 8121139288) (lf 1071975470918910040) (lf 8121139288) (lf 8121139288))) (node (node (lf 30238650343447) (lf 810742496698466348) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824099) (lf 1103463281693196296) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 7305586267904576503816) (lf 14698569923) (lf 14698569923)) (lf 3309861)) (node (node (lf 86322065875085) (lf 981883682867068980) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 134702523645972) (lf 35738356244527) (lf 35738356244527)) (node (lf 9224371956382669815962) (lf 972878683977744396) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 819738704393715736)))) (node (node (node (node (lf 286739) (lf 837764092583575559) (lf 286739) (lf 286739)) (node (lf 10671595673) (lf 918834385313693750) (lf 10671595673) (lf 10671595673)) (node (lf 864796144030826654) (lf 1130507970141470742) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332622901328) (lf 7010555462912068419604) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1663115) (lf 835595) (lf 1663115) (lf 1663115)) (node (lf 1450151) (lf 1008911877701107776) (lf 1450151) (lf 1450151)) (node (lf 14027382921) (lf 1130517866820010022) (lf 14027382921) (lf 14027382921)) (node (lf 16040935630) (lf 891813892429758502) (lf 16040935630) (lf 16040935630))) (node (node (lf 1812127763) (lf 83570937479192) (lf 1812127763) (lf 1812127763)) (node (lf 11879702699) (lf 128649974825046) (lf 11879702699) (lf 11879702699)) (node (lf 7449747535) (lf 1103500668712976446) (lf 7449747535) (lf 7449747535)) (lf 3252619)) (node (node (lf 48380189523988) (lf 116559775957036) (lf 48380189523988) (lf 48380189523988)) (node (lf 65425170161703) (lf 1130512367248523272) (lf 65425170161703) (lf 65425170161703)) (node (lf 52232775720983) (lf 8191327221019652587528) (lf 52232775720983) (lf 52232775720983)) (lf 3309887))) (node (node (node (lf 1597587) (lf 1008905281906409524) (lf 1597587) (lf 1597587)) (node (lf 864778000343957648) (lf 1008906380142968886) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 17248559289) (lf 1103478676064174106) (lf 17248559289) (lf 17248559289)) (node (lf 6778806339) (lf 828753600967917590) (lf 6778806339) (lf 6778806339))) (node (node (lf 7526974222789667537028) (lf 702645110525100056) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 58827831877675) (lf 112158239801420) (lf 58827831877675) (lf 58827831877675)) (node (lf 50033081294923) (lf 1103492970789290026) (lf 50033081294923) (lf 50033081294923)) (node (lf 679987) (lf 8781505956480817807402) (lf 679987) (lf 679987))) (node (node (lf 46732801155093) (lf 7822194192156302082076) (lf 46732801155093) (lf 46732801155093)) (node (lf 62126769446929) (lf 119854821408858) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040845519) (lf 1130517868967493702) (lf 16040845519) (lf 16040845519)) (lf 3293453)) (node (node (lf 1269787) (lf 94566053969964) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 1103473177566429196) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526963769429) (lf 8191020978444014092300) (lf 66526963769429) (lf 66526963769429)) (lf 3293515))) (node (node (node (lf 13221568645) (lf 1053944576715079738) (lf 13221568645) (lf 13221568645)) (node (lf 15235113123) (lf 918836586618650682) (lf 15235113123) (lf 15235113123)) (node (lf 14161633475) (lf 1130496975964553252) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 6272631660065350516762) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1302673) (lf 7822239225953552613400) (lf 1302673) (lf 1302673)) (node (lf 8633913991695749628042) (lf 116555749441620) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 129206509461699) (lf 1103492971191943216) (lf 129206509461699) (lf 129206509461699)) (node (lf 1728691) (lf 999903583229689918) (lf 1728691) (lf 1728691))) (node (node (lf 117110136316053) (lf 85769960734748) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959857203) (lf 128650377511014) (lf 3959857203) (lf 3959857203)) (node (lf 123709085556881) (lf 1103503968992739416) (lf 123709085556881) (lf 123709085556881)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 8265096207105371308084) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 34088820293674) (lf 1103512759985618956) (lf 34088820293674) (lf 34088820293674)) (node (lf 50033349713947) (lf 6272640659568023879692) (lf 50033349713947) (lf 50033349713947)) (lf 3342687))) (node (node (node (lf 1122313) (lf 1138774) (lf 1122313) (lf 1122313)) (node (lf 1368103) (lf 102262098411578) (lf 1368103) (lf 1368103)) (node (lf 954875284410613892) (lf 1130525563267301412) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 9224444023324234301610) (lf 7010528450110397169700) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5435957261) (lf 918817894920978456) (lf 5435957261) (lf 5435957261)) (node (lf 792728653582860428) (lf 1053958869091172436) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 138002266783818) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056427) (lf 7969885257028256448574) (lf 2056427) (lf 2056427))) (node (node (lf 84022336846697872777953286) (lf 8264961094718503436332) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557179428) (lf 1130488177992351752) (lf 3557179428) (lf 3557179428)) (node (lf 48933972369477) (lf 6493992579054663139336) (lf 48933972369477) (lf 48933972369477)) (lf 3260711)) (node (node (lf 2080595991) (lf 123157382692916) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148527) (lf 1130512368053829652) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909938767) (lf 8191210129628363997196) (lf 52232909938767) (lf 52232909938767)) (lf 1008889888743620632)))) (node (node (node (node (lf 1138821) (lf 1008900883591462956) (lf 1138821) (lf 1138821)) (node (lf 15100797081) (lf 954863182332723254) (lf 15100797081) (lf 15100797081)) (node (lf 4362584112) (lf 1103496267982045206) (lf 4362584112) (lf 4362584112)) (node (lf 123710025179345) (lf 909828289731313684) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 81000833945388945089052676) (lf 128652189565034) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416589989) (lf 1053947873035337792) (lf 12416589989) (lf 12416589989)) (node (lf 14564335813) (lf 1130525563401519142) (lf 14564335813) (lf 14564335813)) (node (lf 16040706222) (lf 999900283486847014) (lf 16040706222) (lf 16040706222))) (node (node (lf 14161191059) (lf 1008889887468552216) (lf 14161191059) (lf 14161191059)) (node (lf 11745452199) (lf 15704342614) (lf 11745452199) (lf 11745452199)) (node (lf 6375989319) (lf 1103512763341062206) (lf 6375989319) (lf 6375989319)) (lf 3318163)) (node (node (lf 10268893321) (lf 8265123224305089069100) (lf 10268893321) (lf 10268893321)) (node (lf 105015777091735) (lf 1130517864806744072) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232641470487) (lf 5682263784414951669772) (lf 52232641470487) (lf 52232641470487)) (lf 3227973))) (node (node (node (lf 872488965) (lf 954863185889493046) (lf 872488965) (lf 872488965)) (node (lf 1008911880251703440) (lf 12214632502) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 4765294659) (lf 1130507970409906202) (lf 4765294659) (lf 4765294659)) (node (lf 15772442787) (lf 8191120063133374562326) (lf 15772442787) (lf 15772442787))) (node (node (lf 139275) (lf 6641602569237720039448) (lf 139275) (lf 139275)) (node (lf 90068884532267569981440010) (lf 112158239916108) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 58829979607107) (lf 1103503965905731626) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007267) (lf 936849889374634032) (lf 2007267) (lf 2007267))) (node (node (lf 83418980732527781374738436) (lf 810733702887145500) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11216124835161333678096) (lf 15033204832) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62128917192783) (lf 1130525565549002822) (lf 62128917192783) (lf 62128917192783)) (lf 3244303)) (node (node (lf 50031738707987) (lf 8264961099116549947444) (lf 50031738707987) (lf 50031738707987)) (node (lf 12953526455) (lf 1103478675124649996) (lf 12953526455) (lf 12953526455)) (node (lf 12691792317210438565912) (lf 6493929530858903093260) (lf 12691792317210438565912) (lf 12691792317210438565912)) (lf 3244369))) (node (node (node (lf 11074183301) (lf 1053947875249963072) (lf 11074183301) (lf 11074183301)) (node (lf 55528894275619) (lf 116560715481146) (lf 55528894275619) (lf 55528894275619)) (node (lf 55530505150531) (lf 138001058660388) (lf 55530505150531) (lf 55530505150531)) (node (lf 61030076604459) (lf 6494019610548032061466) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1433739) (lf 7822257240352062128152) (lf 1433739) (lf 1433739)) (node (lf 24741897609229) (lf 1008922871475208276) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634004080183119200394) (lf 1103500667773452336) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 2023543) (lf 972885284000301124) (lf 2023543) (lf 2023543))) (node (node (lf 117110136283269) (lf 10469818396) (lf 117110136283269) (lf 117110136283269)) (node (lf 3959840803) (lf 917606) (lf 3959840803) (lf 3959840803)) (node (lf 5839167571) (lf 1103512765488545886) (lf 5839167571) (lf 5839167571)) (lf 3195163)) (node (node (lf 1286173) (lf 116560312827956) (lf 1286173) (lf 1286173)) (node (lf 105015911211163) (lf 1130488178797658132) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610245066955) (lf 7453250294686092181516) (lf 122610245066955) (lf 122610245066955)) (lf 3285391))) (node (node (node (lf 1188963496369373188) (lf 119856096477274) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 10847144912192639614982) (lf 1053944575440011322) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 12027736546106338197510) (lf 1130496976098770982) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906726061) (lf 972878685588357156) (lf 15906726061) (lf 15906726061))) (node (node (lf 9731940489) (lf 954846690597830680) (lf 9731940489) (lf 9731940489)) (node (lf 1062946280693858444) (lf 14228062292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 138003206307928) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056429) (lf 8191327250706466537534) (lf 2056429) (lf 2056429))) (node (node (lf 100615582834835) (lf 7527109346167288709164) (lf 100615582834835) (lf 100615582834835)) (node (lf 99517816152213) (lf 1130494775062216712) (lf 99517816152213) (lf 99517816152213)) (node (lf 48384216547348) (lf 828755799051681800) (lf 48384216547348) (lf 48384216547348)) (lf 3195179)) (node (node (lf 6375596055) (lf 128654940913716) (lf 6375596055) (lf 6375596055)) (node (lf 11732412989545260630046) (lf 1130525562193559572) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12913153249393488019486) (lf 6272568606372032331796) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 774704907143184412))))) (node (node (node (node (node (lf 155653) (lf 85771235803164) (lf 155653) (lf 155653)) (node (lf 1826975) (lf 837769592020877366) (lf 1826975) (lf 1826975)) (node (lf 106115691372703) (lf 1103473178237517846) (lf 106115691372703) (lf 106115691372703)) (node (lf 1008928926708908190) (lf 828752501322055700) (lf 1008928926708908190) (lf 1008928926708908190))) (node (node (lf 106507) (lf 123154631426144) (lf 106507) (lf 106507)) (node (lf 819750800901554310) (lf 918839885153534016) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263053914246) (lf 1130507971215212582) (lf 113263053914246) (lf 113263053914246)) (node (lf 62129856929871) (lf 8781650068370359042084) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 11879456905) (lf 116558433779736) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1053965465221333078) (lf 7449485359) (lf 7449485359)) (node (lf 1062963875027697804) (lf 1103489673596534846) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 17248821441)) (node (node (lf 819742003801809030) (lf 864785694508711980) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1098977826827436180) (lf 134702523547656) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 119311307415701) (lf 936849886690279432) (lf 119311307415701) (lf 119311307415701)) (lf 3211569))) (node (node (node (lf 1204359) (lf 11543863340) (lf 1204359) (lf 1204359)) (node (lf 12953297041) (lf 116560447045686) (lf 12953297041) (lf 12953297041)) (node (lf 12953575609) (lf 1103512760656707606) (lf 12953575609) (lf 12953575609)) (node (lf 15101272273) (lf 8191210134026410508308) (lf 15101272273) (lf 15101272273))) (node (node (lf 112710479126669) (lf 917515) (lf 112710479126669) (lf 112710479126669)) (node (lf 12416589961) (lf 12885819456) (lf 12416589961) (lf 12416589961)) (node (lf 1613961) (lf 134702523826218) (lf 1613961) (lf 1613961)) (node (lf 62129789599792) (lf 7010555475006696325162) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 14161240211) (lf 83570937610264) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 1053962166686498906) (lf 16040583343) (lf 16040583343)) (node (lf 14966989007) (lf 1103500669115629636) (lf 14966989007) (lf 14966989007)) (lf 3260681)) (node (node (lf 119309428007063) (lf 1008900882584829996) (lf 119309428007063) (lf 119309428007063)) (node (lf 135802505322663) (lf 1103512759717183496) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777753) (lf 828743704692031500) (lf 1777753) (lf 1777753)) (lf 3260743))) (node (node (node (lf 2483134469) (lf 100064887242806) (lf 2483134469) (lf 2483134469)) (node (lf 2886000675) (lf 12214730806) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1130522264061280282) (lf 13356277955) (lf 13356277955)) (node (lf 6778552356) (lf 1071957876451164182) (lf 6778552356) (lf 6778552356))) (node (node (lf 253963) (lf 774702706844860440) (lf 253963) (lf 253963)) (node (lf 129205167038635) (lf 112158240014412) (lf 129205167038635) (lf 129205167038635)) (node (lf 113813212455107) (lf 138001058758704) (lf 113813212455107) (lf 113813212455107)) (node (lf 2023635) (lf 8191210149419573297200) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626131) (lf 864776898415689756) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953460909) (lf 15033303136) (lf 12953460909) (lf 12953460909)) (node (lf 101553901350691461298487312) (lf 1103503968053215306) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 3195157)) (node (node (lf 102815008792731) (lf 864790092555223092) (lf 102815008792731) (lf 102815008792731)) (node (lf 12953526425) (lf 1130507969470382092) (lf 12953526425) (lf 12953526425)) (node (lf 123709622493337) (lf 8191029985643268849676) (lf 123709622493337) (lf 123709622493337)) (lf 3277145))) (node (node (node (lf 188423) (lf 116557561659476) (lf 188423) (lf 188423)) (node (lf 11611185315) (lf 8634058113476532584506) (lf 11611185315) (lf 11611185315)) (node (lf 13758931139) (lf 1130512369127571492) (lf 13758931139) (lf 13758931139)) (node (lf 131407546245323) (lf 999900282681540634) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (node (lf 97318390292645) (lf 116555749556308) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1130534360165761072) (lf 44535388921925) (lf 44535388921925)) (node (lf 7986798647) (lf 972891881070067792) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822230220957683957892) (lf 6715425585324827770924) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12550856883) (lf 983152) (lf 12550856883) (lf 12550856883)) (node (lf 14698586323) (lf 6493884492663606050824) (lf 14698586323) (lf 14698586323)) (lf 3178789)) (node (node (lf 1946320908) (lf 98964100268084) (lf 1946320908) (lf 1946320908)) (node (lf 1126002723126591642) (lf 1130496974890811412) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1126021967331868826) (lf 882806691430170636) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 702645114081869848)))) (node (node (node (node (lf 155659) (lf 10470121500) (lf 155659) (lf 155659)) (node (lf 12819095703) (lf 102266795671606) (lf 12819095703) (lf 12819095703)) (node (lf 864796144299327662) (lf 1130500273559961622) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 122610177917086) (lf 828755799856988180) (lf 122610177917086) (lf 122610177917086))) (node (node (lf 1155211) (lf 128649974824971) (lf 1155211) (lf 1155211)) (node (lf 1368229) (lf 105561170034752) (lf 1368229) (lf 1368229)) (node (lf 13356277897) (lf 1103492970520854566) (lf 13356277897) (lf 13356277897)) (node (lf 13503521126143666798638) (lf 7010555472807673069606) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 1204243) (lf 83569729519640) (lf 1204243) (lf 1204243)) (node (lf 4228243495) (lf 6845923414) (lf 4228243495) (lf 4228243495)) (node (lf 5436465227) (lf 1130514569895690302) (lf 5436465227) (lf 5436465227)) (lf 3195139)) (node (node (lf 48929945346069) (lf 8265096202707324796972) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638307680279) (lf 1103489669972656136) (lf 34638307680279) (lf 34638307680279)) (node (lf 1098997070629994644) (lf 7969849198544423469064) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3211583))) (node (node (node (lf 1335435) (lf 954862086377865268) (lf 1335435) (lf 1335435)) (node (lf 15100747921) (lf 12214517814) (lf 15100747921) (lf 15100747921)) (node (lf 17248559295) (lf 1103473178505953306) (lf 17248559295) (lf 17248559295)) (node (lf 1859683) (lf 828747003898052630) (lf 1859683) (lf 1859683))) (node (node (lf 112711552835717) (lf 1138808) (lf 112711552835717) (lf 112711552835717)) (node (lf 828759099600830600) (lf 116561923440716) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1777801) (lf 1130511270018580522) (lf 1777801) (lf 1777801)) (node (lf 974899) (lf 1071957877793341482) (lf 974899) (lf 974899))) (node (node (lf 29139004465171) (lf 10201464856) (lf 29139004465171) (lf 29139004465171)) (node (lf 35737416605713) (lf 1053962167089184858) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 1130534361507938372) (lf 16040714443) (lf 16040714443)) (lf 3195149)) (node (node (lf 12416393353) (lf 11543560236) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361651925142) (lf 1130488178260787212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769431) (lf 7453151215494289850380) (lf 66526963769431) (lf 66526963769431)) (lf 3195211))) (node (node (node (lf 4630814725) (lf 981886982677020730) (lf 4630814725) (lf 4630814725)) (node (lf 11476967587) (lf 8633941019886220738618) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1103473179177041956) (lf 13624729795) (lf 13624729795)) (node (lf 65428391780423) (lf 7674728322658879438870) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647215) (lf 810731502521712664) (lf 647215) (lf 647215)) (node (lf 8633859947400709554314) (lf 116554944135252) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 129206375243971) (lf 1130511270421233712) (lf 129206375243971) (lf 129206375243971)) (node (lf 2056371) (lf 891817192172601406) (lf 2056371) (lf 2056371))) (node (node (lf 117108525703317) (lf 954848890963263516) (lf 117108525703317) (lf 117108525703317)) (node (lf 864788446912544912) (lf 128650914381924) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101206735) (lf 1130522267685158992) (lf 15101206735) (lf 15101206735)) (lf 3162391)) (node (node (lf 120409073901723) (lf 918833288083767348) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 1130517865075179532) (lf 34638576115739) (lf 34638576115739)) (node (lf 1794139) (lf 828747003226963980) (lf 1794139) (lf 1794139)) (lf 3244383))) (node (node (node (lf 1237127) (lf 6845808651) (lf 1237127) (lf 1237127)) (node (lf 12148056197) (lf 102262635266106) (lf 12148056197) (lf 12148056197)) (node (lf 13758931077) (lf 1130517866685792292) (lf 13758931077) (lf 13758931077)) (node (lf 131407411765419) (lf 6272640672762163413028) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1187857) (lf 864774699392434200) (lf 1187857) (lf 1187857)) (node (lf 97318390243469) (lf 116555749572692) (lf 97318390243469) (lf 97318390243469)) (node (lf 43985633099844) (lf 134703463465030) (lf 43985633099844) (lf 43985633099844)) (node (lf 991350) (lf 1071978769453793374) (lf 991350) (lf 991350))) (node (node (lf 47830836387863) (lf 810742498980167724) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550824083) (lf 1130484879457419272) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 7969669054559328321544) (lf 14698569875) (lf 14698569875)) (lf 3162407)) (node (node (lf 10537312397) (lf 119858847760436) (lf 10537312397) (lf 10537312397)) (node (lf 35738356244511) (lf 138001058529300) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826911) (lf 999900281742016524) (lf 1826911) (lf 1826911)) (lf 837753102903230488)))) (node (node (node (node (lf 548883) (lf 954857688331354156) (lf 548883) (lf 548883)) (node (lf 12953313437) (lf 918834386387435574) (lf 12953313437) (lf 12953313437)) (node (lf 860289795624386718) (lf 1130511268676403222) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510329944) (lf 855785094202769428) (lf 6510329944) (lf 6510329944))) (node (node (lf 1155085) (lf 1138790) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 105559962189888) (lf 12416508041) (lf 12416508041)) (node (lf 1777863) (lf 1103500667102363686) (lf 1777863) (lf 1777863)) (node (lf 16040935598) (lf 909828290939273254) (lf 16040935598) (lf 16040935598))) (node (node (lf 10134659219) (lf 10201251864) (lf 10134659219) (lf 10134659219)) (node (lf 11879702695) (lf 8053899350) (lf 11879702695) (lf 11879702695)) (node (lf 5302214727) (lf 1130522266477199422) (lf 5302214727) (lf 5302214727)) (lf 3260675)) (node (node (lf 10268893333) (lf 981879282807259180) (lf 10268893333) (lf 10268893333)) (node (lf 65425170161687) (lf 1103492968507588616) (lf 65425170161687) (lf 65425170161687)) (node (lf 65426915254343) (lf 8781623031379431981064) (lf 65426915254343) (lf 65426915254343)) (lf 3350935))) (node (node (node (lf 1597603) (lf 98965375615028) (lf 1597603) (lf 1597603)) (node (lf 1008893188419813520) (lf 123157516910646) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 17248559281) (lf 1130500273828397082) (lf 17248559281) (lf 17248559281)) (node (lf 7181492323) (lf 6494019608349008805910) (lf 7181492323) (lf 7181492323))) (node (node (lf 7527046280383705464964) (lf 702645111464624152) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90067113590792198824411146) (lf 981896877006602316) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 50032947060803) (lf 1130514568553513002) (lf 50032947060803) (lf 50032947060803)) (node (lf 64877763379250) (lf 8191327239711350259754) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 29139004465157) (lf 774704905868115996) (lf 29139004465157) (lf 29139004465157)) (node (lf 11215908654132681342992) (lf 14630649946) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8781650092566125297862) (lf 1103500669249847366) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3326221)) (node (node (lf 50029725442067) (lf 11543642156) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115288719541) (lf 1130494775330652172) (lf 106115288719541) (lf 106115288719541)) (node (lf 53332287332377) (lf 8781316788803793485836) (lf 53332287332377) (lf 53332287332377)) (lf 3342667))) (node (node (node (lf 10000375941) (lf 102263910498362) (lf 10000375941) (lf 10000375941)) (node (lf 8338730055520019054755) (lf 112162668904506) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235375299) (lf 1103478676735262756) (lf 15235375299) (lf 15235375299)) (node (lf 1925227) (lf 6493992588950267789338) (lf 1925227) (lf 1925227))) (node (node (lf 1433745) (lf 819738700836945944) (lf 1433745) (lf 1433745)) (node (lf 1417261) (lf 116556286312532) (lf 1417261) (lf 1417261)) (node (lf 129207314800843) (lf 1130514568956166192) (lf 129207314800843) (lf 129207314800843)) (node (lf 9224480056518695862450) (lf 1071961177267748926) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99516339626117) (lf 1008892086491807772) (lf 99516339626117) (lf 99516339626117)) (node (lf 3557187619) (lf 128650914381926) (lf 3557187619) (lf 3557187619)) (node (lf 15101206673) (lf 1130525566756962392) (lf 15101206673) (lf 15101206673)) (lf 3293463)) (node (node (lf 8043618172539944263818) (lf 954862083760619572) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 34088820293658) (lf 1130534357749841932) (lf 34088820293658) (lf 34088820293658)) (node (lf 51683154083914) (lf 828753600296828940) (lf 51683154083914) (lf 51683154083914)) (lf 3162479))) (node (node (node (lf 9739988966106397196292) (lf 1053962166686400519) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 56628540203047) (lf 102262635282490) (lf 56628540203047) (lf 56628540203047)) (node (lf 1630279) (lf 1103512761596231716) (lf 1630279) (lf 1630279)) (node (lf 9224435015574619766954) (lf 7969759141945038684196) (lf 9224435015574619766954) (lf 9224435015574619766954))) (node (node (lf 3288473609) (lf 954846689658306584) (lf 3288473609) (lf 3288473609)) (node (lf 1062946280693907620) (lf 128657088397396) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323595) (lf 134704134553680) (lf 130306155323595) (lf 130306155323595)) (node (lf 2056411) (lf 8191246185913173721150) (lf 2056411) (lf 2056411))) (node (node (lf 84023517438318590189256710) (lf 8633895976193365557292) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557179412) (lf 1103472077786349576) (lf 3557179412) (lf 3557179412)) (node (lf 48933972369429) (lf 828753600028393480) (lf 48933972369429) (lf 48933972369429)) (lf 3309863)) (node (node (lf 4228112411) (lf 98964100382772) (lf 4228112411) (lf 4228112411)) (node (lf 96111964126363120197550110) (lf 1130514567077117972) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12913153249393756520526) (lf 8191327223218675843084) (lf 12913153249393756520526) (lf 12913153249393756520526)) (lf 1053925884748972056)))) (node (node (node (node (lf 1204357) (lf 1008900883859898412) (lf 1204357) (lf 1204357)) (node (lf 15101075615) (lf 8265096208204882935862) (lf 15101075615) (lf 15101075615)) (node (lf 532542) (lf 1130517865746268182) (lf 532542) (lf 532542)) (node (lf 15101321433) (lf 936849887495585812) (lf 15101321433) (lf 15101321433))) (node (node (lf 81000834017446539126980612) (lf 15704580202) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1450149) (lf 105561170165824) (lf 1450149) (lf 1450149)) (node (lf 1712325) (lf 1103512761730449446) (lf 1712325) (lf 1712325)) (node (lf 131407344681134) (lf 1071957877524906022) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403111059) (lf 123155503644696) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8053981270) (lf 12819226795) (lf 12819226795)) (node (lf 7449731143) (lf 1130534361105285182) (lf 7449731143) (lf 7449731143)) (lf 3350935)) (node (node (lf 12416393367) (lf 8634058105779951190060) (lf 12416393367) (lf 12416393367)) (node (lf 101717107859607) (lf 1103500665089097736) (lf 101717107859607) (lf 101717107859607)) (node (lf 65427317907527) (lf 6051198665889813790732) (lf 65427317907527) (lf 65427317907527)) (lf 3342661))) (node (node (node (lf 1409359877) (lf 100064886964278) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880117485712) (lf 100063612026934) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 5033730115) (lf 1130511268944838682) (lf 5033730115) (lf 5033730115)) (node (lf 128658095751330) (lf 855785094336987158) (lf 128658095751330) (lf 128658095751330))) (node (node (lf 139271) (lf 7527046284777389129752) (lf 139271) (lf 139271)) (node (lf 102816082665643) (lf 1053954470105104460) (lf 102816082665643) (lf 102816082665643)) (node (lf 99739700883462732043010058) (lf 1130525563669954602) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007251) (lf 972878686393663536) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840614172431630340) (lf 98966515908636) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11216124835161333661712) (lf 15033221216) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 62128917192781) (lf 1103512763877933126) (lf 62128917192781) (lf 62128917192781)) (lf 3260687)) (node (node (lf 85231410240267290920763402) (lf 8633895980591412068404) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416639129) (lf 1130500272888872972) (lf 12416639129) (lf 12416639129)) (node (lf 12691900403601495457816) (lf 828744804203675660) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 3293521))) (node (node (node (lf 13221666949) (lf 981896878281670732) (lf 13221666949) (lf 13221666949)) (node (lf 55528894341157) (lf 1053944574500323386) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042086981) (lf 1103486373316771876) (lf 55531042086981) (lf 55531042086981)) (node (lf 58830516477995) (lf 828755800259641370) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1695883) (lf 837753099346460696) (lf 1695883) (lf 1695883)) (node (lf 26941055082509) (lf 8634085149367948017748) (lf 26941055082509) (lf 26941055082509)) (node (lf 8634058124478226456714) (lf 1130522265537675312) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 8121147495) (lf 999906881764573252) (lf 8121147495) (lf 8121147495))) (node (node (lf 6641530511650192507012) (lf 128653330300956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12282405043) (lf 983142) (lf 12282405043) (lf 12282405043)) (node (lf 6107603027) (lf 1130534363252768862) (lf 6107603027) (lf 6107603027)) (lf 3244315)) (node (node (lf 15944730714125) (lf 981883680853770292) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1103472078591655956) (lf 102816351084699) (lf 102816351084699)) (node (lf 122610245066907) (lf 7969759128750899150860) (lf 122610245066907) (lf 122610245066907)) (lf 3309935))) (node (node (node (lf 1188963496839159814) (lf 119856096542810) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 10847144912193109417990) (lf 128655343566906) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504384708614) (lf 1103478676869480486) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906480301) (lf 999900283352629284) (lf 15906480301) (lf 15906480301))) (node (node (lf 1187981) (lf 954846690732048408) (lf 1187981) (lf 1187981)) (node (lf 1433647) (lf 1053962166686400598) (lf 1433647) (lf 1433647)) (node (lf 130306155323533) (lf 134705074077790) (lf 130306155323533) (lf 130306155323533)) (node (lf 2105589) (lf 8781623061066245931070) (lf 2105589) (lf 2105589))) (node (node (lf 100615985504407) (lf 8043618180232095678508) (lf 100615985504407) (lf 100615985504407)) (node (lf 101716973625493) (lf 1103475376321282056) (lf 101716973625493) (lf 101716973625493)) (node (lf 46734747664404) (lf 7969759126551875895304) (lf 46734747664404) (lf 46734747664404)) (lf 3244331)) (node (node (lf 6375858207) (lf 98964100481076) (lf 6375858207) (lf 6375858207)) (node (lf 106115691405495) (lf 1103512760522489876) (lf 106115691405495) (lf 106115691405495)) (node (lf 12913148743045081579550) (lf 828744804740546580) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 810733704162213916))))) (node (node (node (node (node (lf 286725) (lf 981870490002604060) (lf 286725) (lf 286725)) (node (lf 10671579287) (lf 8043618185729653817398) (lf 10671579287) (lf 10671579287)) (node (lf 105015911309487) (lf 1130494776001740822) (lf 105015911309487) (lf 105015911309487)) (node (lf 123160269373598) (lf 6272640663966070390804) (lf 123160269373598) (lf 123160269373598))) (node (node (lf 221195) (lf 15033524320) (lf 221195) (lf 221195)) (node (lf 11879637157) (lf 954868679890862144) (lf 11879637157) (lf 11879637157)) (node (lf 14027382981) (lf 1103489671985922086) (lf 14027382981) (lf 14027382981)) (node (lf 62129856897071) (lf 6494019617145101828134) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 1450129) (lf 981868287690981400) (lf 1450129) (lf 1450129)) (node (lf 3154468903) (lf 123152819290198) (lf 3154468903) (lf 3154468903)) (node (lf 1062962225558880396) (lf 1130511271360757822) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 17248813248)) (node (node (lf 819742003734659206) (lf 918828887755554860) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1098979476296204436) (lf 138001058430984) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1098997070630109380) (lf 972878683709308936) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244337))) (node (node (node (lf 1335431) (lf 819754097556504628) (lf 1335431) (lf 1335431)) (node (lf 15100780689) (lf 981884780365398070) (lf 15100780689) (lf 15100780689)) (node (lf 141300197744825) (lf 1130534358420930582) (lf 141300197744825) (lf 141300197744825)) (node (lf 17248821465) (lf 8781505944386189901844) (lf 17248821465) (lf 17248821465))) (node (node (lf 112711552868493) (lf 983047) (lf 112711552868493) (lf 112711552868493)) (node (lf 1515697) (lf 12885884992) (lf 1515697) (lf 1515697)) (node (lf 1777873) (lf 138001058709546) (lf 1777873) (lf 1777873)) (node (lf 7583957040) (lf 7969786166841337839658) (lf 7583957040) (lf 7583957040))) (node (node (lf 7748434236364146507923) (lf 1053925883742339096) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 119854284456026) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 16040730831) (lf 1130522266879852612) (lf 16040730831) (lf 16040730831)) (lf 3293449)) (node (node (lf 10268876937) (lf 123156845821996) (lf 10268876937) (lf 10268876937)) (node (lf 135802505322647) (lf 1130534357481406472) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332287348821) (lf 7010429357724455305228) (lf 53332287348821) (lf 53332287348821)) (lf 3293511))) (node (node (node (lf 4630618117) (lf 12214255627) (lf 4630618117) (lf 4630618117)) (node (lf 6644097059) (lf 12214796342) (lf 6644097059) (lf 6644097059)) (node (lf 13624713411) (lf 1103503964831989786) (lf 13624713411) (lf 13624713411)) (node (lf 61029808365639) (lf 7305766419586253045782) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 385035) (lf 94568200896536) (lf 385035) (lf 385035)) (node (lf 129205167055019) (lf 13691191372) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410416455883) (lf 1103486374122078256) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023603) (lf 8781505959779352690736) (lf 2023603) (lf 2023603))) (node (node (lf 117108525670547) (lf 7822338307344378200092) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879686289) (lf 15033368672) (lf 11879686289) (lf 11879686289)) (node (lf 12396716473473078771728) (lf 1130525565817438282) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3227925)) (node (node (lf 102814874558611) (lf 105565196386356) (lf 102814874558611) (lf 102814874558611)) (node (lf 864792845495992472) (lf 1130512367516958732) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14564368537) (lf 6051225687487578062860) (lf 14564368537) (lf 14564368537)) (lf 3342681))) (node (node (node (lf 319495) (lf 119856096297046) (lf 319495) (lf 319495)) (node (lf 12148056227) (lf 981886980865081402) (lf 12148056227) (lf 12148056227)) (node (lf 14295802051) (lf 1103492970386636836) (lf 14295802051) (lf 14295802051)) (node (lf 131407546245291) (lf 8191210137324945391642) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1695903) (lf 7527136356769936703512) (lf 1695903) (lf 1695903)) (node (lf 97318390292621) (lf 116556286427220) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 134702926594110) (lf 44535388921869) (lf 44535388921869)) (node (lf 7986667575) (lf 999913478834339920) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309060) (lf 7527082324569524437036) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12282388643) (lf 1103458883646619656) (lf 12282388643) (lf 12282388643)) (node (lf 14295916739) (lf 828743704423596040) (lf 14295916739) (lf 14295916739)) (lf 3195173)) (node (node (lf 10537361557) (lf 12080300084) (lf 10537361557) (lf 10537361557)) (node (lf 1564735) (lf 1103478675661520916) (lf 1564735) (lf 1564735)) (node (lf 1126021967331803290) (lf 909828289194442764) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 774702708119928856)))) (node (node (node (node (lf 286731) (lf 810742500255236140) (lf 286731) (lf 286731)) (node (lf 14966579351) (lf 864791192066850870) (lf 14966579351) (lf 14966579351)) (node (lf 864796144299327646) (lf 134702523662358) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1843297) (lf 7010528441314304147476) (lf 1843297) (lf 1843297))) (node (node (lf 1269899) (lf 9060679782) (lf 1269899) (lf 1269899)) (node (lf 12416589991) (lf 8634058116775067467840) (lf 12416589991) (lf 12416589991)) (node (lf 14564335815) (lf 1130514568285077542) (lf 14564335815) (lf 14564335815)) (node (lf 13503521126143398363182) (lf 855785095410728998) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1543675923) (lf 1053925882802651160) (lf 1543675923) (lf 1543675923)) (node (lf 7449468967) (lf 8053882966) (lf 7449468967) (lf 7449468967)) (node (lf 5436465223) (lf 1103496270666399806) (lf 5436465223) (lf 5436465223)) (lf 3219847)) (node (node (lf 48929945346057) (lf 8634031084182186917932) (lf 48929945346057) (lf 48929945346057)) (node (lf 30239992635415) (lf 1130511267736879112) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 8191210127429340741640) (lf 48934106587207) (lf 48934106587207)) (lf 3244351))) (node (node (node (lf 1597579) (lf 981883684142137396) (lf 1597579) (lf 1597579)) (node (lf 15101075609) (lf 981884782378696758) (lf 15101075609) (lf 15101075609)) (node (lf 12953526449) (lf 1130494776270176282) (lf 12953526449) (lf 12953526449)) (node (lf 6913040483) (lf 6272631657866327261206) (lf 6913040483) (lf 6913040483))) (node (node (lf 112711552966797) (lf 6346382606463792283672) (lf 112711552966797) (lf 112711552966797)) (node (lf 1400875) (lf 981896874993303628) (lf 1400875) (lf 1400875)) (node (lf 972891882010476680) (lf 1103490771766001706) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 811091) (lf 7969849217236121141290) (lf 811091) (lf 811091))) (node (node (lf 29139004497941) (lf 10201530392) (lf 29139004497941) (lf 29139004497941)) (node (lf 62126769446957) (lf 1053962167626055770) (lf 62126769446957) (lf 62126769446957)) (node (lf 14966972615) (lf 1103492972668338246) (lf 14966972615) (lf 14966972615)) (lf 3244301)) (node (node (lf 14564139161) (lf 1053936878858616876) (lf 14564139161) (lf 14564139161)) (node (lf 9076626847213796245654) (lf 1103472078054785036) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287348761) (lf 7674512144379207122956) (lf 53332287348761) (lf 53332287348761)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 1008908580441292858) (lf 9463472261) (lf 9463472261)) (node (lf 11476983971) (lf 105565599039546) (lf 11476983971) (lf 11476983971)) (node (lf 14161600707) (lf 1130494776941264932) (lf 14161600707) (lf 14161600707)) (node (lf 65428391780391) (lf 8191237156723686408214) (lf 65428391780391) (lf 65428391780391))) (node (node (lf 81605370723245044590002182) (lf 810731503863889944) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695816810634) (lf 116555078352980) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 129207314784459) (lf 1103490772168654896) (lf 129207314784459) (lf 129207314784459)) (node (lf 1859795) (lf 936853188446388286) (lf 1859795) (lf 1859795))) (node (node (lf 99516071190661) (lf 116558702215196) (lf 99516071190661) (lf 99516071190661)) (node (lf 1466419) (lf 8053981284) (lf 1466419) (lf 1466419)) (node (lf 15101206733) (lf 1130525566220091472) (lf 15101206733) (lf 15101206733)) (lf 3211543)) (node (node (lf 120409073868947) (lf 112162266251316) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 1103503963892465676) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909905947) (lf 7010501415318493364236) (lf 52232909905947) (lf 52232909905947)) (lf 3277151))) (node (node (node (lf 1368199) (lf 9329115222) (lf 1368199) (lf 1368199)) (node (lf 99517413499013) (lf 12483067962) (lf 99517413499013) (lf 99517413499013)) (node (lf 14295801989) (lf 1103500666968145956) (lf 14295801989) (lf 14295801989)) (node (lf 9224444023324234498250) (lf 828753601907441700) (lf 9224444023324234498250) (lf 9224444023324234498250))) (node (node (lf 1140957193) (lf 105563317338136) (lf 1140957193) (lf 1140957193)) (node (lf 130304007577741) (lf 116556286443604) (lf 130304007577741) (lf 130304007577741)) (node (lf 43985633099788) (lf 138001998348358) (lf 43985633099788) (lf 43985633099788)) (node (lf 8121139288) (lf 7969876249829001691198) (lf 8121139288) (lf 8121139288))) (node (node (lf 47832447000599) (lf 7822239236948668891180) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 1103464381204840456) (lf 1482805) (lf 1482805)) (node (lf 981901281160872082) (lf 8191029983444245594120) (lf 981901281160872082) (lf 981901281160872082)) (lf 3211559)) (node (node (lf 86321998758028) (lf 8634085131775761973300) (lf 86321998758028) (lf 86321998758028)) (node (lf 35738356211759) (lf 1103486372243030036) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332690034775) (lf 1071957875780075532) (lf 53332690034775) (lf 53332690034775)) (lf 954846693215076376)))) (node (node (node (node (lf 548899) (lf 94567328825388) (lf 548899) (lf 548899)) (node (lf 15100797085) (lf 918834387595395126) (lf 15100797085) (lf 15100797085)) (node (lf 1581121) (lf 1130512368188047382) (lf 1581121) (lf 1581121)) (node (lf 6510329936) (lf 882806691967041556) (lf 6510329936) (lf 6510329936))) (node (node (lf 42334217805837) (lf 128650377510919) (lf 42334217805837) (lf 42334217805837)) (node (lf 1515687) (lf 105561170149440) (lf 1515687) (lf 1515687)) (node (lf 14564253833) (lf 1130522264866586662) (lf 14564253833) (lf 14564253833)) (node (lf 131407344681134) (lf 936849888703545382) (lf 131407344681134) (lf 131407344681134))) (node (node (lf 10403094675) (lf 981868289704280088) (lf 10403094675) (lf 10403094675)) (node (lf 12819243183) (lf 835670) (lf 12819243183) (lf 12819243183)) (node (lf 6375989323) (lf 1103503967247908926) (lf 6375989323) (lf 6375989323)) (lf 3285391)) (node (node (lf 84122774184073) (lf 94566053756972) (lf 84122774184073) (lf 84122774184073)) (node (lf 65424633159703) (lf 1130514566271811592) (lf 65424633159703) (lf 65424633159703)) (node (lf 48934106488855) (lf 8781650052977196253192) (lf 48934106488855) (lf 48934106488855)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 837769595577647158) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1008911880251736216) (lf 100062404050998) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 1153027620231119024) (lf 134702523695130) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 6913024035) (lf 7453250300183650320406) (lf 6913024035) (lf 6913024035))) (node (node (lf 7527046286980976582794) (lf 702645112806801432) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884478223274941366282) (lf 119860458373196) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979623499) (lf 1130517867088445482) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023669) (lf 8781650071668893925418) (lf 2023669) (lf 2023669))) (node (node (lf 46732801187861) (lf 7527082315773431414812) (lf 46732801187861) (lf 46732801187861)) (node (lf 11216124835161333678124) (lf 14630715482) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1712209) (lf 1130522267014070342) (lf 1712209) (lf 1712209)) (lf 3162383)) (node (node (lf 50031738724379) (lf 11543707692) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416639157) (lf 1103475376589717516) (lf 12416639157) (lf 12416639157)) (node (lf 66526426865689) (lf 6051207673089068548108) (lf 66526426865689) (lf 66526426865689)) (lf 3178833))) (node (node (node (lf 11074117765) (lf 12483354682) (lf 11074117765) (lf 11074117765)) (node (lf 1351717) (lf 954865381355978810) (lf 1351717) (lf 1351717)) (node (lf 8338874188302428700867) (lf 1130500274499485732) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 6272640667264605274138) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 1695889) (lf 819738703118647320) (lf 1695889) (lf 1695889)) (node (lf 26941055131685) (lf 14227783764) (lf 26941055131685) (lf 26941055131685)) (node (lf 129207314768067) (lf 1103496269726875696) (lf 129207314768067) (lf 129207314768067)) (node (lf 2007253) (lf 909834889216999492) (lf 2007253) (lf 2007253))) (node (node (lf 117108525670533) (lf 123155772080156) (lf 117108525670533) (lf 117108525670533)) (node (lf 3557187603) (lf 15704342630) (lf 3557187603) (lf 3557187603)) (node (lf 1008921229322190992) (lf 1103512765085892696) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326231)) (node (node (lf 8043618171440365453450) (lf 8634031088580233429044) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 32438948806682) (lf 1103464382010146836) (lf 32438948806682) (lf 32438948806682)) (node (lf 51683154083866) (lf 6494019602851450667020) (lf 51683154083866) (lf 51683154083866)) (lf 3244399))) (node (node (node (lf 9739988966106397196292) (lf 1053962168632688730) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 12483084346) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 56630687883331) (lf 1130534359360454692) (lf 56630687883331) (lf 56630687883331)) (node (lf 9224444022773874507946) (lf 7010555471708161441828) (lf 9224444022773874507946) (lf 9224444022773874507946))) (node (node (lf 5435957257) (lf 8043735262827291246616) (lf 5435957257) (lf 5435957257)) (node (lf 1062946280693907596) (lf 116556286525524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 138002669437008) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056379) (lf 8191291221909447508030) (lf 2056379) (lf 2056379))) (node (node (lf 84023517546404981246148614) (lf 819749698234925100) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 29140413874196) (lf 1130493675550572552) (lf 29140413874196) (lf 29140413874196)) (node (lf 48933972254741) (lf 7969741112153366380552) (lf 48933972254741) (lf 48933972254741)) (lf 3326247)) (node (node (lf 6375596059) (lf 98964100399156) (lf 6375596059) (lf 6375596059)) (node (lf 11732417495893935505438) (lf 1103496267847827476) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 105784551419033653416149022) (lf 8781650055176219508748) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 1053925885017407512)))) (node (node (node (node (lf 1335429) (lf 94567328956460) (lf 1335429) (lf 1335429)) (node (lf 10537345169) (lf 954863183406465078) (lf 10537345169) (lf 10537345169)) (node (lf 4362584112) (lf 1103500666028621846) (lf 4362584112) (lf 4362584112)) (node (lf 141302345490641) (lf 972878684514615316) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 81000834017453136398098442) (lf 15704342539) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12416491657) (lf 12885737536) (lf 12416491657) (lf 12416491657)) (node (lf 14027366537) (lf 1130534359494672422) (lf 14027366537) (lf 14027366537)) (node (lf 62129856716849) (lf 7969849215037097885734) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013723795) (lf 83570937593880) (lf 12013723795) (lf 12013723795)) (node (lf 16040452267) (lf 917590) (lf 16040452267) (lf 16040452267)) (node (lf 7449862223) (lf 1103490773510832196) (lf 7449862223) (lf 7449862223)) (lf 3178761)) (node (node (lf 14563877015) (lf 981879284820557868) (lf 14563877015) (lf 14563877015)) (node (lf 105015642841255) (lf 1130522262853320712) (lf 105015642841255) (lf 105015642841255)) (node (lf 52232641372183) (lf 6124985642184786214924) (lf 52232641372183) (lf 52232641372183)) (lf 3162439))) (node (node (node (lf 2483101701) (lf 981884783653765174) (lf 2483101701) (lf 2483101701)) (node (lf 1335331) (lf 12214648886) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 1130512368456482842) (lf 5033746499) (lf 5033746499)) (node (lf 6778798148) (lf 891813891356016662) (lf 6778798148) (lf 6778798148))) (node (node (lf 253969) (lf 7822194189957278826520) (lf 253969) (lf 253969)) (node (lf 129204361732267) (lf 112158239932492) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291179273090748661770) (lf 1103512761998884906) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007219) (lf 999900284157935664) (lf 2007219) (lf 2007219))) (node (node (lf 83418980840616371454885892) (lf 819740902141902876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11879702701) (lf 1053965466160939104) (lf 11879702701) (lf 11879702701)) (node (lf 53331750395921) (lf 1130534361642156102) (lf 53331750395921) (lf 53331750395921)) (lf 3293455)) (node (node (lf 85232590831888008332066826) (lf 819754096281436212) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 134702523580428) (lf 12953526453) (lf 12953526453)) (node (lf 12691900407449987498008) (lf 7231799293808627335180) (lf 12691900407449987498008) (lf 12691900407449987498008)) (lf 3342673))) (node (node (node (lf 13221798021) (lf 112159515148364) (lf 13221798021) (lf 13221798021)) (node (lf 55528894275589) (lf 102262635151418) (lf 55528894275589) (lf 55528894275589)) (node (lf 11953868503918561476612) (lf 1130507971080994852) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 60480320979018) (lf 7010528444612839030810) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 1302663) (lf 8264979098121896673304) (lf 1302663) (lf 1302663)) (node (lf 26391299309604) (lf 1008922872280514644) (lf 26391299309604) (lf 26391299309604)) (node (lf 8634058123378647646346) (lf 1103503966308384816) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 8121147479) (lf 972886383511928902) (lf 8121147479) (lf 8121147479))) (node (node (lf 7822122132367603810436) (lf 85769960947740) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12550840499) (lf 128650914431082) (lf 12550840499) (lf 12550840499)) (node (lf 6107619411) (lf 5460866824533992112136) (lf 6107619411) (lf 6107619411)) (lf 3277083)) (node (node (lf 1946370068) (lf 1008905279020646452) (lf 1946370068) (lf 1946370068)) (node (lf 1126004372998078634) (lf 1103473178103300116) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122610245001371) (lf 828759097855049740) (lf 122610245001371) (lf 122610245001371)) (lf 3252619))) (node (node (node (lf 1122437) (lf 14630469639) (lf 1122437) (lf 1122437)) (node (lf 88859811120685952352403462) (lf 102262635364410) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12027736550504854511622) (lf 1130500274633703462) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 130307833036972) (lf 7969849213937586257956) (lf 130307833036972) (lf 130307833036972))) (node (node (lf 11879456909) (lf 8634031073187070640152) (lf 11879456909) (lf 11879456909)) (node (lf 3288719403) (lf 119854821228630) (lf 3288719403) (lf 3288719403)) (node (lf 130305886822541) (lf 138003608961118) (lf 130305886822541) (lf 130305886822541)) (node (lf 2105581) (lf 8781650082664010203198) (lf 2105581) (lf 2105581))) (node (node (lf 6715326495144419672198) (lf 8633913990591875072044) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1098979476296319140) (lf 1130496974085505032) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 48384216432660) (lf 855785093397463048) (lf 48384216432660) (lf 48384216432660)) (lf 3260715)) (node (node (lf 1302683) (lf 12080513076) (lf 1302683) (lf 1302683)) (node (lf 106115691405487) (lf 1130534358286712852) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025195727) (lf 7010438369321756573716) (lf 123710025195727) (lf 123710025195727)) (lf 819740903416971292))))))
set_option maxRecDepth 524288 in
private def p39713 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f7c39d501b8e7a3d340b946c9851a1b223c4c71b0f11406680b8c4903f6300280bc1f303ee308a80ac00908f5002e18286f50de60cd47cf878300160194034870b1812305c3bc8f5b056e404e32d8c18a017021c0448c309fff03e407a8b9a8d930c840468ff900de103c37d86f70d9a1b2c17a8fff0406104420a841707320e8c07e80eb1ff63e54093900b194e30446628c39061607cc043850b011a1b2c36480651f3e03e407a8cf7170e013c2908523016a3d2427d8456a01b403480782d7202330d40f98c0ca01f30c40f98c08a01b300c0f98c2aa01733148058c5a9f2b02340f68f94a0170b5c65350098f5a12fa3a6c7e10e99401e03a9005819e3e667cc871ea007167c0bc5001852e329a3afc7db0ebd3ffe19086f705023ff610184149ff31bdc379824f05a53fd637b842307321032789c389082e3fca207c40f1faa3392207cf13081e1bec19482f5063a3f346814fef8602019c37b80cf1f3e1cec20b8713081a1dc41c482769e27080c7894fe99f4e105c1c4840c9f773eec3b64f898dea3e5c7cf8d511f263eb2789cf1303123fbc7fd8c4b1ff20e247fa8ba700c6103c1768ce505d2330417f8fe90e161d343b68fa7193e0e8c6138f891fef07cc0b94fe99e2606247fc8fef081e0bb46728ff5174e03d403182e919820bfc16a86f70d9a1b0438f878300ea3fdc19a803d082e2ffc20881a906420eba789cff907123fbc20782ed19ca3fd45d380f500c60ba466082ff1fd21bdc789841104660c840f68c9f17fe3e9c01e876d0e161c7c03a8d0303160e6c6134ffb83d23f427fcc6f71e2610327fbc0630312065403a803d17fd3fd614f8d029fe70cd47aa82769fe31f843b64fef881e3f547f54fed8fc61d6a7f5c6fb0dee1bcc17b82fb01220c747f24fe9881e1bec37b86f301a2034c06a8411069203f417b8fe785f63f9612682d29fc7080c37b86f50c1a180c074822908213f8627186f50de63d6c27c84f71a7e34b46a8843b1fb635747efc52b0c193f763f0879e9fb7143c03481f7019e1cdc39d870b0e261edc3d185410bde11e27ecc75b1faf1f8c39c4fd584061bdc18b8fd388521042207c40f1a053ede7db873e9fa31bdc37a8fcf811e07527c7c6cd0d8201b403783af1f1d103e2078fcd8dee080c7e5c42508213f261048f86881f1bdc2078fa89f8b04540bf440f81aa036c7d78cc1081e0c5c67282d718ee0b645ea805701620c8464f83890736309c0f481ed1f893f1e3a987db0ee53f16625811303e6019c5ff829f174e062c01e80f51f8705cc03a8fc18e9a3eee3f0871e9f471f8c3a2440f8dea26842078f13884a340a207c6f7081a103c37b8faf19823f042088321081a3e8c36686c1184e0ebc7dd83bd136e3c4c4634fc18dea1bcc108820d041235746138c4b0ba235247ad8d3f0b3e26627d7c6f70de602447d74fbf89ee13727dec0e90c193eee7dd8f89821a044c7c44f4781263d1a7ddc0650dee1034208838905fa0c840bc8c9f1f731d541228fb784ee3ed638d87749f6718c432f4fb18eea033c38d873e9f431bdc37a8fa09f5f0c741674fad9e4e35727d1cfa3189607cc6138d031f571bdc1cd8fa9884a10327d1c1f1018a02fc37b86f5011e07540f381db03d22ffc5ea804301321cb4387878503e2032c05f86f71f46104420b8429066a33927d3c24504ed3e8e0f886f501b603a47d18fa58c1a35727d1c6f70dea07ec0fb8c2718963e8608e81d89f3f0cd47cec0cf1f371e0c7ccc7e10e6d3e5e37a86f301f20cd43c1870b0e6e033c286850f1f213e5602a80b09f271bd4379851b0a2e3e4669f8f5b1a913e3e37b80df01c210527c6c6f701a63e2e06a84149f13312c7c3c6f70dea3e1604781d89f0714bc3064f818dba1bb27bfc52f0c55103e1cd8d02881b103c072840c9efb1bdc37983250d3a039c2084f7b8dae11ac2c34f79814a14227bbc1b703bd3dce36c8f728ddf16b43774f758ab615ea7b9c35d07013dc62d786149edf0f0c7b6c6d706be054c1c04f6b8dee0f841f1836b05993da601880330c793d9e37385af02de168a7b2c31d05953d8e18d82cc8ac715742b18f6188be00643cb87e10e113d7e1f083e50122093418e82cc9ebb14bc7a04f2f889a3cba7adc0930a5211342704f598db20efc1bf4f57822a05727aac76d1ea71f843c143e58dee0f927a8c0d701ce08d2000c009000a0004287859708f205d47a7c7a51e9b1f6c3a94f4b86be0dfa7a4c0dd01c600da7a3c52b09c13d160818201033608ca7a1c53301d515be08d856e9e8308143024f3f820608040cd82349e7b17347938f2a8f931f843e44f3b832a08f608a815e846f08f406982369e73039411c4f378de61bdc53e4f35820e0d32799c5410f3e1f843db4f3186321a6a797c0930a521362796c6290e05187e30f87029e572e5c2e88ba294bb1bcc37b8a5c9e5308cc11a8f238e0a1c0a303c093088e3c8a301c60701ce180a793c2051e4b188429286089e4713cc29084d89e431b842dc86ee9e3f093c1654f1d8d961af478dc67d0e053c6636986c5040e08241d64f17896e176278ac54d0aaa03aa789c6df0b621bba583c12503a52b7e7898adf0b522c1a789c5ad0b662b4a788c6e10ddd3c3e2b38569006d3c363778f0b8d5a0dca1e9c35907d20f4a784c24f06360a12783c5ef0abe1752782c32f05bd) (ReplayFast.packedGroup 6 0x196c592506d8a321474698471ba09e1bdc37a86f30e36322c61f8d311a46196c3b88a71164a1c4c0dc90668e3741b4691877512461c6c5cb87a7208d41b637b86f50de630bc647865b087e29c4592847b03721c763d480cf0e3a1d02491c76d0eea1c2c38d871f0f4e248a835c6c920ca0234827820d1f42103c38b830518f632c45bf851d01ea416c080906b01d23efc65a843f08f61e7c3d3870b0e361c7c3ba8079000e09e2835c20d1f4230c4805806d0dee105407583890a4a09f465e877103ee41a638990678e76033a832c08d041a1bdc379831d059e1054174839b0559416e7ff83050dee1bd48058c31196232dc5bf851d0d3e2c9c53981b9202b033c39b873b0e161c4c38f87a31247405403c4825811a1b241068fa1081e1c5c041882520b212ac82d8922a0c71f7c3d15061863a329a825c20d1f421bdc2088415082e0e2419d87830e161cdc3b680cf04fa412a82fc2e9059d41761068aed80da0e6c0c249238106248c36586b905561294256858716b22bb42db8cfaa0b7083403686f70de61a7c65b831d05a600c40c050598956415282bc7750fa21e9a82ac089209e0c1481f90551a461db43b8870b0e261e0c39d8b530d3e34cc6218d4f0a3a07dc0674b538dee1bcc5a98a7305660ce282ac089060a1bdc3798c93185e326c289869f03ee2d4c53980cf05661cfc3c48338a09f019c0348c8aa07f022418286f70dea1bcc81f85130d3e2d4c5938a7305660ce43c1870b0e6e1db40678d23209706e4617503f8dea324c6998d230a3a412a412c0fb011a1b24106840f0e2e0c1437a80bd018603e4412903f0956324c6998d2320971dd438d87a708f610fc7ef8d40a07f1bd4793820d00da1bdc65b8c931a660c7420a80eb071214ac13e8d410eea10fc808c71b0f4e11ea412c0f9017a023418286f70de6349c8088825095632dc649831d04f240ae11f82d2a02312ac6a74d279a4e35367d58cfe9a4f02f418288251a463eac6414d23848a09e2412c0f9018602f43ba871b0f4e20947d58cee904b11ec23f843b0b22209424f84a91a4d209669184a31a991c5e364840f18fe019c187903f104a02348088717041a412c65182452056066c8278ce120aa09e43ba871b0f4e1264668847b08fe10ec2c88ccd0946337282ac65109323342827c20d00da0c3c82787a70e361dd4820905387120612827d03f00ce3f8c297852b19a23354826c651208f10fc23d502b98fe08348258ca3048a3e8461a80ed01760c3c03386f5170603dc66c8fab1e4e0ab4670805720561c3c3b782790ca240ce2488cd0a057023481f877b0f5a40cc7df8cd50cb6174415b84c105aa138c05a4fbf811a1bd43798fbe8e2f404407680bf104a103c3648c7f061e019c60682032096328c122904717063fec8158c3504ee044c3b987170ea605cc0c4818b198a2fa421281ed0465411e1558cc4a08710fc2cf8480a023080c412808d0d9231fc20790472096328c82680e9209e4044821504f848a0c3c03386f50de63e8461a904f04f219446688f5b19aa196c7f18ce120a31744598504f9f4230d481f830f00ce1dc4389873b019e07dc7f18ce0a09b1b2463f840f104a412c6518245011a411c81f830f00ce1bdc37a86f30d9a1b04208841507760e247c780fd075e09dc0758fa10ee230d4389873b019e07dc670852f0a56334466a86510cb629c40dc8b24a097023481f8c7f061e019c37b86f3063a0b3c1748411082a0b4c1dd8389047e0ab413b87750e36129424c87a7199a334421d90498ca211ea823c6f70de6021c0448c3519463e1c18e904580620b4a821d03f061e019c067873b0e261dc4815904180ce1bdc37982771f4e08fc651831d05a540ae37b8389205540467fd9010a07308a43044825904a1bdc815c40d084a3312412c6c9081e080c8158cd918fe3fac7d78ca3048a0c3c033838904ee1dc4389873b0ede1c3c3d68bbd010a40fc36686c1104a033c0778b8320720aac1d7503f8dea1bcc28c851d207b33547ad8cd0a0733e8461a806d1fd63ebc6518bbd010a1bd4793810919c2147c06780ef1706066c8199039080640ee075802b030140e60cd8fa100da3d140f78115030140ce28f85210a463354668865b087e174426148258dea20947d08c3503ee3c9c670502b98fe3fac7d78ca3048a0c3c033838904ee1dc4389873b177a02140798513019e07c44128fa1186a07dc8158ce09f43023c7d0502b80ce0214289830f0ee21c4c39d80f3019e07c43b7870f0f5a3f8c295852f19aa334432d84e7087e12fa7f1c6f50c1920960f88c0d202207ec7e88fe319c11b2620786f706421b247f59033207207c4208841507760e8c662841703e202fc185808900de1bd45e082d9104a0cd43c187850e161c3c3bc872d20563c9c084901901d63f440f3852103b602640038043056e196c5fa502b83e226d434f8c1d03e60a346218c6d1fa2076c8155039881e40cc3648feb1f5e0c8403786f704063f342088415074633145e084170dea0b6481b850b0a26147c41280eb021208c43048d4ea06f022416c80f1001540d67ad8d3aa0671b247f58faf200140c637a85130a3e32dc7938cbca05f04340898fc9186140b603a800502e540ae07880452053026419a872d204f1f8c3c250258126408e29080eaa037406c06750218fbe1d4280fc751203b)) (q (ReplayFast.packedGroup 6 0x2d4845c54f047542167d7908b210a403a845cfef048242261508c52a10b3ebc1048f87022e2f947e881db00ce0c1437b86f3084a3fec2068bb90712010c04c872b0e5a1c2c387876d0f0a09f419c86831361414667d86fb20a241d615082f4a0a30cc436488749f1b33ec20783310e2e1b247c6903990ea30227c6c6fb0de60abc32d82a118060bd48284cfb866230443648331066e03a410186f70d821b341d7840d19f607cc0fd86f5187240e467f4cfb8d920cc419b831d01b61bdc36086cd075e103420b82031f1a41ac207851901161c5c18286f50de6329c32d903717823fec61c811320ea3c9c67f85d1210a03d45c384a919f6421e2c98afca10b09140338fef019e0b5416b873918b61c3c02b875b0162420e0ed81bea0eb103c3648331066e0c74653865b20d614640458717060a33dc07c869f20e9420616b8bb0a0d71b248358c82a0ff00f403a507d8dea07cc0fd8c2f193640e681c8fd0a0d7103c3648717066221d463d865b0df61bcc15082f5189e414616b89b090eb0c7419bc6f70d9a1b041018fcd075e1052198c6c9081e1bdc1068331066e0c7443a8415073633bc3288c829f3b323c3288d30866f0cc41068fa1081e1c5c18286c90dea1bcc805906b20a241dc19b8c8f1eb6413c645851d1fd6225c3418f9ca0f31f8c3964f9d8dee1bd459a8a81056606e44d0cf9d0671225e36487171fd6103c44b89a09fd703e40788c931e7a2ed24d0c40f0d921bcc37a8f5b191614748278717060a268419c87830e1641e459649a185ae313c1508c82912f1bcc34f8c931e7a3fac5da82d913610cde20786c9041a3e84198905120ee41ac80587170dea1bcc19b8f5b112e1a2616b8c69054233ca19bc40f0ca209140338717060a1bdc698907d0d120adc3bc877b0e161c3c3c1876f1f4e0e242068417066e0cd434f80f11a663cf45e34689881e194438b86f70dea1a2434190811e7a3fac5e389a1130603c483f50818e2e1bdc37a8d33166a2a0407c907f83723fba83ec40f0ca21c5c18286f705ae0b646328bc705463cf46998fff0a261a7c83a82b3150141d612280670dee1bd43798b2d14f241d40dc870b019e1e0c39d833b0e26105c3b8840d20f70e247d350778dea1bcc6178c410ca23d6c61f5051a0d608347d083310e2e1b2420786f30cb641446178651187e2d8434f849118854146207906b041a0cc4364907720a141ce37a80f91e4e324a828c65b20a2326c8258c8b0c9a191c32d9072a0f31cdc3bc82b70572090c0dc8c4f019e0a8c07a8b7aa0ef103c835865b0662193c3249073a0e6174c35a83d11e6d41d639b8779019e06e415d50738dea1bcc598506f9a66412c6a750518dea1bcc828506b841a3e848058331081e1c5c18286c90dee1bd43798c7b1862019c3288cb11eb6412c8358cb5197a14640fb85d1019e1cdc39c873b0e161c3c38987830f5a1dc483782770712103420b833b20e31a0c598506f8de61bd43288cb11eb632d428c801709862c9e3418b348e37015c0584331841a3e842078717060a1b2437a86f30e363d6c825833110ea31ec65e8c31196a147c045906b00ce08348258cbd0dee07dc59380cf1f3e1cec20b8713081a1dc41c4827c964f08348258cbd0ba207dc0458067164e033c835c0f901ea32dc2498b7e964f0b5404580670dee1ce439d870f0e261d6c3d6877104fa09e41c48013002e3e3420a81bf097a036c0ed84e3012e02dc5dc487589322c9a198c20d0e36412c7d0840f0e2e0c143648331112e196c82a8c2f10ea326a82ac08900ce0914691901d856e3efe3b7899d8fc61dea43ac40f0d921c5c38d820d0662225c32d8519055e022418286fb0dea1bcc0fb85d110ea267417a82a105463efc067873b0e26320c3b88d229f7f03d45c348978112083482586f30dea3d6c7d08c41191e351c0fb82450a3e3fbc07c80f51a82124c5cb43318112412c37986f51eb63e8418282d505ae0b6444b869f06623efc6208c8f1a8e07dc0338d230a3e3ec2804d01d0ee13efe37a86f30a32196c7df900900ce415443a50098a32196c80487130ee2348c832c491192540263eb86909f7f02245e88c731936353c046805700ce040405a8d2309c613ec3b78d290e1e10f48044897a0963e841828fbf0a32196c34587d70e261dc444b8c9b20b3019c69148978dea1bcc44b8b2d1a4641562e88c2e9f7f0b6416b82d50112412c37986f51eb63e841828bc91882323c6348d4700ce348c02b851f03ee1dbc3b8870f0e261d6c39d87d7019e1a2c07c82b31f7e3502825c52f1fc53efe04686f30dea3d6c7d08c410202148c0588fe303b6351c0fb81bd02223e545fa4b578de620941598b569f57033c04d8d278e6e1f843954b278dee1bcc048831d059e41947f54a73811a013c05848258dee29da38dc6c9209e08347d0840f0e2e0c1437b86f50e363fac7d7900b104a2ee463d8cb101e214744d68b7f095632dc34f8b2714e6412c7d59060935b00ec491807904f21c7c00b870b0f3e11ea412c20d1f421c6c7f586c9081e1c5c18288251a4e41647df82d913593efe8278bb5178e2da4691851d1245349e37a80f501e22da47938d26904b415407c80f117991c6e364820d1f421c5c207882520ca402c835871b1ffe415238dc71b1e7b14847df471b860a1bd4379906d0e3603d45b98b971e7a) (q (ReplayFast.packedGroup 6 0x7fc157842f1ff61c8c5de82db18ad42660ff8ffb17820b6c62d50858df2425412b86f32109425e7d083e72111425614e8436a1131b3436086f314860eb414b83b29efb1ae436686c10de60f541ac8353148627ec1db838106fe3df47e48fa107593df636686c10dee30ec8409089082208341d78f7d050e1b227d0c2071f41424604786f50dee4242849c08f0dea1bdc01d803d178a2fc4848c11703d6075a844c6f318720eec1df89bca1030c9483fc31706613e5607e8f94a0fb1bcc192906b8a4e1a623a2c7450fc61c8282acc310cb63102828c55d0d693cae7958b72a07314c434e502f8de61a72808c52701d5403e2998608a01b0ca419883251f51400e0328cbd196240bc0fd90029fdf10fc00c468b8a36145c3454feb8dee08341cd84149fd303ec5394fc9822e3f227e5c6f71f953ea637986949a6f0d4c1b94cfb8fc21de2391c72321022ee25c7c6f50de632d47ad8cb096af024418e86f70de60b3c16982d5047e3fba5a9c41706752c4e37a86f309ba3e34271803b01352a6e122865104fd26d63ef8770914b30245f28b7f10eb062c0b947d781ea03c45b4472385ba0b6462947178fbe1c8a389c06720fd1c2e32d8c8e8d17323c7ad8c8a872f0194067901f02f10e3e37a87d686631b2420786f70dea1bcc38b8305066233ec1c78c8f180e3fac0498f5b00ca322c28e868b072e31ec044870b081a0e241018fcd01d213840198fc9185e07cc08980cf0e761c4c3a881790faf167c3068c9a8e170e3c3648cfb191e103c38b8331084a1a2e37986f51eb6322c28e8c0700ca3fac18286f70d9a1b041d7840d04060cdc20b80e9063a41f463d903701122ed40678f3d0e6e324c385869f0f060cea1c7c331081e1c5c18286c90dee1bd437986cd0d82019c1c783af081a0cdc06d80e9063a1a2c7ad84e1006610e47e487d7182e302428e86511a4640443ba47d7a0161bcc37a8f5b082e019c1828ca719de30e4122851d0ca207cc13c90370ee22f043898f3d0e7633dc387c0f9019d1a2e1c78cfb19e50e3e150838e872f024c37b86f50de60c74169803509c2039c7e5438fa112019c1c78cfb0662103c38b83050dea1bcc15583971eb630646348b97048203d401f868b0e1e1f5c19c83350d06105c13c876d0e161c7c03a818f1a86080c4da47d780ce1bdc3c1870b0eda09dc1c48fa88e1f03d403383051a82144c34f83390f061e1c38587130e6e1db4391827700ea05ac45280ce8d170b5416b8faf19690e5e155806719f60cc42078717060a1c3c3458c6918ca2ddc43a851d0ca21f5c636869f124609f45ac83970dd91f5e5bb8c6500ce3cf44d68bb08d17103c38b8cfb00ce0c1436482410fae2e5c7ce906d1a6203d434549b58212225e312823a8faf103c38b83310e1e0e3c3eb86510d061bec7e6831d05ea32c416b89b48faf1c5c43a809304824224033840f060a1bec37a86f304f21db4385871f0fae2e4c01f80750316063c5f98d3704063f3421280d501d208cc11d84e109ba07b4312888d888e142243ac0f501e23ffc79e8b688faf103c28e876d0e161e0c39580930e2e1bd4379892310ea3cf4290860716d213745c7808505ba011c3eb4875881e1c5c1828b9b0d3e0ce45a982d51f5e2dfa3ebc4e301391c3e033830518062dc460b824101ea1474328868b924609e21c7ccfb0662103c38b83050d921bdc37a86f30d9a1b0443a840d075e1a2c1c78c0718323d6c1508c171806194416b9054871f1b2438b833119f621d434580890d821b3437b840d075e0e2420786f50de601943eb8093071e3f3407484e10066225c7e48c2e871f1b2436086f30dea103c38b8cfb0dee21d420683890d9a0cc41d7868b00ca1f5c7ad82af01120c141228fa70ede1c3c3bd82b705ae0b6415582a104062ec46328b771ff6147407a900d071d1f5e0448305191e09147d3876f0e1e1dec15b82d7054231a2345cb571fd2019437b840d0712103c18286f50de6024c7ad8b1301d20c742708c7b196200cc28e86511f922a6c446827d201e1dc4389873b0fae033c199868a96271bcc37a8f5b01261bdc20880e70422138401a82d3162631ea5abc6f70dea1bcc60c8c0901260c741698411006a039c270487586621b245ab903916ae33ec19886c9081e3fa4828887518f541860738414a0a31b343608425075e418437986f51eb6024c37b841501ce0844270803505a62c4e6588cbd0ca2167c5894fe990ea32d25abccfb084a33cc3648425081e1c5c64186f30dea3d6c1828cef0ca22d5c82a4f8d8dea1bcc0498f5b09ba2f1c27b8d3299f733ec2128f8d20d64144122840f0cb6019c0458717060a1bdc379840d07123e9c3b7870f0ef60adc1968aa29f1b103c828865b1f1a33ec835851901161c5c182838f03e207cc7f482d705b20a846158ffb176142363798aa29fd3091403386f7056e1de43bd870b0e1e1e0c3b78fe90669422637b83c5077a10321c7c24500ce0c1437b86f31fde033c16b873b0e261dc47d38389071e1034842c3bf06e627ea828c40f0e2e0cc4045851920d633ec7c69051211a42147d7902f00ce0c1437b82031f9a109406a80e9081a0ef411981db21223fec5dc82dd2111424604586f5201e30c406787390e1e1d6c0df85d1211f183465e508d9f5e03b407c80f501e232dc5bf8bb9040610940d6804f011a) (ReplayFast.packedGroup 6 0x39437990f5861e1a6468e50f382d2039419b50d3866e34622f9c68b02d207fc0f880e501b21b3436086fb0de61bdc1f3830d07220ecc86985f3108e08148788ce101ea3f0c0c58bfb141a0f3c0db8cbd12820b4c16781ed049a0bea878c2a719fd28d612283cf05aa0ad2423c205189117ce1c890d3061a28d40ff81f101ca03640318847145a164c2cf85f3188a30fc87880cf0e761f7c3b8902aa13f1f7c84f50f183fe03dc2478c42946b434c87781b71282085c51a85ef145943be37b8a0c8d1705a40ff80e701ca036437a86cd0d821bcc37b8c2f066e08141d98c8519361a2c54885d1191e3d6c2708c8b006a167c1698c7b079e2982548c6f50dee434c1f48a688d17039407386f30d161a6464f4a4f8dea2a42345c0e502d20cdc64286cd0d820ecc0ff8c2f0dee1a2c63d83cf141a293c10c88e502de2982345c205193603940b48337190a0c4434581ff185e021c0f880e701b2018c37a86f30dee0b4c167803505aa138464785d11522320c2178c7f01ea3e7a872c06321c943b61e783f4a1d71c5c3c3489d81ca036437986f7047e091444e50e980c601f2873c60f0c05439601f8074a1c733048578c76a1c3018c80350df86120bfc6644f7d80c63df2848c03b007a2ed48488be08d171bd4379868aa1bb0c446604c53a162329c1448c52a1af039c07280df01b21bd437990d71a19436e63b82891a05436607380e501be036437a86f321af138401a8284a05b039c072902e9f87018c81687d10eea09dc00980071f8540b603187270eaa40b286ac51f1f254026804827ca1a71bd451850d1819e0fe439e87db0f21433e85d8baaa19b1bd437985170a3630647ad8c16a19733241c88c0ca1931bdc18b87b2a18f40843ae4fd78032033c7eb870ca18b1cfc15a87818fa21e027f2c6f30dee315c65180911fc9430e08a90c0a17f42fc62550af849a42ba860c06d041e060285fc3cf19811e6e3ef879aa17b0c4c63d47a98f2a1ea285dc08d0de61bdc17382cea1730c6434c50b79a4e033a85ac739019d3f661e780cf1fb206f2859cca3079e3322858c0911f3142be37986f701220b9416850ab80c603bc85550ad83162fb2855c09900ee42a638b872ea14f0f3c15a50a58abe17bc2eb50a38dee082418b8410a13b022415a508986260b4a7ccc6f30dee3e6283ac7bf0f2a1cd280ec7810fa21cca7fcc08d01fe0bb438d4fcb9faa30d27ccc24f06360b4a38cc78100321f4438c4f7d9f3201da551c73f019d216e61d8fa118252086608835b9f4230e2139c35306e907561ad8f7d1f960754139477999d20aac5c541d59042216c7d08c1300ca332437a86f30dee07fc0ec81d51ff600c4019811703b62f145f8808501e2010c04c872d0e561f8c3f087390f0a1de455182d301d20bf418f84e106723474686869f0a3234440678f2703f63462551cbc5010a332465482ff056e09141218c8518be0a24674489d85a632a242dcfa10df21bec44e8aa32112216c21b81ff1ff60a8417d4aa390421b3436086fb07660eb41418ff905120bd4844489d90421b3436086fb211222841d983ad05063fe484e42739f9630ec139889d1143105c5518f36913b0d6c7e58c3b04e642247be8c3506061be437d885b086e2274618900b11420bd4617829f048a2dcc15b80f51ea71de47a98334913b1be47be8fcb187609cc42d8437077e407242dc6f30dee2272139c2731efa30d47e58c3b06060d6c36686c107120a0c61783ab076e216c80ec2af203a3cda53cc69f14f1407637989fb113f0d4c1eb485b80ce30c48058245203a3e9a139cfcb18763df41ad86f920ea30bc42d8273086e0eec44f507590423fe445049b1877610da450c6fb21120bd41448c38913b2a8c526427386b63df44108fcb0df209cc42d843707760f1444e48218df61bcc048808d05ee208244fc6f3040230041c88a42913b1bcc5218f7d1f9630ec1ad86fb0de61bdc1c889b1113a30040bf803105a641d242dcf37214a3f2c851806d185e3df461a8c3b06b61b343608aa307560ef442d80ed01f203c411d8c43175a023478a485b95460e2403383030de6216c1f688a120561dd43e8873f214e227c06750a78de6142c07586990212312c2898c42a057019c37986f72055216e03386f30dee216c19a87870fbe1dc4815cfa704ee40ac61850a59f960804851cc2f18761b3436086f30dee30041d9839115462822850c20308213f2e7be8fcb201a30d284fc77104ed427614482f49f9742041048fcb201a33127bec35b1ef9425e2118c389efb3df484086cd0d821bcc37b89b1068a1034208820d054e0a4c1d74f7d9e6e1b343608f7d187642241a28aa3054e425a84dc2a70755422637989b095471bcc84483e9154542263798a429efb0a9c7d086f31efa0d144d84f7d8de62a8c36686c1075a3cdc3798ce907d2290a1adc35b1e6d0f2e04786f30dee0f2a3d9c20908290f2e16882cf006203947c3435b9efa0f9c1e583d706b60d643d98fa121111ece16a86f50de61bdc618809105a20b3c00f8035049a093c06a80e905fa0c4c18f84e1185630bc61a8c4b18820b740338277011614645d68775016a1f4427187b3097e10f461e84fb18862d8634f8b60a12f0a4c1d543cb8796425c84cc2a11871425e61582d7186a42161538c3887970f2c1f386f3212e0fa455190852132)))) (q (q (ReplayFast.packedGroup 6 0x168637b85a0a23f2f5479e8d50a23b43bc6a3471981be42c400580ef01ee081488c8203219a0f3c100911b022640b406081ff201610fc2e88d5d0cb61c641438c72a19b34646888bc50ba2433288dd11117563cf460e5119997a2ee465b85d11e7a32d238cc063007e090c38c82baa22f3fd465351158e82033a889c3cf0de61bdc32d8a7ca223308c2e88c18a21f35742e88f90a21b1f7c3885105a1a644127c8c6f50de63e42885c6f50de6342c68c8f5b0ba23432884cb8f0ba232f2883c65b1a194416654830b1a39440e37a86f714d20f3c6048cbd0b3e17f2880c0cf1a471cdc3f08d22a1ff138c26e50fd831601da87cc4e30a8143de0c58174a1eb167435a400b81be0a4c00550f380c600e403c50ef8dea1bdc5348a610ba2167c60c50dd81be42c40ff90db83aa415462550d98cb6130a869c30921b940c639b87e10e3e018c80ac04100f13e4e2708cb498a7439c2a348479fea33fa38dc7170f7512ee18483cf002a005c0e184bb0575002e00580df052e33122d0c59f14c1002e816800a872b018c80a400b83fe037c858900b0dea1bcc36490370e360e5406f90b10d9240dc2d0800b0a3240c2005c1ff01be42c480586c9206e07c403180cf0e7a1f6c3c88201072a0fdc0058c09079e3002005c1ff01be42c480586c9206e07c403180cf0e7a1f6c3c8839507ee1cdc3f087830e3e08042d086fb0016329c6298289007e0bd419a80750e46062c7ca8be4801707fc06f90b1201607c41e781d50566002a2d0c1ff01be42c480581f100c633041028d5d1f26033c39b87e10f06436c16b8334872b037c85886c9206e07fc80581f101ce036403186f50de6434c1ca8c4b217e08041028c271aba044c7c980cf0e721cec3f187df0eb61e8c0e185d11a923d6c27090d91a7d0e5603181ff01be1b24858903721a6402c0f880e701b21bd437990f30b42196c32c9031019e1cec3ef87a3072a211c62082011eb613846008c3f21b310e42cf8478a0631bd4379851f21dd0e561e786f70dea29a40ff80df2162402c0f88063019e1cf43ed879107f60e241008395071a157c530439581be436460c438d872a0e3435a45a1a01607c437b8c312062080410280cf181232f439c873b0e7a044c3f187df0fb61d6c3a887cf0b362e3c2cf817907d229822cdc1130ba2195c0e185fd079a16842cd86b4a1e7402c0f886f50de60754450838921e640c41008205181232f408983970b3e2cc42e88b8ea1e70f3c79b50ef8a3a08147c450d79eb6351a869d0b120161bd4379871b840a30ec68e8ca91a32080460981130e3607c481586f50de6343486b8f5b0712342c868c59f072d41b68368d3f0a2a3522867c737019d433679e8d0ca11b001c03c5037a1be0c0c65440df8402037a81ac2450f3d3e6e7cd833aa0571bd437985170a3634347ad8d0a9f633ec4187831119093ec664f830d1a393e2681a8d469a471c7c03c4c158b321ad2508c6f5196a1744595489d8ca2348a2f9c6f50de61bdc1e78a6907f629f42e885cf0cb2323c20cc39307161ad20b4c65b14c9037e102816903fe07c407280d900c61bcc37b8c01180e308c0438419219a17cc60482d3006a40b4613830f01be1e7c07a80ef219e303206fc0e701be19442428c168f3f3ec413c45f382d2039c07286f30be61a7461345f382d2301c1838205184643340ff8c010dea1bcc2f98c190e371744345c65b166117ce20c81ff1802021c0f880e701b2018c37a86f31eb613742708c1709c600cc0108439088e194460a804108f61e7c3d087a30fc21f8c3ef87970e1a1cec22f8019019e15c408880ef17b22eac60881a903da057a20cc0e501b21bcc37b823f048a0b4c60441698d9a1b040b4868b083217cc1f383b314220e4444e830d03e2018c38d824107f209da508c68b083217cc1c881690d9a1b041f383b3113a018c07a902d142208146ae8087061a1bdc7c48cbd079e28327c4c1f101ce039406c86f50de61bdc16982cf006a0b542708f9f0a32351a508c063061a0e4407a902d113a021c0ff81f101ca03648778a110a3e4342508c6f30dee3e2485f82d5059d227618681ff03e2039406c902b07f31dc43ef878f07f11c6e07290ef079e3f9438d842f14211c6e65390af18b517ce0ff90f318761a2c0b486cd0d820ecc072820521a6106487b8ce90be61c6c8168d1c8e3733a40ff8c3b010e22740b481f10a3e1c6c15390ca98bf196c654471b861e018c07a80cf0e6e1cec3f087df0f061dc419d82790d0642322f9c1ff1876021c0f880d301ca036403186f30dee085421790cb01ea0c048168d1d0a3e3e7c16a82cf195240dc16b8bc50e36317a20cc16903fe03942f9820508320cdc61d441981ca05a42f990d30d16039c37990f321ea2274089808703e2039c07280630dea1bcc20c8d1101ee144406787370e721cec3f087e30fbe1c7c386875b0f5a1dc413c869d1a3a19446858f5b1a1a17440df81db21f243ee0048078a1f3034c06c8063003212f401c803b09c602cc5e24419913a018c87c82790eea1f443d390fb1a1a145c20c50fb81ce036437a86f31eb6138468584390b3e146c24050f981ce0394379869d1a3a19442488d0a8833021c0f880630e7e033c07a8418a1ef227408981f100c61bd437990f704ee1dd43e8875502f2167c6858f5b1a1a174451850f781ce) (q (ReplayFast.packedGroup 6 0x6740c2508785263524470c6f7210d193e32e85d11a9243540fb80870e3203d40778cd521762f222f9c65d0ba2173c86a81f7010e018c6a080f711c20bf4067873d0fb61e443278cb50be640be8408d0c8be717446a08d490dee0f3c2f98315205d17ce2e885f31a91421e7ce8a768c9f435404381f71a8203dc03182fd019e1cfc3e887dd01b6352437b831d1f320c4c6868c8f19aa1a7c540868f079a192632786490d6923862e88d4101ee19746a485cf21aa07dc043800b00c6238438c8cb50616033c39c873b0e7a1f8c3ef87db0ef61dc43c8841900de421c68691319faa1b22843cd411a921bdc1e7885901d6041c817ccd51a531a7c54044198616002c37b8c8f0832343420a83891f1910666478245061607dc04383cf05760fec32c84188e33018c37986f701223e641698c8f049a0c3c38c48e18ba2350407b865d1a9243540fb80870016018c37b853508ea238465a830b019e1cec39e87df0fb61dc43c88d29221610541c48f8d191e0e646794f8d80c63e9a694c5d11a9235041e785f314c31bdc540869f052633522f9c1f7061617ca470c0e301ba19742e88d4921aa07dc043800b00c61bcc37b8f9905a6323c018823f049a0c3c63480cf007e1cdc39d87e10fbe1c7c3b8807504ee06241c4817f082a44441c88d0c8cbb021c03186f50de62984470865d01263d6c2968f8d09c234ec65e84471a5201048178d4f1e7a2f44077908705fa0c641918ce119360b6412282b500f244be38b877ca05f021c03180f70a1e40bc17e83251a3207d4880465d8cba44b62938fda8cbb23846a385d314c2021c0318d4f01ee14347d482fd06460c9418f8c9b1a3232f412281f5019e1ce439d87e30fbe1dec3b882bb1f4e197420c512b86763d547d350478a1a018c823512980c611ea88dc42319fd443e7ea8ce081bf018c37986f71f320b4c64d824d061a037c63950ef81ea03bc5de4fef8ba207dc043806322322e3c077803b0a364402470c8e101d23f6e37986929a871edc2a148e1a05e298447085d10a6214b46988d4321dd348e7ea8cd491c31bcc83588e094bb1bcc37b809105a6009c7ed48e1a10e2384184910f0ba207dc530808700c61bcc8888d41022603dc28880cf0e6e1ce43f087e30e3e1d6c3bd81bd0d32350407b80dd01ae3fbc69182b491c317440fb80870dea1bcc4708a5d012614b401484e0a21f1bcc835910e9fb71bec37986f701220b3c16980eb049a3f6a887c06d14c2297418490870de61a6404385d11a8203dc0fb80630a22033c39c87e30ef61d6c39b87e10e3e01b400580dd01ae3fbc15a8d23037a043400290dd80ee42360c481809fdf018c8464d2383b61bec16a8d23016202dc02c85009a471bec37b85051792025c52a4a5d8ba207dc04388e11f1a29745c748e19a8214444704a61837206ec5308d23064a3fbc68c4d239fde34647e68cfe94c306dc0dc808700c6348c530853721ba0bf418c8325063e4334654902b199203bc01d82d9216e0262883c02901d53e4e293902e94c3348c04386f50df61bcc7c980930a5a137427084e30872111c284809521ba0bf419290cd14c2442a86ecf93210f14b48174f939a46174468683251f9a33ca691c5d10dea1bcc37b83cf1a46009c011802901c2038c1698f929fdf021c37986f7079e32f40488f99063e3e341698c9b1a8e08fc126830d18e600fc7f7906b1a9d3fbe03186f301ee143406787390d3a1f8c298870d1fde34ea6a1cd0d064a350a7dbcfb7019d40e607e80ea9a873fac6794d238ba20f3c6919109063e3e346a14fdb82020bea7c6c6f701221bcc18f82d3006a1bd429684e09a871bcc81c8d309a470f3c2e881b70372021c00580630dea1bcc28d8a5d0a6e04242938d15196a446404984dd01de00ec07584e301360bf485b4a5d8a361744043800b0dea1bec37988e1012614b426e84e109c600d421c84470a12297407e8a6b01d60c7c65b48e180c61bcc37b8cb51a8202447cc831f01ee238268ac52714f71bcc18f869894d7021c530c0f71fb5297637986f705fa0c0c07582d301fe328a470c2d3191e0934186871998d2037e067803f1a45002e37980e501ce07fc00580ef01ee037c5d68c431e7a1a6486e40df801603dc07780e701ca1bd437986f70406081438c8f8d11c240bc06f8a5d1a32351c6ae83cf02d1297647086f50dee29a406f80e501ce002c07b8719205e23840778f8d0406080437a86f3079e304c68e8d0d0cb629748438d1494bb080c00580f70e32037c1e78d11091e342a06fc0df001603dc38c88e1040a080485886f51962302465e8cb71602164c2478cb891c3002c07780f701ce1c647c682050406080406f90b10dee442c884911b079e23846a38a5d1a86164c5304a5d8e32039c00580ef01ee3e344708d41091e34c2470c719040a039407380df001603bc07b902f221e42c4884820322160f3c100911b0de61bdc2e8865b1a76441c6aa8a5d031e238410d8a6b0b5a29ea883c00b01ee08142478d4e8e3308141018201001603dc07780df21621bd437b902d0e32448c8839127879e29a2892cd5d0b3e309a883c6f50de634646098d1d1a222f142cf8f3d220e2bf2891c6f5181232f42cf8b008e3308141008203001603dc07780f501be42c488c911b219a0f3c891911d0ba21c6467051238b4244865e88f3d1a9d) (ReplayFast.packedGroup 6 0x173c3648cc922163f84688895d2199106616c84189fc31a7c540868c8b9f197486a808703ee0e3407083f714d625841858063019e1cec3ef87a30e6e1f843db800b062a193c2e78fe10de61bd47ad86f714fa3fac540c09300c61bd437986470d062a02323c09300c61bd4379902e8b9f021c0fb830b0b9e0f443234fe19a223fd467b46478de61bd47ad8feb0c8e0e52540c5470a8617bc27184790872137a535c1f7010e0f3c83483151fc241a418a8309055e435403180cf14d61cdc39d87e10fbe1edc3d18a8120623cf437b86fb05ee260c14682970e463312834c06f0126002c83480ed01ea03dc075852105263362834c30900de1bcc37a809321aa002c03180cf0e6e1cec3f087df0f6e1e8c1498a6b150240c429084dd209315440755031852e33da540c6f30dee29f437a8f5b012643540318a810d061a7c668902fa25211fc21c85ef162743e426f4a6b852e340a4aec2d90a42106687f895a87ef0e34070865d07ee10644ae80f501de03dc86683171625257632e80e1071a0fdc20c80930dea1bcc07484e108720bf486a81f7010e018c067873b0fbe1e8c83f865d12c2018c88590491909106615783e7079e0c9c37986f712ba10621fbc0e114d60fdc07a80ef01ee43347ea8b1287ef0e3432e8a6b0de61bd40708f5b07ee40bc86a808703ee25841858063019e1cec3ef8771113a0cc4642502f8662342a1fbc65d21aa0e3453589610de61bd40708f5b0dee0fdc53b8feb0ca23f5464243f7810e07dc1858063019e173c1e883f7200533be6858411084633ba1fbc3f71fd5400e00586f70cb3321432c841087ef1cec3ef87a30ca20fda7f7c3890829193e04986f50de6193a7f5cfd51a1529ae32e86f301c20e340fb80870dee0f3c4ae8a6a9a3b111c07f850894d729ac07780f7223d29ae64f824506121bcc37a809321aa018c06787370e721f843f1871f0ef60ad420c8ce51f1a0b642238bd509f2137a327c5210216441c2704419854e340a1c6c65d071a106485891311951106632e838d12c243540fb80870832193c17e831d0626442c6428cc90ca203d41ca464f883219741c6896101c2002c37b88570c9e3ec4182830f082231fc32cc4231905193e37a86f301261bdc169803509be138c2708521059e0b547ad90d503ee021c03180cf0e6e1f84395895b0c9e13e432c4961881e347220cc38d0de61bd40708f5b0cba43540fb808700c6330463d8ca9061e258442b90690831258632e8cc118f60c3c88480e101261bd437980e909ba1384271843914d63fba20cc75100161bdc20a8389200630247f58ca6871b0384049865d21aa07dc04380630dea1bcc1c680e905fa1384223841921620c546568ca3008203d4880441981c2024c37a86f3071a03a4270803505fa1bdc20c831305a225847f0c0f501ee2c4e8778f3d19b1258616a865d0de61bd4070809309c2111c26e85cf21aa07dc04380630dee033c39b87e10e3e3e3432c85371e7a25740438063019e1cdc3f0872b0de6024c37a84dd09c606dc1e6809f16262ed432882468cb31bec37986f70a1202bc4b086f30cb13e3603190151a59106607080930dea1bcc1c680e909c210e426e84e305fa19748848cc114d610640779118871b038432e90d503ee021c03186f510ae0e34858910921a6033c7c68607206232b27c6c5cf216232dc66086f71f1a0a4c6948ca29f1b42c486a808703ee018c86980cf0e761f7c3d18cc1079a0fdc323c6471a47193435a48578126002c37986f701da03d407780f722320b4c01380eb0a42336485d8bcc871b19741f38fb10de61bd40708f5b012643540fb808700c61bdc06787370fc21cac1c68419059e0b4c01a84df10ae25860db895d94fa29dc3418a8092b700ec04e485789c60b5403180cf0e6e1f8439586f3013e193c057865992c22574341895a8c9f2ed45e385f38ca20e5220cc65d21aa021c0fb83e71f62018c067873b0fbe1e8c2e786f7221231ec3288a77079a0fde031912908fe110487a438d8126021c00586f50de61bdc66082cf05a60b5401a824d09be31dc2718fe1007e02745ea40e18ba2106481785d107ee32d420c82fd01c219746a485cf21aa07dc043800b00c61bcc37b83cf14fa19642f9831519aa03d4067873d0fb61e441fd838919e60e3489991108be717441fb8cb5079e106417e80e103ee002c64782450be60e241c89135222117ce03183fb213e1e3a1fbc41905fa035407080db0cba174486a81f7010e002c031831d1f320c4c6868c8f19aa03d406787390e7a1f8c3ed875b0f2217cc1fd83f707120e4420b911119e60674119817f03b604340de45f38cba435404381f708320bf403185d10626335407a80db1f32323c6a4831d1a1a17cc2e783cd048e12447ce4247819e1cec3ef87710f3e09f412383930d6910662f9865d0ba235242e790d503ee021c00580630c9e32d41858f8d10ae343469180cf0e721cec39e87e30fbe1f6c3bd87710f2244c420c4d2381ea348a42bccb50dee0f3c42c8857210f04240754f8d8cba17446a4864f196a0c2c2f990d503ee021c03185231f1a033c07a8cd51faa34341e790869f1b19742e88d490c9e32d418585f300161bdc39d87df0ee24474686841507123e348988c8ea23b1cf43ed87910a4634c40718d49061607dc1e783fb223a0e2489accf32267))) (q (ReplayFast.packedGroup 6 0x6d43c890b10d9232a23c8c0e10a6614940da824912c214bc28581b311c20e340dc88250ca21e4463f438d871a2956182830f18fd23860318073194631ec328905a836b09240da90b1222e32a20dac24901c214cc4b0852b0a5e14940da88e114aa40bc1c98fd5195140be1248fd51789295637d809509ce141437b8a54836b0924070850b01d2021c00586f7037206dc8178689036a0e4c65484110846329a0dac24901c214cc4b0852b0a162ee40da8bb4a05f0924070853312c214ac2858cb5191e06d618781b48d1300ec273809b0e5a1f8c3dc8d4c8493038400586f5049203dc3448f27205d40d61c8865b141140be2f6906e9f7b14942978d328d13038412480ef01ee40d404680f5206240bc1e780ed001601cc37a86f308ea3ef4304905f0d123cf426e84f90c3a12ba82fc06f062a03aa7dec0e10a563ef281ac6f51e4e2f32344c6f50c923c9c6a08d510cb61a22818c6f51e4e3362817c6f51e4e3fd65e68393196d3fae660839317a93ef612480f701de03d407085251e6e350466c8bcd072632dc1e7865b05261a2637986f70eda324a124c6f501c2002c7ef80e100161bd4124850b0c19192637990b884931924070800b0dea092434491131f793f8e3798fea871707d4043838a94c314bc2998d3e8493038400586f50c1a1924344911304920f3c070852514c23502691c06321f5174e307854684931a2423a86490612021c0fa8063019e1ce43f1877b0492323c125cf9d206909261e78309010e1bcc37b85d30cb60aec538824b0492348a344c0e10de61a247f18d490a663fae191869c8d133fd43248309010e07d403180cf0e721f8c3bd83cf1fd6323c66a82450d120ad27fac0e10de63fd418a8fe31a92405e29986989fc71924184808703ea018c06787390fc61dec39b87e10f6e1c7c1e780e100161bd437986f71fc6353427184b709ce43cc42982b90c1a0b5406b8533016a2f527fac0e10de63fac6a4853321713fae3248309010e07d403180cf0e721f8c3bd87370fc21edc1e780e11fc6002c37a8d4d096e0aec30682450a66327a7f1c00b0dea183479bc5250a6635426a6c6f521ce1502324c0e11a9a1922792c6f509622e3c2878f27196d353637a800b1fbd1926070800b0cae3cdc6a6831103ea03840438063019e1cdc3f087b70c9242c437a8c4f0a4a0a4c65b8ca318a71a7c6294c4f80163f8a324cd4d01c2002c37a8f25189e19247decf831a61192607081f5010e3ef42e986489f7b002c37a8f83191519261888063019e002c37a8fbd0c9131967938d328c93024400586f50de61bdc16782d305aa08fc1268f830e761f7c3b887370fc21d94188806318ca00fc130827904ee0d443244c4f862207d41c6c08700c6033c00586f5071a3ef45d8c0910e6e1f8438f80630de61bdc169824d189e00fc03c438d8122018c00586f50de61bdc328860d01d20b4c11f879e836b02440438063019e038400586f30dee0c4c8578393059e0b4c16a823f036a412c69887390fc61c3439b87e10e56021c0318c65178e00fc1c641b5810e018c06787390fc61c3439b87e10e562ec401f8851191e2ed421f81b490a3018c4284bb18e721f8c38687370fc21cac043806318d22ec421f803b036b06d404c4f258622021c0fa8063019e1cec3ef87a300161bd465a8c7b1e4a3e0c6584f2580161bd432890471e4a32da6a6c0e10cae002c6a68f37a09641b26a6ccc101223e641f38fb103ea021c03180cf0e6e1f8438f8d298122002c03186f50de61bdc03c803b007e18345ea8c7701d2417a68ac73b0fbe1dc439b87e10e3e33040488f99193e0f9c7d8800b00c61bcc37b90e30626090487282d304ee0624013803107120e440bf8c2694d70e447e1495d90ae34c4658850d1a2a34ca42bc5150a1e32d468a8d40908f0c0c1868c7e8caf1bd400586568cbb1bd432bc5330c190e2e089824787220e5a070c6f50de6197407082471eb634ec1c58847072a346432b8d4d202d195e6ae8657061614740438063048a2146328879e872b211c04381f5079e0e52423c0ef01ee44821cacd5d06161bcc37a8f5b1a7614740498063019e1cdc3f0872b072a33843c88d4f1e7a148420c8bd08f231bdc69443958de61bd47ad8d5d1a7614741858063019e1cdc3f0871f0e761f7c3d18771052635741858d3b0a3a002c03186f719360914328827f10a211ec1c483910012308c03b818903090e2e32e80e11aba1bcc37a82471eb634ec28e8093010e32f47cc8c9b061e19443c8838b1a3207d41ca479181c232f412380f510ae0c4c67043958de61bd47ad83951a75091e070824701ea43c4670476d8ca229c21c9c3132175091e0708d47048e0e4c68c46579936211c36443938cba0384198800b0dee0c5c88d84108717002c03186f30dee02447cc831d1f5e326c169841508220b54187823f0712105c13b876d0fc21e0c19a910e848f19740708d5d048e42c48898cbc848f038464d865d1aba146404381f500c60c44067873d0fb61e442e9824707f63cdc1c9838b0b9f195c35a4247810e07d418883cd0c92091a1fbc6e70d690e364ad8099096a06d60da801881c31974070838d07ee29ac2e780ef01ee44c486645cf871a197407083f714d62584185809321aa07dc04380630dea1bcc06787370e761cfc3f087df0fa21cac3db87a30fba) (q (ReplayFast.packedGroup 6 0x1bd463244bb8dea1bcc25d90d51aba147428c90d7178d12ee285864881bf037c0148c4f01c21bd42928f371f7a2c4c64940df8052038400586f50dee1d9406f8c93021629a4440888301d60f3c85e40df83ea021c03180290eca19247d880cf0e7a1f6c3e787390fc61eb439b87e10e3e038437a86f701be11d425d91270de61bd47ad847500e207d4043800b1a2a28d45c783130e3134566a78cbd0216298a51ac07103ea038400586f5110617e408380eb062632dc30780e1010e348c25e84e30aad12ee0fa808700c6033c39c87e30f5a1dec3ad80e10dea1bdc6a88d151f22042c1e78245097612f442681c1056a138c04b81db05aa02dc5ea40df81c21bd45e38b1301bd1d960fa802901c2021c03186f50de61bdc06e80e9036a3ec406787370fc21cac38f8765146a34842918a69079e32dc7fa90af05a60b3c01d8c6d003e00c411f82d521ca098404c818906de04bc0ed815d17f128d60fa808700c6033c39e87db0f9e038451a8c9b1926325e2fe8591094e325a51ac0e10dea2c4c0fa808700c6033c06fc0e10dea1bdc8938d14805300a406f850b189d037e06f8c850052002c37a860d01c2021c29785330a56342c4b08d0d0ca210fc8238a351a9b1e84656c7e30f59037e06f850b0a1e144c28686491f21037e014800b0dea037c3064a6381220c4c075447781261372071c063205d037e0fa802901c2021c031852f0a6614ac7d880cf0e6e1ce43f087e30f6e1eb406f8c8b191e327c21f903f1a99037e04381f500c6033c39c87e30f5a1dec39b87e10e3e14cc297852b01c6038423b8d3101be17ce69184bc88ef021c0fa8063019e1ce43f1875b0e6e1f8438f80e100161bd437b8477079e070c531810d000a044c3288077211a309a23bc08703ea018c06785f31a2900a6070808700c61bd4379802908ee35646568d191a1607dc7ad8d0d0c923ec44b080cf0e6e1ce43f087e30e3e1eb46918a349ab31bd437985110a1a3e22656c477005203843248fb1195a2f1a696c10701d532b604381f500c6033c37a80e10dee356489386f30dea3d6c39e87db0f9e1ce43f187ad03ea03840438d151a5a17e43088cad06261c6425e853d166932b65c78cb9097a12242728cac964f2c9c598506980c6033c39b87e10e3e01e4003879ea0b7041c11a44778052038404380630dea1bcc06e80e90a1611dc68c8d0b03ee3d6c2988d0d1f62258406787370e721f843f1872b0f5a28d4004905b0d171a2c654505b8de61bdc1c982cf178a0b54273809c946b436425e8ca909ce0e4c5e244778a1600a4070808700c607d423b8fb1146a033a696cd47197a12f41c984e717a128d637986f501c2356451a87390fc61eb43ad81f50a16035c06e80e1010e3e4468a84bd079e138c27284e7038234b45ea81db00b202ca6acc7370fc21c7c6914d2181c22f1e37a86f31a7e28d65988b27165511de0fa850b01d2037404386f30dee14b42988d3119160c3406787370e721f843f1872b0eb61dec3d680df097a002425d8cb107260b3c5e382d50139037e18680d701ba021c27184e509ce34845e3839300b232c451a80b48053038437a80df0c9200a48018c848053037c3248fb10a1e0384043800b00c61bd436686c10de607d4067873b0e7a1f7c3ed87a30f9e40bc083847701261384014803301d60c4c8818187030206741d544778e761f7c3d187390fc61eb423a850f01c2021c23b91291ab23e7432884bd207f4364273903198f60e4c5da4d598a1e038423b87390fc61eb40438d5d1a92164425e8d5909ca128469644778dea11dc595502f88ea11e423f8439087e29c47ce8d4881bf038437a80df190a06d4801c961162719445954249978a0e4c65440df8a1e11d429b80870016018c0fa81b51f6214d406787370e761f843ef871f0f6e1e8c80180df049206240ca8077001200f48948bff0ca22f82124c0e301ba1bd43798181049200cc3078b1281bf021c0fa8063019e1cf43ed87cf01d2037407086f30dee440c89280df05a6167c11f8851180d400e39d87df0f461ce43f1875b0e6e1f843db871f03ea035c06e850f01c2021c00580630dea1bcc23c84390012005426f8077037e138c0c481db0a82183c11a424981ae038c36686c1030a08ec21783aa836b03a47d440e181c209240da80f501ee2d847ea90309fdf1bd47934f8f819e407c0ba4cef864a1a620dac0e10dea002c0da860c96c31bd45b04c53819e1cdc39d87e10fbe1c7c3d190fb08f12d867938d1094fb0e8c20a4a718dea1bcc3c8c09309c119667c780ea836b0924070852f0a6606d46858331001603a437b824901c214bc67781b5849203842998525036a3444198800b01d21bdc12480e10a4a06d46888411084633da0dac24901c214cc4b0852b0de606d432c87910d923434664865b16c11e4607085330a4a19641248961036a0c2c295852f0a16021c0d980630de61bdc538865b0f22033c0dc8a7c94e3002c0318cd51f3a40fa3c8c73b0fbe1e8c39b87e10f6e1bd4823865118a631fa32cc293049203840da852b01d2002c37b87910cb23434208842319e51966070853304922584074800b0de61bdc32d8a710ca219623c8c24901c214cc4b081b5061614ac28580e9010e002c03186f70372033c39d87df0f461dc480182450ca2411c13f8fef1a1906d607085330492) (ReplayFast.packedGroup 6 0x28d46888d0b12c23d6c68690d9087a121c683470b8e16327a44ec87b00fa1a3c04380630be63ec406787370fc21c7c44e8d111a16121c80a8d06913b21ec03e889d20ca322a44ec87b00fa1a3c04380630be63ec41c680e10dea1bcc5d88c4f01222274593838d010e018c06787370fc21c7c5338f90989f21ec2f9807d0052038400586f5064e32c481780711106421a5d8c6f50de632dc6a8889d20e23f9244ec091019e1cdc3f087830de61bdc25d879f071208fc54882d105aa0cd243dc07d0d1e021c03185f31f62033c39d87df0ee221ec5d883cf190a22744b04bb181c23192596c2d105aa268243dc0e100fa17cc43d868f010e018c7d880cf0e7a1f6c3e78b2d18f62ec46278c9719352ec60748bb0965b01f42f9868f1f62038437a8b1301c201f443d808700c6033c39b87e10e3e12747c6487b8dea324c5898d508d1f07d45b0868a8be717cc896802921be0e3403e80e10dea1b3436086f90dee324c688824503ea0f3c66882d718da0a841d584371522292a2f9d12d071a01f437986f7192632dc688830d01220c7c16982cf03ea08fc16a8cd0871b00a41c68331071a01f4014907d19b10e3603e802919b240cc014838d01c242cc8589082871b01f40148cd90a4e038437a86f7071901f603e850f0a2614346ac86571f21166e1e78391140d05a637a86f3207901f601481b5066203842f99053036a05a48589105010e018c070807d0be6166c0fa80cf0e721f8c3ad87370fc21c7c0d9887a82d305a400586f51a4606d42f980e10d1e414c4b0468f8be6038437a8d290d1e02440da8fb1010e018c06787370fc21c7c03e85f31f22327c533c079010e018c06787390fc61eb43ad80e1007200240028007007612f40df8cd117aa138c0ed82d501711a3e0da8fb118be17ca0b4c5f3036a01f4070868f216244142cd81f502d1166e37a86f312c2342c654869f1eb6427a0b4c08700c6033c39e87db0f9e1ce43f1875b0e6e1f8438f90b101ae06d403e80e10366002c533852f02d2166c43d4a678dea1bdc69f8cb10d3e0f3c533468f8be606d403e80e10d1e14bc34586f30dea038403e81b50be61a3c7ad8fb101d2037404380630dee3f6c4b08d0d0d3e2cb44d0865b05aa0b3c6544fdb81c206d407480dd0de61bdc62f82d3059e08fc16a8cd120a6327a668c08700c6033c39d87df0ee203847cf827707122a4262fc08700c6033c39c87e30eb61cdc3f0871f036a0384820487ba17e317a347d0531a7d17ce01481b500fa038437a86f31992334467290831eb6335443d8c4f19c22c9c0fa808700c60c44067873f0fa21f7439e87db0f9e1ce43f187ad0e6e1f8438f80e10bf21a3c29e85f290f700a40488f9918fe0c440fa80e1010e018c37a86f30dee03a4169823f164e1e7a0dac1b51fb5103e0748694871b29ec83f407d8052038437a906f00fa1b242079053162631fa03ec38d00161bd4691906f00fa42c488280e10052420c1c6808700c61bd437980cf0e6e1ce43f087e30f6e1eb485c896119521a7c68a887b0a8643fc68650b9a0de01f48589105010e018c06787390fc61d6c39b87e10e3e03840149083208341041e78c5ea0831bd4820407d805241bc1c680e1010e018c7d8807d019e07d44b09053199101f67d8800b0dea1cdc39d87e10fbe1c7c3d1877101c618348599053224a01b403e50538d3e3f9203ec00b00c6327c892807900fa001c0c4905304ed42ce37a8c7f16263392837cfdb071b00a407086f50de60e3485881b50d92420c83781f50d162584654852b0d3e427e686865b165941be0708029071a42c40da86c92106441404380630dea033c39b87390fc21f8c38f875b20de317c1e78d2912c1317e070808700c6317a841c6f50dee41fe8598a68a0df1bd46519041998234a634f8b3491c333842cf8c0c871b00a407081b511c20e340fa89611fca1a7c6948cc89fcb1bd459a4d2980c631fc820865112450e3601481b5066200a40da88e1071a0abc01488e101c234a44408c849a53021c03180cf0e721f8c3ad87370fc21c7c07081b320d201e4328800512c242fc0e14a5591023322470cfb114aa103a1c6c6fb00521bcc07480dd0dee06cc29b81b511c20b3c169824d05f600d423a808700c6033c39b87e10e3e1edc7f2906f0a6a0e34694506f8dea1bcc26f84e309f2150c34f8f8c91c311d44708cc09fcb31fc7f28ce504822142820c00b01d21bdc20a838901ba410463f503fa0961c62817d003110234442918d0aa0133ef46a885231a7d400e65b852319613ef629385311a65173e29985271a9d0f361e685ce9a47183434541698dea1bcc37b8d3b197a35747ad83cf02d2351a1cac0e1010e357465e83951a2a351a42ec4e710b900a67ea80289a2b10fc86c4c658dea1bdc534459ba16201bc04386f50de61bdc5348b310bf20f3c3078611171e166c65c8c09033e060411a810d2105317e0e1800500f11a2e0fa81f71a3100a634580292162329c6748a3581c2220637a86f7224d1a2e14780299faa00a225dd009019d037e1838fa6805300a406f8d110216038400586f50de612ec32489611102342c0388f5b1a1a21e407583130d1521e637a86f30122317c43c488192c232143b2c6f5162512ee01480df1a22321407086f50a46149c8018d0a81bf038400586f501be142c30684ba8e33))))) (q (q (q (ReplayFast.packedGroup 6 0x1bdc3238fa103b20ecc018810d022e0b4c03980ef10a228d432d8ffb1791214644e887a8c8f142c07480dd0052075437986f7189630bc620905501160e4c1698bad047e03bc428459d852600a4323859d01c2195c7d88a4e8b3b03a406e802903aa002c530904b0a56167432d8d30949f03dc28580e901ba002c03186f50de61bdc5278fa103b200c4086811705a601cc2588f5b171e322c60b8bf301120e440c5901a80e7142c01481d500c601cc04480cf0e761f7c3a888a50cb6323c60c887517e922960318c2717fe21d464f40738a1603a406e806300e60e5463d8c0901160e44067901f1149293e07b850b01d2037401481d500c61bd437986f7187e312c7ad9055188242bc1c982cf011630ac5d682d5019e00fc2738d270139281e60c8bf510ef022401e818b200d191e32b88770526027e37b80e90de6037437a800b03b200c41698117021a3e8401481d50d9a1b041d9809f0a56191c43cc1f9184e3064385c65b1811191e86980f70a1600a40ea80630c8e227404480cf0e761f7c3a8870b00c619446138bff10eb0e4443a464781ee142c0608c8f10f2306204fcfa10d9a1b041d984750dee03a437980dd0dea002c0ec803105a6434c08680331fa2076c07b85370a1600a40ea806301c214d426f84e3135a191c8918089019e1cdc3f0872b0f6e150c63282b3013e281c3418a359ff62f52503c6f5165526b66ae8c9b1846194443c4647a1a603dc01481d500c6191c44e8089019e1cdc39d87e10fbe1edc3d18541150217bc6138247193d2276660865118f5191e86980f700c621ec044864690f731ec6048879872228fa43bc2930052312c18880f70a16075437a8c2f0ca221e482a852b10ee2caa43cc02900c60e4c4d68bac90ef00a46258c2f0ca211d418880f70a6e142c03180e10a6a31244498647819e1cdc39d87e10fbe1edc3d1864690af1bd437d808f011a024c5d6850510ba3102425c59f21ed1eb604781d9004a34b23b2c59f21ee2fe238cc03d21f91a3e7ee871e8cb3149c324438d8052002c37a86f30dee30ec654808f0719195e18c8fa88b3b00a400586f50de61bdc61f838d19610e56014800b0dea1bcc37b8c41196a0e3682281d881c307e40fe8c231f423122060c06301161c748234029801600a407680f501ee030407090ef19b2023419883250a4e3f3432c40e19faa030601480f501c20e5452a8293072a002c070802901ea03bc07b80c1071a03b437a86f30b3a2f144b0808d1e7a343432d88770cae148c0758343083e2a3a32bcc8512c21bd43798d0b0ca22c922cec0e111020e56070802901ea03bc07b80c1071a0e548778ca3011a3e648599032872b00a40778249052600a4077903101823fac00580e101da1bd436686c1072a1d945e38071110603ac1a1909b07990e56070802901ea03bc07b80c1071a1bd42918b131a410e3637a86f719b234448938ff481830e342938649005203d400580ed21de023437b86f501c203dc1ca8cc9079e212c075832318fe1be406083cd140e10dc2ce90ca83833fb43d040c180160e342938649005203dc07a839519920f3c37b80e10dea03b4877808d109603ac1918c7f017e030404380630d9a1b041c483b307563e9c1dd819d03821dd21c6c02900fb03dc07a8cd9054e33da014c02900fa0e3419845f380c644aa1c6c38d00fa1bcc2858cee80fb0e34285800b0dea01f481585cf8c1a34622cec3c5030901f651a807c83831f44119876103b6070220cc2d912f90f365488a4e80fb0e3403e800b079a435420c84c10a3a146481f85998dea1bcc7c444c18dea3eb2243c3bd075510661c690d500fa1bd43798d511a9e147428c87191eb635021e6c38d079a10645c785170cae32f220cc51b10ae3c9465e43cd8a1629ea1caccd919460c7c52e438d80520e541988395071a01f400586f30dee0c9420a83cd05fe10648358389010e324c1d18fe3183a3ef42e7811303e6434220cc38d079a0bfc00583950dee0c9420a838900fa021c03186f31f4e1dd43e8873f019e07dc2e78698879b0e54192838d00fa41f400586f7082a0e24208841700c61bcc65b80911f323ebc1698c9305aa08fc1808ff2872b0e3403e802901c2021c03186f50de61a3c24390b1206e033c39c87e30eb61dec3d685f3072a0f344408d1112c2342c7ad8d0d10f2196c86c84c1002a005c27181bf056e076c16a82d9178a040405b43cd872a17cc03e868f010e018c1c68029090e42c481b80cf0e721f8c3d687370fc21cac07086f50de60f3468889611a2a34340498f3d0a4210645e243cd946a0e5603e8487216232dc6538395092232c21cac395090e42c403e8cb719521a3c0438063071a00a481b80cf0e7a1f6c3e7806f01c2002c37a83cd1e4e44cc88143cda1621bd41ce860d22450e5624390b100fa32dc65485f319821a3c0438063071a00a481b80cf0e7a1f6c3e787390fc61eb407086f50de61bdc2928521072a32d42fe859d0b3229a41e68b308be701f4347808700c60e340148487216240dc06787390fc61dec3ad86f3064617cc43d906b1a2121ee191807d01c2021c37a86f7079e21340e181c1002604440ed82b505aa0b6416b8f9317f22f346368fe300b6035c05845f3864642c4379906b196d121e03e868f01c2021c03186f50de617cc7d880cf0e721f8c3d6887b113a) (ReplayFast.packedGroup 6 0x42c452a86f50dee023c00581d9022e03042ce8fa121a6018c0458073019e142c28b85191f4901ce01481d52162092c03187370fc21c7c039865b0e322f92039c7370fc21c7c031871917fd00e603981b5018200a400586f51f6200e47d0807503f203847c18c1680eb03040da80731f6200e437a86f7011e002c0ec81170b3a3e843a981b51f62030403980391f421b3436083b300ea01f428b85190a1a13046a8407d8796022c37a86f7011e002c0ec8117021a16747d08063019e1cdc39d87e10fbe1c7c3a888a500fa038c8488c0721fa2f82071c08b00c6033c39d87df0ee21cdc3f087830e560b5401481d506723e7c3418a910f3e09f425b800704820e4404e8c0305d22eaa03ec063181a2fa443a8c7e80eb1bd437b808f0016076408b810d1f4222443b940398052002c6258a55186a310461f8c2f0116146401c904b01c100e607a80910052075403186f30dee033c39b873b0fc21f7c38f87830ee200e46008391097609dc341823f165900e607a80910052002c37986f7007200c408a82d105a62f6c16a80d50e260ce419a818903221a7c20b8c45112e310a01cc071012200a4031807d21ca01d461580390082093401b8445187901f60058071211901ce0da80c10052075403990b114aa3e842ce887914aa1bd437b808f0016076408b8fa121a611d4836806301c601f45038cb480fb1bd4005860d21a6018c04580cf0e6e1f8438f802903aa3e8437a86f7011e002c0ec81171fa2076c2928a4f00fa1a2432d8a3481c7295437a86f7011e002c0ec8117021a3e8423a906d0052075403180e30116033c39d87df0ea2092c1a3865b224a43dc5ff434780c62f944258cbc84971c2c61340e380c632d460c8bf51a8e02240c5859f1f1d01ce0da80c100523ec43d6807301c2191c04f8a4e80e703040da8fb10f5a1bd437b808f0016076408b810d00623e842ce80730c1a06d47d880c10f5a023c7d0859d0dea1bdc00581d90062043408b807308ea41b40318825019e1cec3ef8751071e06d40608fb10f5a3e8441286f50dee023c00581d9021a1b3436083b30b3a11d483680e304960f2c16a8346904b11d40458d491832351c7ce859f10d90d1e03189ad1f3e194441283e90975092e66a90cb181a2384045839681c71eb40478fa10b3a1bd437b800b03b200c4086811700e611d4836806301c621441a38089049501ce37986f701d20b4c03947ad88ea41b401486f5189630d46208c2f0ca21eb40708f2718861a7c5ad47ad8ca2022c0148c3501ea018c3cf8241213230aa32bcc170cae2fca3a9cc8f18322fd432bc39103163f0a323c02900161bd430680e08b3b002c7fd90ee81c710fc28a808b108e1bd437b808f0016076408b810d1f42018c06787370e721cec3f087e30fbe1c7c38687510ee2038c2ce838f980e2f841c790f68b3b1bd437b808f0016076408b810d1f42018c1228019007a2f641c88fa681c71bd437b808f0016076408b8fa117ca30240718c7a89bb437c81b8ca280fb01f40318be50e323022071c18b0e25030601481d50016018c37a86f30dee195c0608c3b10b6258404781d9212600cc08b8bf10316038c044830b0cb63434270850b0a4214ac03e8d1903f6401a071c0c1071a0c4c65440c18cae002c37a86fb0de6167406090b1062a1eb43238a550a6e024c26e84e11a3a417a060c59d0052002c37a86f30dee030407180931eb6138461f803303b1038e06086571f62167400586f50d9a1b040718fa10f5a0ecc30687528ee7018c6138cc1193e07e41c88fb911491d4e18986f50dee023c00581d9022e04347d0802903aa018c070834711222e3c6478c1917ea09141c8818b02e61d4c3ed8773148a1a0c13f48918dea1bdc047800b03b2045c0868fa100520754031808b0a32196c63d8be51812062c1c881730ea61f6c39e80cf01de21ee7fd8bb8868f00a407086f50dee023c00581d9022e04347d0806319823574452808921aa1d4c3ed873d1122033a071c02900161bcc37b8c3f14aa01c40488313059e0d1c07540c18b3a002c37a860d0cae3ec42ce80290016018c37a86f301c20304258809309c200cc21c8f87189641dc28e847b11261e8c3ef873b019e03bc03e8f3d17590306360865708ea3ec42ce802903aa002c366906d0182038c7d087ad07660c4c4288089135a196c7ce8d4710f630624d6c6f50dee023c00581d9021a3e8401480e1184e449464f8391072e22460778a3481c700a40058c43189630bc52a810b0ca20244189889101d5030632b847520da00a40708fb10b3a075400580630dea1b3436086f701ee03040478fa103b21eb41d9810d022e0c4c42889ad0112033c39d87df0f461d4407188a50b3e404a060c0f708ea41b40148c4b185e310432880c08f5b1bd437b87ac94ab00a486d459d85261672327c089072d191e01481d50016310c625864f20a91676014859d149e038407480dd0cae075400586f50de61bdc7d88647201229547d081d90062043408b82d32006196c52e8f5b0c9e34ca52ec07300fa148c6984a559886148c61f4a4f81d2037401481d500161bd437986f70a4a3cdc2958c431a82076432d803105a632da323c6570b3a03a4014800b0c8e193c6a88c431926353c3288fa1183a21ee2cf8b168c8f00a407086571f6203a406e81d500161bd436686c10de6)) (q (ReplayFast.packedGroup 6 0x1bcc37b8b7b16e240d45d3410580fa436c36686c100ea0ecc37a8ca918f630241c8810508ea3e0c37a910914610416658889d147d01f636686c100ea0ecc00586fb0632196415881d5187631045b98c2f1802310c0358105072201f429880eb011a0d1c42b407d985e30041c880e3187e01f462442b180ea0ac41c7807108ea14c4825865906321b3436083b30dea1bec1c6810501d6023428283951a1a442c688885d17890e5637a86f30dee0f3c41b884d10a6212488884b70722323a1c7c6cd0d820ecc071838d071e0a94674438f81c6196437b83cf18ca44441c78c8f1a62351c1c8859f14090e3e37d86f30dee44442e88c9b1a760e445048a05096e165c5018d55094614021c6c6cd0d820ecc00586f50dee2dec5b88b8b1e56166a158c65906321b3436083b300161bd437d86f316fe32a465a8c7b181201ac0828391056214c4075808d108620fc1a3c505096e20e2158cc090dea038c6588cbd0b3e1744513407580ea0ac41a390da86b70d0c075434785520cde00586f50de61bdc5bd8b8b172e2e9c1e7865b14ca3cac825876d17250ac6324800b066e0ac45b943378a66002c1a3833705622e8a1a3c00b05622e5a19bc07504960ac60cd806d0d9a1b040c282a50755092e2e8800b0dea1bdc8938b8a81831744632409f8dea1cf43ed87cf211e002c5bf819b196a330428c8c310dea174403985f90bfa24642d78497197101d60058b7f054a329a039ccb1113a284201cc2a9171500a615a8013048a070c64785d11935002e01c8fd500e600e4806802900720cdc364800b00ea023c190806f1fa21bdc2088415044a03ac29983a3013e30340fd8ce080eb00e4014800b0dee0c8420a83a32162027c80c816914a900a603a8073005201d401c80c1066106d63ed8748805301d404f80bf019600e4014800b00c61bcc37b8c2f186a06d40488faf063a0b4c16a8411082a08fc78941b580721bcc52a83250d29038e2998648813f00e404f81b5066e038c36441b5813e01d4039c03900e60cc204fc039013e06d47ea859c813f00e404f800b0dee0c8420a83a32162092c1a38fd11f92076c19b8ffb06b64034063802903aa2fa46518bbd007a062c15890aa86b7303417f8c08868f00e40148c3105fe3f2a125c039013e002c37b8321082201bc03186f50496023c7e881d91f92043411280eb0a160d1c067808901160e521a3c03900161bdc190841507320e24031873b0fbe1d441a390ad02e50d1e01c800b0dee0c8420a83990052208219bcfd50071092e01c809f00161bdc1908415073200a461c409f80721b34360809f036a3e842ce90a32192108c1d741b581ea00e40148fca813f00e404f82fd036a3e8419b41b58dee00e400582fd082200a46178301212e30d2060c0391f420c9419b409f8072027c8408fa1066e00e204fc075005230d46208c2f013e145c2868c491fde310a04fc0291882022c01c800b00c61bdc0678b570e76295461887df064a1dc483d841480eb00e4014800b0d9a1b0437b831708221054211835b075d00e6014800b00c61bd437986f7018200e461d8cc910b6023c7d081d90b3a00c4019810d022e01d46868f5b09c2137c68580e90a1614b4290852b09c60e34169910512c2346404481fb0b42033a03ac0290072216c61d86f50dee023c00581d9022e2fc40c580c10b3a424c0ea808b00ea32148588ca909ba196c4b0809f21c207ec68c81698a663f8a04fc50b1fc501d604580290072216c61d86f50dee023c00581d9022e2fc40c58fd103b603042ce90930e261c843f1872d00ea07ec68c8b611ff62f14273809a80eb030401c8cc90052216c61d86f50dee023c00581d9022e2fc40c5859d0e261c7c3f087370602022c03180cf0a16145c2e74039818200a400586f5007201d403790b109ba038c04f86f30dea3d6c04984b10052002c03186f7036a3e440b48c3f171e03d40ec80890066138426f850b0a4214ac27180cf1a66166439b869f20a61f8458f87b70bde15120dac6f30dea024c00580630dee092c0da8fd103b21674019810d022e138426f850b0a4214ac2718347071e16840678089010a21ea2d0c0630e6e1cec3f087df0f6e1d442608c1d0eca353a260c69f0a850e3e0318cc1184e21dc5ff434783b600a40ea8ce1181a23845f48ca30b4200f40c58089056642ac4cc80af177906d6014800b00c61bd461a8c012016312c07a851d019e1cdc39d873f0fc21f7c3e887b70f461f740da8a71087211e42cf860d1891092e014800b00c63e8461a900b189603d428e80cf0e6e1cec39f87e10fbe1f4438f87b70f461f740da8a710066111c61e804121b906d60148c4b0a3a30d407a85210a56310c6248fe120a5038e2968fe280eb1bd401c8029001601d404fcfdf01c101d606088470de61bd401c8f5b012612c4014800b0dee01d40b48c3f191603d47d081d9022e195a03ac0c1007201cc37986f50126002c36686c10dee01d47d081d9076600cc270809f0a4214ac60e8c931a9e0e4403ec59f145901d64238073096200a40318c4b186a30bc83b851d01ea41a4491800f04f101ce379852d0d2500e601481d5036a00e48588a551f4221e40da80392162295437a86f7011e002c0ec8117018216747d090d300c601cc60c8bf5196a00f40c580891efa033c28590d50c1a351a039c1b50072) (q (ReplayFast.packedGroup 6 0x2dfc5cd83cf0cb629e204fc4170dea3c9c102800b174e339464f8d5102060a7c28680f918ee027c1c98bd505aa0b5c5398cc104520d1c30440738016092c071802900ea002c1c7810500e603045d182ab19fd030628c884703ea1b3436085d1072a0f341d98201033a0aac043800b018203f4119823b03b607b43078b6d0bf204443e981bf0f2a1d8a060c6f510fe0ad43eb80d5019e08ec39e860f0fb61f3c2fc407380ea00a408280e3071e1bd436686c10de61bdc2cc8073193632f406083cf0cb610641c68a6511421684196407380ea038c36686c10ba222041ca83cd18f601cc2d0c201076516660058b7f1e5622021c7c84703ea021c00586cd0d822e9c64f8d5d00d6019c2e88395079a06b414f8389076631dc1008f450482076c13b87750fa21d840df810d0301038e37c8075086e00a415580e307760e3c0ce820100e2061219bc00b05562e9a04fcc7701e20b741c9407d80160aac5c1407380ea00a42cc85a10d9a1b0403983b305560e3a039c51900fa03f4046802900ea0c9c37a86f30dee01b40758073066e0f3c32d80c1065a2992039c00b16fe01cc29180c080fb019c03a85990052211c0fa8087001601f420c8bb916fe01cc07880c10a46027c06745a180161bd437d86f7174e330485f8d5d053e174417a8c770b370b5c4be459980162e0c63f8ca30c8e03021c9cc9f00ce3e7a1c6c6f50de61bdc5258a4d0ba2196c6ae434780ce024437986f701d23cdc16782d51f2d09e60338278856b024437d86f30dee3f9c167424b972e0aac679402980520c7c7d4410580160e4c5c1407d80ea01f420c838d0c8e041203ec6fb05ee1b3436083b300161bd45bf8ca318f632f460485d107220e544b8829f0e4500a6816807500161bd437d807d172e32d41e7824b00523c9c15a82f5053e33ca014c00b172e0f3c647806719aa211c0fa80871a8e00a43f18739068e12ac6a044df835a33ca1a3c0f90a22033a014c00b172e040c043875b0ef600a416a8a731f2a076c2cc8bf4849732d466a86fb0dee0bdc5e482d9130501f603e85cf0956092a196c647079e042437a8f27108e07d404386fb0dee174464d806709be1f8c39c878d0b36033c3248347065a168467f4347879e042437a8f2703ea1bcc37b8a4d21da12dc1a38a490336422a324c06b0dea3c9c42381f50df2105c21b90ed035a0e240c283468b371bd47938515092634ea26fc0870eb61dec2cd802884971bd4793800b04962e8a20cc3cf00ea211c0fa80870dea1bec37986f705ee106426f82d901e225f4409897f0ba212e464d80cf048a431220cc00b0dea1bdc795841916d1191e1e781090dea3c9c00586fb0dee1b2c5c18ce10ba20e54426829f05ea315c4be82db177a013c05a8f95093e12a47bd8be9199a33742bb8a588b9f002c2558b7e8b43260c14f82f48b3b1cf406743938726338203ec0750df601f42ce8c7b079e168415a82f5053e320a2d0cc7f18f6324c37d86f705ee14145da84e705b225ea2cec07500fa197406045458a1a1c3a15ac04f011a040c37d80b5094a1402060c067108e07d40828545079e09140608d4f0a1a040c0438ce101f2033c39c87e30eb61dec15a859b85aa29cc7ca81db17f6166608881bc8a8b32f41c9c5d105560e52082c6f50df61bdc17b8505020a0f3c26f839319b2353c16c85d112f9137e37d82f70dea1bdc5de8bd10ba225f4391829f072b1b3436086f9075610dc1e643938dea1bdc273897b14a20b642e88ce0820b1bd45dc8cbd196e17441ca407d908e07d4043800b16f62e6c5bf8b8300ce03e428683cf048a033c39c87e30eb61dec15a82d505b20b5c5b48b77011a015c7ca80fd16da02c408881db037901d603e8075040a1b34360810507660aa41c7c00b0dea2dec5b88f2b072228c2082c20100e901f6005803880e701cc65e4075a10a002c01c808700fa1bdc03a86f301220c4c1698027059e0b541c990af03ea0e3c26f82a9020913863418a44820b002c0828b9689bf042c29180ea820b002c5d3851916f6019c082438f8dee01d4379809106260b4c01390af07260b3c16a807d010e07d4154906d209e002c5cb810501c60ac608582498a4a03aa071c00b0dea2dec5d38b931e562c4a03ec6f700ea1bcc048831305a60e4c00586cd0d821bec32c850501c614cc298807d189230fc61d8c4116e630bc6218bad0562139c1d98c010722167c509407d80ea038c29885330df60e4c32c85050dee1bcc048831305a60abc00586f500fa2e2c6868d110492346468582b109ce1744609859f155d038e37983130d3101f6043807d0cb21bcc03a809106261bdc16782d505a60e4c85782af209e038c4ae838f0562137c6478c191a6235045e48d47061a0e44089859f01e60e5a26fc0e30d821b341d9904f010e0e4c32c86f70de6024418982d3047e0b3c16a90af09be044c27085d1068a0f32270cd4f1a7631cc5e8843f008a139c079809d0032443439744df8df6141437a9111183a2eac1cac4e7156d0e3e0058105172d0ac601880270d9a1b0415283ab030d04160058b7b17362ddc5b4830d008a139c07980e1a16e027203ec07d1876038c070407d81c61a2a03ac00b00ea01f486d810500721b3436083b30dee0f3c1588c8f18320e4450642b18d9a1b0415843478ba244441c88c9a85630ecc1e782a90016) (ReplayFast.packedGroup 6 0x1dca3dfc6d9078d1ed620b823a8f5b10ec23d43cd81660f3411c44fd89fa02d23d5c67b05e91e8e33c87028f3f00c40c0479d87ce10723ccc3c9082e102a3cac71721d11e4e15b912f00ed1d9616c82ff01121d9400385448f1f022416b82430a891e3608482348ef744bc03c444b8896112436a477980ae0bc427f80b48eeb07dc39947738d3e144c2a14771864a104a3b6c35106e51dae180876981e2011416e8764876304540c043a987521b1c1d84767a0ae11ea2a2c2ff0a891d9604290288ac7019c3cf44bb80ce12ea2b0c5610ac5130607c84c08be70c042f9475b80d2248a3acc089214d1d4e07b85408ea3022c68a45fd8a3e17f21c5c30d07151d260348a9a8e8f145c8214741810a42aa39fc6f71ebd1cf6042895a80f3018c03c407b80c601ea03bc06300ed06f604381bc84ef019c13b409d810a027215bc089056d06fe04381be8387021c0e1447d80d211f223dc06908f502660428098897f022c25f447980d211e2240c069090111fe034847e84f7019c13d427f80ce09fa13ec06704f905e6032817882eb01940ba417780ca05da0b9c06502e512f604584bc8137021404d42bb81120aea261c08b09850ae604482b88d331f7c34c473b8fbe1f0a39cc7df0ed11cde3ef87468e671f84867468b8fc21a2a396c7e10fa91c8e3f087aa8e331e543e947158f2a1f1a389c7950f7d1c463ca879c8e1f1f443ee470d8fa21daa385c7db0f9d1c263ed87c48d2b1f8c34a46c98fc61e62360c7e30ecd006638a80188d331c4400c46958e1a0062345c70900310fd61e781f506120fd206fc06701bd1a2608980651fed19de0488f628ceb02447b244d98126136205cc08d017102d604680b487071b641c143858db20e1226dc09309b519c63798670850b01bc14242d381220b4a165c09105950b3604882cc859f0244167467381223c7a168c09105a10f8637b83e08b131b5c2c445e58dea1792337c6f30ce9179e37a85e68bd31bd42f445e38dea178a0bfc06d02fd061e03681868167023405940b1811a02c205bc08d016d060603681808b1b1b5c2c645878dae161a2c5c6d70b15197637986728cb31bcc33b46578de619ba1c0c6d907010e1e36c838686ff1b641bf43e38dee0f8a1efc6f707bd19260478b0683a7023c0e941d1811e07420ebc08f03ad17ae37a85ea80eb12c403a46478db23d2a2e9c06f1e11002e0058ba28b9f002c5cf45a180162e5a2cdc00b1705166619290108a8b3d4c15b44df80da08040ce817e89bb080403681951f89121631c8036883304540c1c06d03050f3627e8f2c87970efc13843b3840206160368184871b08d41c68232872b01b4100819b02fd0e4e33e82f4871f409c3bd438d8e0a3c6a1a3c2050c3a08d219bc61d046d0cb60388484856b08143064291a0421e3a145c61d0497081430541d99ea2182a0eac0d70c1505a633d82f681c31f443c940cf861a019c0fa90ed1f4e1dc43ef878e81831e543da40759faa00a201cc7e10eb100a60b48cf3005205a46744029805207fc7e881e71ff6022c0d986cd0d823e840b483ad03aa1be401c8437019e0f3425c84b700ea42c426e8c1100ca07e4060828b0e46316c5f68bc1009203c407040c1807205a46624075805206cc36686c11f4205a41d681d50df200e421b80cf03fe3fec37d80750182141424f850682d300e40148fa1001605a45cb8d0d19aa306414a829f108e01946478c690722090413b87750fa21ccc0ff8ffb1fa22f240ed81ad810a03c416e8045013105a6155800b1716033e04581ff1fa2079c0ed8ffb1f42002c37a8b8316e21f5c5b48b6d060601940fc804302d2026439687e30e7215140678b9b0a2e3c9c5d1416980160b5416c83cb16fd00e60058039051e0a445c34105806611ca01cc0291f42002c36686c1076600e404786f50dee07fc0ec8031035a3fec0d981d51f4204141548168820b10bc1528104835b1bcc37b9088818303041e6407580ea30420b4c00b170d04161e6800b0df62dec5cb8b7116fe0e4425b865b14322e9c32c8504818312dc50c40758722320a014c00b005201d45b98295187101f61a986b480eb00a4005807500520a6408283cf00fa00a4858800b018205a40d68289170d06b60058b830dea1bec37b8b7705ea166a0b4c00b02d23caa060c00b17062e5c37a8ba70b323c9c0604105805242c4800407d80520a4403e40e3840203aa04fc03508e501f6005828f170d01d65c5829519d101ce0bd8126805300a461c800b05562dca014c02900161de2014c08700ea002c37a81f5108e00a403982051e4e01f45cb8c8f19aa35246a080670a2603e434f80cf0e6e1f843c187b7013e137c08185d30475027e5a98cd480fb00a403a86f500e63c9c42381f5010e1b34360809f01c6146403e810507560e540d688a1190633dc25b806701f21a7c2a287370fc2350a0d6caa50d3e33da082c075005201cc10286f51e4e027c071807d0a32211c0fa8087001604145bd90731926040c0d6869f0476183c2a387bf0f2a1d044518544820b021c0fa8075108e00a403980e300fa0aac03385190dea3c9c7ff80cf0e761f7c3d1800b00ce1464102904b209a2e4a03ec07d1989038e19b8d02813f1be437a8f27108e07d40438417086e027c28c807d0556002c5bd8fff1736019c067869f1f35030600586f30dee)))) (q (q (ReplayFast.packedGroup 6 0x95c1df86ed0dc234dc41348078ff220dc402c6e10dd91ff61a887fc90030d441ba47ed8056006c1e283bf02b90f5e046808f03dd0f2e3fc83cb106e0f141df87ed10520d441eb88010ffb04bc1ba43d78fda08a4790884e879730d41df83cb07ae1fc64138c5f04e50f5e1df842f084a0f5c04680910fe21ff414b880505ba36e41c88dd2900b38d41c88e868ffb02340488ea505ba37623f8c3bf085e10941eb80910fe20a5c63447f185aa006c016827087af0b54046801b005a201c1e78c7b04e231ca1e5c3bf078a0b543fc8c35003600b4217842507ae0f2c402802b0036057404681b7079e1fc46d382d91c250f2e212842f0056006c0ae82d5011a024401687fd104e1fac0978da11c160b741e58e028ffb00ac00d815d011a024404787fd036e31fc3f88da105ba20223f8c82d18921fc4097882e901331147078e0307220a2470347fd9b9238ac72d8e5f07220b7472b82891ca50f5e3ff83590ffa0f5c403c2d5003600b4402cc7704e2313a3fec7e5100a16c40b78807079e1ff2403c0d1012602440478e391c6e0d1c2f38e3b0ba2201a3fec7fd05aa023400d8091005a09c4404825d18e639ca25ac4b3096a3f5a63fc08d0122375c0ee8e0a98f70b6c16b8de098ef023404782db05ae372a639cdcf05b239da636c0db01b2024c20a80288fdf1fbc41d8f2110c531a67398e2f072239b2632c5b5185d317e046808f18b704a40f74c498126023c6244c45988a10946ff482d98b620b43f481370fdd20b6098812f1059316e3f287fd0266200a622cdfb079e37e2422c55b0b5615ea3fcc855188a316c40581b710fa21141ac8093011e179c2f4886f0bda15642b2886518be1fe41e08835026e0dd262fc6e702de16ac2d14c5b908a0d64046808f077e20d40f78c5782520dd2625c4b70cc531161df883518963114411842f189e09744444c4f811a02440478dc71ca60b6472a4c4b877e20d412b8d36989315942f44c45811a024421782f287ab0d641ea4c438c621902620c26905f130fe36c870287ab06dc1ea4c3d807601dc854873c987720ec2d9884098730fa420e4c35805603640c34c318b663c42617c55d0af505ce7e0817284a7016405a425184a2094c36a4c2b8daa094c1f24c2781a6155a611c515087e12046a684c2983b019c120868a9833146421f86510901305e04585170e65304e18681fd20cd30461208260981b0f04604c14f070d301e30885fa980703fc17380b49803041c5ffc20301d52fee0838bf9840a03aa5fac24d05952fce2ae85d697e318c43214be9865e106a5f2cdb1031e36625f0c10901fa36ba5edc03b17b3139c04d4bd185b22f425eac05b02c52f4604c901d21392f360f9811303792f2685480988fb7012c3ed4bc781220c740754bc58cf219c25e0c0f500ed2ef62bb85ba8e8b15dc03b874502752ee634a8720976b01947c74bb184860b6c84e43f9861209141c883f904fd0e3e17f8335071e42725d6c2ff04860b5c15b4bab8d3e0cea5d3c207023a061a5d1c20907b60c742054b9f87b619d25cdc2ef01fe02d25cbc3fd06ca0f7a5c9c55b0b4e15ea5c7c62f0d692e2e3178640970f052c1c04b8384d20dfa5bfc15307820e020b3c11703a105860b3801d02c12dee235858c96ef15947bd4b73863a104a5b8c5650b0d2db6080855696d31bd43814b618aca16225adc35f07c92d5e2b2858a96a70d7c1c24b318b661baa596c7050c550e0e1ae8382964f0b141f24b25899e178a589c1cb0bc92c1e36487b8956f15ec35586ea955f055c2c54aa58aca178a54dc227042e03aa548c15907092a3e0a68588950316a43754a7b858a19c253cc6df0dd529ce36b870294e30b141ef4a69849a0b32533c6db0dd529961a2843694c318c43314a5d8aba17623d9c31d07b61eca52cc0670f4e418c7da9067001e09e252ac08b0a321cca528c08d2071293e02c80b2911b11dc4468790949b41e43d04a4b88f629263478078849308140848248946b01942cf87471e9e05e2518c04108f61a3c03b4a2d809e02ca50cc11d0729284e33e85068bbb17743244a1183f20e440b9479381ea0c1c1228792941b045c0ff81e703a104960e88fcf024a178a504c71f00f1281e0438067061a07d47db4a0590fe3d12501c20d030126b601f8078890b18ec24249838b9a18124bfc5250c1525f6019832c92f710bc7ca81ed00aa0bbc17688570dae256a4b8c31706992586228844f0da9257604483091fb1256e21a8702910307b444044fd85de13f2491c35d06fd2386036820d01d52296310823a914700ec27588a180ee2276854809a912f067411948938cf219ba448c423081522060ca823290ff0d147f440e380da038a43dc30b20cd21e61e78309007233ec43b8013057521de1e781f5037921d6208841306ca0f92436c40101d5217618b82110561216e108884890af057c0b3811906fd214621d84788b3308340368598909b14cc3eb43a1874e0e8436a484b8a5e0cb2424c3251e85211e01c81be904b13ac04d4821833a0612409c1751e9a0062178c2f10e051f8e2cf81788fc31ccc6a147df806209c23eec14504ce00da3edc57702751f5e192869a8fab05d486381be8fa71c3c34647d1888a0cb23e7c2451fe233ec13b82bb07121f1e1e4840a8f270b6401d87928f8b01e47dd80de8f871c5c03c477381ea) (q (ReplayFast.packedGroup 6 0x18524decf11137937ee2d986f08d5b1ab43764df983660f826f0c409075937660b78e44917304dc09988b89baf3c1c56b47e181f21f826e9c1ff03a5373e36f86ee9b9b1bac6e5c6df13cd371e1a282fa9b87153c2844dbf88da14226aec137100130c65a88b3b186228ea5a0cb63168230c4521495f92be04dc57b4d598d5e198a6aac13703bd093e127831b05a535462d688f49a9f07fc11c4d4983fe03aa4e0cf111381351e2d98a00910f03dc4434005860600126a1c20f030d1f7613687dc92bb07d44ae45458112151238ec51b0e3929f607b8a7c837b02140de4bab81f22eaa609c06718250fe60fc83f8980f14446034a3583f628d26a0c53112f91d9607887648983144c26045f381ea17ca424c08d1091331633d8cc4813b011404e4c9380ce324a433c1f710cd304601f8c10904b03cc4124c01862e3002451c0f311451d4628a87508bfb07f42fe474986161d223a3c0690e8d33362868ccc8c13082c3044cb1841632c241fc201107d21661068858834704740d14d3f86460a1269dc2110ee113f608084fc8e7b03bc39e4d3386be0f7a408c14b1021177610585dc8ce70c6c3394d3180ae09c2694c47709b61594223858a9a4f11dc26d803508a62c4c1684d23833e3d42690c01f00420b3407484da8eb719443ad4d1d8d5e176268cc1cb0bcd34560e585e50da60f92688c533063e03aa686c6350cc5342e12e880e9a0f170c3154d038396335267bc0ef013642a403c4cf38da60eba674c35f07c111f621d847c99cb040405b4ce18a5a0c7c33686968eb7292c3ad483b848a20ea66ec45d17e12af65c586410c622af2172c3e505ca1cfa55fcaef08ba2afa3a0c03b0e81212603580fb10913366120830d04ed28b607d8a2c99ab15942f24cd18416059a666c43d09ca12f2664c3e5082919de12786769103080407e88808c1314ac3044bc18cf218e426686568d2700f45e0440f881e1a4a662c2c505e9330602c80b0960f13ac02380f30a1e10ec58388510f42418c36487bb08be16d42a04b0789d6011c07985ab0b5e117c5838540997b16ac2d785b115c11c7604380690b2207dc38e885099730d4435a48b58ca222d265bc1e9016532d630d89829963177c0e94ca987122e8a653ceed1dc6196c755476983f6167c0ba473985ba09041808769194e105c3978739136a304413b836f07120f1a653c2dd0131328e2d286f0993f0a841c24c9b865e108264bc1f918ed324e04482450d29027616e809c8e3317dc38c8756991f0e2425d4c8b848209da2fdc7570e3217ea642c2450ac531fe12e83788f0b0c1c82c45a18d821e1203ac0750b4124e60e589388d5b1ab41ba4c7b995a1dba63bc30d14d531ce26786568c13177c3044c6d8cfa02bc2844c698482275262fc43f0979313e2ae8578988b09743224a4b802e001c5254c3b8e3e3f7423c4a4d949a026a13ad0e50e3e09d43994a31887628c261ad0eb06712f46364845e950309fc7e3817894fb1c943d28479001201da4eac3010ac51d6e3ad827892971b3c369825492730d941f041a3840e068c0c048cd848222d61878278911b11ec0668278910f15043e1c7c30f75220e07380d7033e08ea42cc32114f91a7606b80d50d391d8627c8759888e13620dec30501e2419a002c3cf05b21d640de8005002621623acc7610ebe1e043988759000e0262433c5d103850fee0fe831107f5216617f8bd0909f07cc0898178908701940fd8aa29083115436a483f832a060241ec5df1e5d20ee183827e907304840c34837911a1412417c82f106e22d4099894a906f04bc09b88fa905f233449c813113a92066036903a83cb025c0f248178dee1c0a40ac6310c7d20461dc8f72901f1904406c6a90dd920261018bc6900f18bc31f48038dfe132428247ff8cfa02bc17b4105803a04123fdce891d2a196c74e47f987960234048834504d20bca3f9c269070d0f2e42c83cb11591fbe049808f0bcd1f9e3f38dc309ca36fa3f3c4e709d239323f2c8830bde221a1e5c35918da0f2c3f287e7100a1ffc42087ef107620f43f8c6df15011fbe38286d7189220fc0db808d0122023c72e8dcd0566025c42187a310711fae049808d0cf220ba3f4c45d0c7d1f9e3f382210452218c3f985b71e2221023f3c229011a023c0f7812902b209cc41947e58fce1fac3f787e504421f9c40647e58fd23c843f247e9811a023c0f7812902b23c8413987e88fdf1fac3f8860f044230c43f747f18fd630c440147eb8c1e1ffc3f88c3b10761fe411087ea8ff318542f68093011a023c0f785e70252319441f47f1811a023c0f781590fe11f9e3f387f91076312441f81b7214a20f23fcc7e70ff23c442d688608ff3312437087f9036e1fea3fccc490dc21fe43fdc6ef10cd1fe685288728fdb1a6c32c47e78b663c442d986eb0dbe20f21e5c811079620dc40a43cb90220d6461a83cb1892206404787e70fda1fec0db884f1c591fb61148f2110390f2e37086eb079608bc40e43cb8b5a205a1accc350ff20f2c403880910220efc40783c50fce0d643f68815105304cc1ba47ed86b2023404787ed045207bc40e812910511fb66248819077e203c1e287e7011e1fec3f6812f036e37e4427c16f102d20de37086eb0b52205a417c54f0a0920a679083750fce0f044074809868a0234048880905e5209e2e185869013) (ReplayFast.packedGroup 6 0xddc7898dcc92cb3c444b24b018b5a351c4e84afd8b5a16cc4c54a278972340c1bb8dcf16011bbe5138afd0dde265257ec6f11ec62bf24eec9dd0de10fde12e837906e604a435890650b150dde7b283f706ee3dac7a74cdd940233744db43f79eca0fdc7b5c1b3214a2c82597c4590b190fde83783e086ef3d947898a0107ee06cc1bb43f78b9a2cbc7b5825d132e157c1fb4b2f8d5e18c45978b189ed717343b6907086ef3c4c7b28a0107ca0abc1bb8631188609744bb904b132d0dde4d7837714813d961708d03166d3c4e6fd84b8944f1b7c3708a269bf705648204a6184ce09b401b49799e2225e225cc4b91bf60b8225cca6105c22bd47b283c109723c4a68ec2571eb129861708d1d1bf629827a9c4b10ba93c364e08f111ea625e2530c99314c2276c12e8f0d1e4316b456b4a6195b229840d990a515ad298639f838514c2052c789ca251e42241268ec2e11bf634725f9c1cb17e534760e5873f13262bd468e8a2514c23d8c4ed4d1d95ea072c1f282af204e0e247898b7285c30b845a84cdd9ebe291a170c2e1136d3196369902c85c32d8c17085f19ec62802170c2e1168d12e61af83c11ff63ffa170cafb05c212e459b835f18ca0efc1c044b986be420a170cafb05c20d7c25c85f097e71cfc530c3b70c8d17c659b8c65207112e60e5906f19d10b864db8afb148e2d8c530906f19d234cc0d982af06be076c45388ab154e2cdc66e8d1d09722fcc2f88f6b07de31941c2825705c20b7c5f880f1008e3eaa632c12902963194497506f87ce3dae20e8aa694c30d7c81381cb19d20f945b983e7055e3dac2f384b114c241ba7ffcb97076a19dc7ff508383961cfc7ac5081a0ea15027e2cfc513f141fe1578660a0fb310c35182d70cc141be20e8aa0965f0fdc31890a5165d0fde1fb906ea0f718c41fb507784ba2fc42bb8378a0e716dc2d489089e133c2455a5071945641be8528a2ea0db167438585f69ff700c47fd506b9ebe2872789cf6b1e250dde12e837687ef0d441fb47df80b61f7a66ec4b719b941a60c0828d075d414e29e85af0c251a962f785d485c712c419782e3012a3c145f8865b08b2414c352506588b2190a615c6f718563eda82cc1cb1e273c4c2f3502d83962c4c2f4902d2031415e12e905586e61ac432050538a6e140a330c6310cc1413e2358edca0931524824504d8cfe1c0a825c3510abe0fda823c961065940c600f803120614116073823aa08740642f45041993e0e0281fc121030540f6084823b2077039c2ab5039876e0e0281bc3c3170d0f061e08b86a06b148423b50339f461e82818c163205d3d9e02c81ee9cbb157c2f78f6696e70f945b983e09ab31a0c7f149b9937239744e84ab78a56136a278c5b7156d13b625b84ed09e2184416d8d590ba940be0f780fd0169287e37086dd143d275632889d4a05b03647b5502b8a4a131c2804023811e008c80450299fee0f7a813c08f005a3eda80fc6eb203b1b8436e8a3e9fff3d3c1fe81c5106706041d44831906620c47ff49eb829a087c12981ee93bb27ac2d689dca02b16942c6814d202a27c44f285af119d18d631a86830cc14066295860a93db27b42f789e6a02b27cc809c5b90b5a232a805c20307c140261f083e301223fda801c08f01220f8a800c0d101b208ea7ffcff7006e3fee0e38fb69fef0dac1b680369fe73fcc3754ff583de03f411d4e779cee141a7f9c6df0dc228a2681c5651892340c0e585e90a563dac3054fef8a7a1a8276ec14d0b8e16326fccee31dba13a46f645d79bf2175a62bc5a50b191ace2ac86b318ad3fae7e68b0a9fcf15642c34f6b81ca08447b54c5798ae162a62dc3e7083d0dde1a8837705c2025462d4fe58aee1bc2352c32f0d493f8e19786a29fc314f43534fdf84ba2e2a7edc53d0c313f662d68b1a9fab11647e8cca30b193f3636f86ec9f97079c0e94fc980aa02c27e2cf5f14813ea612e8fa89f8309744db4fbd80aa03fc0584fb9815611c42844fb787ca0f8418e82cc9f631bb436f8b009f5f1b7436f8b169f5b1b441ef4fa986ee3ea43214ac18dba2b027d4c4590252162a7d3c365080e0f7a7d2c5c70b113e862d285889f3b016c2c54f9b8b5a2b427ccc55f13153e5e20983de9f27157c56a49759e2209744ba4f918aba156c57f4c4f88ba313a7c7c631197225ca7c6c5a916152ade0998ab69f1303f40584e3b8262234256dce3b15b53e1e072823293bf16a44ef4f8384ba0dca7bec05701713d964ed899315d23d8e12e8c429ebf09743b64f5384ba31fc378857717e1337622e8a6109e20b6c66e484188a621027a7c36507fa0f827a5c09705c13d0e02b80b29e7b0ca417a4f378a4218aa795c79d07bd3c9631887e89e3f095c1b94f138962298271bce3716713c262ad857988ba15e2618cc3115c5375e1a8855f0d6930c66eb8ad89683095c5a08af518862ba25a0cb41188630c2752c3df0412074a591c0d70f212bf659185ad15f93a1e5a38b211e0e2cda73bc7910a421422739c0e7082539b61dd83a89cbf1b5c5b44e5d8b5a3c4272dc2090821395e0d9889e9cab00cc01081629ca700c47c24b038b5216cc5814e4d8b6e1baa71dc5ad159938e61578a609c6f169c5874e13842603aa707c1b7113d382e09b82729a3b34743314a5d836e2972582c5a91609381e1d68e03840e04740e94dff8bde))) (q (ReplayFast.packedGroup 6 0x844424409d81e2027241fc115107d1ce6077873884eb019c13a44b5811612d21e6c10107993fae032901a8f9f0c1c3e747678ca21d9c45a4349808201da1a0c349068203aa7f3c36307013f6608490109f8b17142c4455d8aba3f06098857a9f570c645fd4fa99c3e361c0c58e409f330bec17c834105a51dae75e8e7b1bd61dac74c4f93811a024c2834f8f811e024c2f448758b3e3b7a011c08f0122036406d8875004503ee07d80b4800b03c40024f6b8da21b0c1d64f6585020952791cfed0e413c4e10884109e2315942b48f849e1b046c0f74f0983fe3e12753c05d02c5316e62d8aa69a1b12dc6864e83806e071c804459ba01a166a73cc08f01220f92729ce53059539d67548ebd05b237aa66ec09319b9378e10883e09bbb071c0a281ee9ba337447538de305b639e26e8cdd105ae0b746ee4dd19ba20b6473a4e139d0637d416e8ec891db052c11d41c9839223b26fdc60b0bcd375e18983190ce1373618982ca9a4f081c0c04825808e209268cc24d05a1340e1af838095ff0acc44f498795fe261c58c43c186be0f0266ec447006d32e6087817498cb114c26c4a03875e280c1d5496581a62592564cac9136d316e54183e9148d2fce2b681c917e62adc2f44bf38bc6179426d81c91e912fc61d78b2f82421b52568cebd1cf60b5c7544ac996c60acc5414a8d828a00da543c36106c600da522c36706d200da513c5ef15ad20de0ac83868feb1fd441b49999e1e00dc0a38588932702bc282498f82960e1a48cc6d3075523961f488e4920f24642f789148233046408d86d491ff035c82248f7843e384a476c56d0bc923ae7d786ec90db0ffc43648e98cf61bcc791483791da2a223fac8e90b5223a42db88ea8be323dc2d485b7120d0b8e3fa82e30b4a0b844ee82e305c217c45b1822311fd17c61718837131e17c451389930b522662513c90f0b5241dc4f3490f9f9a2b5a2f8c9b7106e17c417148ff91fe16a42db890e8be317c44c7c811131e288651085a90b6e2452480c5b11201288648285b115ad23a654385b111d123de47b85b11591266e57b892b0b562c72476ca8d0b5623b24c7c81115f624bc2d58b20906f0b8c2d282e113ba263c171883705c2088c4cd481d805620724cdc99b118328842d485b7118128864c585b1117d266e4cd89fc91ff2b442d888fe93fb3f344028a1a933716a42db890f1ec6232a4c7c837131e266a27ac4f50e0527765bb89dc906f0b8c2d282e10a9e0d7c170821713822dcc1c281cb03d227f4074860d0c561bfc41b49fd882627e65348d3293df26444cb85ab118927a63708a4493bb11ac2a78f7b0b1a159c4ee86ff03da14224eec62b03da3d1c28142e38de20b8a4ebc1cb0bd1273616e87409383085c0f38b72937b17a430649bb9f8226e66218b6293470354069841285c70b8c4c78b6293373f144d7498f8be226da4bcc25d13990b8e4bc82e2930f12dc559497986be37ea4bac16f1c8125ce18b841285c71bc4171496b94c20dfa171c2e306ca0d7c66e481d8036058c1eb4601936609744fe42e385c61fd457d8601103a313c563460183960f943008b7317e60b840e58fb7044640c244cc9b7154e2fa45b2460185c2039c3008d271a310b8e17187f584520b82171cb6316422bec2ad89b7154e2d941978899166e15ec09487f503661764171825704ba0e14500489985c2072c1f083e5055e0c7444c860120b11ee665687b892cb035c3064899a04e0b840e58fb7044e009c07584c70bfe3462418cb8b153920767848afe903718c465c47f78aba3e623facc5b07c11bbe83f83de8aa715747c944ed8d0641f21bbc5530a9603aa170c2e116760ddc1708dcf16210dde5a882e186ee0d3c1af84ed05c227bc7c189a285c313b41bb836d06d61b4c17087f50b4a16242c3815708b21fdc377881b103a25d23fbc2e106ee1b4c3fa85a50b12055c2c384ed06be0dac23388308feb2cbc276837706ca3fca170c7f5144e0b84276837706ca31943fb898d12e6266c370855d1f1d1fde83b906a8feb0b8431884ed06ee0d941af834f1376274c3708c6520a227a2276c37706da0dac36984ed12d625942d285890b0e05340ab88990b72119c3fa87f71fed226644d889912eb119c01b496586ee13b44b2897906ca0d3c4ba837292f3259427689af12d60ddc36983f692cb13b41bb835f12ca27e24b5c4ed06ee0d941af82e112d616cc4eb8a211ebe263a4b5c37706ca0b842768f11148525961b289bc8ddf09745f844ed93723194597863106ee0d941a786d309da1bbc7d489790b4a16b42dc898689db2cbc1bb836506be13b44b585ad12c913b64dc8c65165e0ddc1b2835f13ba13b44e049b993722cbc1bb83651ec62bf44bc49b9965e0ddc1b2835f16023c344dc4c6598ca0dda597cb2f0c620ddc1b28d0312ee265c3738c651bae267a681cb2f05c218c41bb834f0da63ea2597c37706be28021bbcb2f06ee3faa597c377168d289e37882e093d711647f349e38b62247225cc4690b150dde25c83771fb2340a25cc3771a0616e42d685a513c6289c25c8b2f130f230476e814d209e27ac2c489870366156478b4b2f8b4a09741bc8bf102522cba681c6f106ed278e1bb8f131a0616b44b589e306ee340c5138f131b9a13b631885ad202640548278459139613b43214dcd86ee340c7898b009a07) (q (ReplayFast.packedGroup 6 0x281e2cb91449033040c0cd8d27030a20646cd838906320c9418f83230956368c6d38da11b3e36bc07c8245140d451e2998db30b2245162568db0a28703dc03c42a5854a36928a0c2d706710e761ce8da4a1e314ac878439987323692642c089190944fe89c908ca27b194428e9063136a11ec89dc017116944e607c9137861e1d6a863c5df1eb542366af829f853e3692535cd9917ca29aa718c8211b4936ee6d1830501f21d6c6dbcd9f153f0a5c6d2482183e22082544cba71b3529de45a8daa94df0aac6d24a3f8ca210ec28e8480934f213c8638bcc92d30dfc7b9805b02bd0fa654f8a7707d228fa477ca3b15320fa453748e591b223944774933936e2bf44d3493192620b6c16b8dba926336dc16c8e30920b2a244a281371389230e461908c917722e448248af915e22ec4998133126122ee097813112d122be45f88af026e22ea714d1371c5213a46d7513789d613946d65135860641c23e1c0f70f8638ea899c1ed2131442602f8472987b03bc61e509980aa059283ac0590dae111c8844e3b89ca426204fc6d7003e027a6edd0750a85372600a8478927b0f9410483de917322e471d893c95ff095c6624a5b944a296c1f48a8a90d305641eb4863836e2bfa1dcc14b07ad0e0e1dc838290c321842d485b310d1218643085ad10c5214e1598852988302340488c4090a7024c0468091011e025c6ed8dc9096e06dc4294dfb8b8616221acc0db01b210541ac4d7981ba0364049808f1bf535ce15986609ae3023404886ff05f11fe65ad87f89acb095c1794d638d3619726b0cd631ae2358416b8d649ae30b6416d8d7286b30d646b847ed81ba036c04980910fd935c6046809120060f2c1a28a650dfe0bda1acc091011e0eec1f1835896b702440478b5a83831d1c0e088669ac7358c6b882dd1af144c6019856b03a317a40e885e2898f131c2ff85e2a25f0db45ea512d858a3314895c2f901fe02ca1abc357025a0dd2894c52d0fad449e35f87010122023473c82f70795449629685e2a23f03dc07a8cd682ef043c0bb4b158a5614cc32b49519fba1f02485c951162a15dc88f81331226242c406c80d0c7d448e03d91218d1e414288fc6d913ca1b64465c5b7119544761628b96a2370d0c21b51198482445e1808278a2270a845c251118d1e01ea887c60f0aad44367ee87969e67143c7999050a21742ac280510989f211ca883c4fb149d2936079905109ce2932882c6d913ea04dc4ac5103850a0ab2880c6d7088e1d6423985df1ecd43fe0fc8cb8962b1b5c56a8f81159d254636b8951159e1b5c87f495192a22c2c2bb85b3161e201c58a50fb81ee0d224a8c22312a23e0436c90faa1ff3e0456a50fd89ce221a879c02f21e543ee4f286d715aa04dc4a950f9929a04cc49d482d82521b5c36c83d7105943de0bf90f580620a12879c6d70e02006c049850508e527862db890a92a31b5c36c895113c204dc56750458096411248ec5970b2634e2483c90712393cf61f483d308360abc79e4fff86523ffa782c2b31e0943c622985db0f2143be08c803697e30eac1d7820d17e20602876c5e919a2178a873c2c107c9439608182349f5714cc7d54de38416378a871c03b20e135ae031806500d235aa2d0c0f505fe090c01f82d7066a16841304027806a00b4013801f205118ce85f90e481f7013c07d445b80ba161a131c2dd002e00243b790790d820274131863308b618fa86fc11702361792491c3b712453f66048831f1fb1249658a89250b562bba48cc6c512311d6e28e875aa1bb03bc03c50db863e0b4a3b3c51d08761d9a86cc43b048a14743b348359112208c12e8834a1af00c40ae50d580760262869c11302e9434608c815ca19f044c0df50cd83120602865c251059543262958758a18b17340e950bfa1d60cd285ec5970b7542ee21f851508f542e601d807683a3082c0e850b7841e06121c7c24305ae0e3a859c65b0ec93e7e04482ff05ae3e7a766ce9307223b32858c7110e6942be0818201047509567fc82e704a93fd61008ff49a4f04746934f5780a23d5a856c05102c542ae294844d0659004600880170ac5429e2238ab68d23147c34850a5899e17a279bc5ff1e6e178a851c86d1a66298c21b509f82a60e1a61ac0f5186a01e284dc05f013e09c284cc50d0a85425e02f8270a1272a1c01b81410701424637586a90c81423e36785e50bd2115455b498d8a561362461c98d118616cc45f508d932226942da88c4931b16e42db898c93df23044f747cb8bee06fc7f687caa1173c3c2c3508989ae178a1dac3b51ee5421e1da8922a10b03e42888f9e9fff18c47ff8640a107017c66e4b6d89ee2db2811c1ff011e0424811507f83fe07427e9c2031fa541de0f581d2a0e3018c880478b81f20ce42a187130f153c8e0df8f2300ed41be0fd8593197141ae28d8850a0cb143c2cb8850a0b3024418d80eaa0a3145421f8478914313a4450504f823a32c23a2c03d0e89412e21687028fc707ec3f15045887615dc22f50418202148427b80b30042136281cce9907223b42818c66509b540b607a8078a04f14741208766a03719b426d5015836e42927d2c14d1f49404e36886c3075d282601f8c1d14114046250858aa01b2ee403c4fff8cc2095c15782f49ff729ec1628fac94f719ec53d4a7d8a1e29f25d5c30517553fce0578a129093) (ReplayFast.packedGroup 6 0x36aa147c1a101d2035408e8d9b018e00cc012802b017e07dc0fa8db31b4e216c53783211b6a357c6cf832d0eb636aa0d0c03303420a3c1968daa851f0a3c6da802b004a0e2c0d080eb073a367c06380ed073729bc3ad8d5e851f1a6c0d0c39d1b3e0e6c1478da10a1606846d38067023a366c04380c707a236ac29785290a6236cc6d68db503ee174452a865b222a1c7c060869087a30e746cf839b051e3684122850b00ce04746cd8087018e04343858db50a6614b46d98dad03ee167483385630ebe418c325865310ce41441e88c148e170914285811d1b36031c45a86510eee32143d481f70f6236cc21f852b1b590e6e5378d5f01ea2a02147c1a11b4e0a3c6d2839b10410a3e285839d1b3e019c08e8d9b010e031c2ce8aa320ce44543af8fb520c603041478db50e1614a46d5865122761ec6285847a8e1704746cd8087018e142c1ce8d9f00ce16743af911501820a3c6da906720c606846d3810d006236b43d882d30792219c38547b19b5a36d42858087018e019c88a80c120ce1c5c83186550d221744385cdb30a5e36ac328843f08f51a4628584c3087e10f46d58da9091a12246af8aed21d10a3e285810d006214c4299852d1b5636cc6d685d110ce10fc14741a1873a367c033811d1b36021c08f80c7021a00c41f381f5034217e4348875f0f62142c29885330a5a44546d58db31b5a03042e88867087e0f3c38584c28f631a6c0d0477f8bca1e42387d1611b551a460d085f9023a366c0fa839d1b3e019c04380c70b3a453c0d0811d1b3607d404380c7073a367c03385f90b3a00ac012838b0a1617f65f080ea8bf30094015838b01da45ac07585271b5d068608e8d9b03ea0f9c1ce8d9f023e031c0868025005600c41c58db5034203b48b580eb1b5e148c29285211b5636cc6d686510ba217f42c88db10bf21f643d886910ea21c2e32a89bd1b4117e68b58daf0a4a36cc2908dad0ba2030c3af870b037e17e40ed860f1a4517f660c91670bf906866da811d1b36021c06381f5073a367c0338519222a0304551870f034236cc3bf86511b5642ac2488dad091636bc2e88ccd1b511dfe06386910caa1dfa0d0c5190066212c6d58da5073a367c3288067023a366c04380c703ea419c38b9063191e42dc0c481a122ca357a647c39d1b3e194408e8d9b010e031c0fa8c8e8a33147428c914a8eff04746cd81f507ce0e746cf8067023e031c01889bd1b4209141e7877f0576196c6d68c8500660094015838b0a16144c26d90491b5d1dfe04380c7021a1dfc4ce875f216a070c28e85190b9a36ac7ad8dac937b0f84169439d873a43d23b1c2991abe0e661498dba851f130c1e49158818f0bf401880c7051e0a12172c38b0fc605e46d985970c1618746d8428f818e0a3c6d1830307310a964338dac819326f42b6860c818f367c1868da70602368c01580c7004a3002063cd9f0602368c1868da705fa3f4c1878db50a5a36b42988dab087e14cc6d98025060e36841808da3061a369c06680c9018e0434019801d00560f247fb83db1b361744433875d0ec60304261865505ca36741208699007e0a92576c18907162f945768da4a2eb07ec0fb8d991b3604748aac38b22aa0602427c30f0b3e1944427516f8a260c448334c779f6a20ea1c5cc771b5e0e2c28882051b650e2e63b8daf071645ae07b916887170e2c6d5916b0932357a8b5d16f153e367c186916aa2df0e2c6d580e722ea45bc3e88da8a2df01048b75175871636ac0f88489229336a40209071011645228b2c077001211ea1c5d16518ee36bc2878a9f1b3e29bc0ff82050406357c6cd8db31b4e03dc2cf838a854b0a946af51738722336263bd16918ee45ae1018da698ef31dc8b2c2011b3131de63b84a722c931de54f8d9f072245ac3aa8fb5153e367c1c881f118ee336407a8d9d053a368a8b7d165153e367c03381f1200e021c6cd8207041245ba8b8c25105a545be5358da6a2db03d48b4516b840207fc6cc86891b350e661cc8da6a2d329bc6af51678e161e928b2c20117c90a5614a8d5e851f0a3c6d2516381ee41c28b0c531065908361068186a2bf165c0d78db0a2bb143421e84be852b0a546d24a819b4609fe1538da4801b07e40328391001a419c1cb89b5002609fa006c00d001e2a027aac69f01f20bf4190831d1b3e368489f8d9d0f0a3d548a0515b85fa0c5418b8d9f1b4e09141c8884f84fe3f1c42747e18d3e1f82597c11f165d1e660bf8d988c670bfc16b86330f324272503c59f140d26f6108866d137922464488da4851336941448d9ca2b31954169429f853e36728abc7a50f4e3d347da8175002609e28a9d1531b6145560ce8da4a2a706946d24fbb9f7609f28a8cbe1229f143c8a6c50d229736ac8a4d0ab1b5944d613b8fbb21d143de0cf90c0943304740c0481984820c0407c85330a5a36cc6d6808b0a1e01a440c87a720c63ed4833827703f607dc1c48d991432366a544c0691b4603e401f80790e3e3fc487b8d9f0602090489c82771b6a0e24299852d1b6636b460b81fb03ee2a246cc50f79b4603e401f80790e3e3f742858dbb1b6a14cc2968db31b5a022c828859f0b2236646d8819f21ee349c1d18d9b1b4e07d489a514782062f846af9145807e450a503c1871b31206621f851520a211ec40c8db50ca20a646cf4819a28e281c6cc82011031)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc18d8da1064636d404480c7062a368c8b681a11b3201941908da703f24454060816d01d20e2c306416d8192366c1a48dab0b9a177c3a88dac800700446d980c91b3606846cc80c7021a0094015803107160384001816d1b6a0704299828501d60e241cb81f91b4e259430581cf046210420b6c2910532357c1a483991b55000e14883491b56000c3b18db4800706846cc800302da05bc0088db301c20d246d58065018e04340e085330b3a3d341724003852a0d246d581a11b32165c6d88291002236cc07080c91b36031c086803100060a940fc8da70c3a0a7c6da8603039e3f4c6dd4003802236cc0648d9b00660e2c04580031b5a01dc29585df09b21ca430284e30e26183c2a042a59fd60e241424291802236cc012802b049236ba070c02500560e2c076916b01d614946d740119b6e03846d183491b560a946da8651071e06846cc838b0522004419b8389072222446d3438f869236ac0d08d99021a0c4c18b8da11b4e0e441c787e285230a946da80e11b4603246cd83491b5606846cc810d0792071c1ce83171b4e0e441fd82910fc50e760708da3020e0d246d582a51b6a19440d08d9903f6167c0648d9b018e00941c5801122d60cdc6d783912046369c6d28dad08461d1c119818922ad0a960708da3034236640fd83491b56167c0648d9b018e04341c583190bf207045da839703120e241c88da70852041c20581c7046507060648d9b006600c4044808b1b4207046d6428f8cda436a070d16d002306846cc81fb069236ac2cf80c91b36031c0198031002219446da80e10112022c6d08dad063e0706296866d05a6073c3c840e18342366406381fb1b4a0d246d5859f0192366c091810d176a0e5c0c483890722369c2128c9f078d004652c80110901032606481c11b6a0094015838b063217e469681c11b6a06846cc81f3010e0d246d58065018e142c2968533222a36b46d987a901c103260e08db5034236640f98087069236ac03280c71b4645b41fa91150f52032429685331b5a36cc070c43f0b3e11e2064cda30342366454f8d9f051e0e446d3838901c206cc019801d004a00ac1c5839d034236641c581b3038236d46d180e1051e0e2454f8d9f0722369c0648db300560094075916d03e6031c043806507ea42d47f6810d07161a7420a866d07920a92064c02b004a03ac019801d0d3a10547fb80c907c90fd60d08d99153e367c14783911b4e0e246d180e1038236d40d983491b5600cc00e802500560e2c285851501d636b434e866d073b10547fb8cc8851f368c07083491b560094015838b051e368c8b681c11b6a06846cc81f3010e0d246d580c7021a0e5c2cf85971b6636c414fc53305150a3e285850f0bf903868b681c11b6a2a7c6cf81a11b3207cc1a48dab018e04341c580e9064a0c7c6d38da107220f3c14780e10386146c2e6860d1b65070654f8d9f034236640f983491b56031c328851d03820a7c6d1916d0ca60e441ce8da6853f070407483491b562a7c6cf8651034236640f9810d07160c4c18b8da11b4e09148ad83cf0722213c2cb87490ca636cc6d8876f22d63fb46d78cb5038507061a48dab153e367c32881a11b320434012802b07160fd414f80ed22d645b419b80eb1b5e368c1c885250a42369c6d28db31b5a108c3e381c0853f0d246d5851d153e367c32881a11b3207cc0438065018e2a8c88a8fb50f52194c3488da3053e22d46af8017000e12040b790068d2306846cc8a9f1b3e36941a48dab0a3a07cc063808700ca2a8c7da8651053623346ce4653869236ac28e81a11b3207cc0638087153e367c32884ba87eb0d246d5851d153e367c32881a11b3207cc04380c7071212ec19bc3491b5606846cc810d004a00ac1c580ed22d603ac6d785250a4236cc51a8dac81c30d246d581a11b32021c0f9810d018e0e5c2cb8db10b3e36cc7f5818900ca2a8c07090b51fda21dc1fa81db082e0cda1cec317063a368c6d0916d1909042e0d08d99004a00ac1c5810a869300cc1a4832c821721740858da720be0e446cf434983423664063810d0a1614bc29485231b6636b46d781fb011645ac1a4839d17690d262918daf22d606846cc80650a1614bc6d981fb018e14a46d6808b0e661c7c329816f0b2636c424484971b520d246af465383423664063810d12fa142c29785290a4636cc6d68daf03f6022c8b583970b2612546d8464ba2da43a228cc51900f1158e8168519800e09da1ceca6f1abe12545f2438f9f8e20ea147c75d136a0914144c39104ed068601982891b6a1c3c6d2819d03420a246da83231b3e0a3c18f8da101be0e241c58184851f06841448db50646367c033811d1b360c946d3831f1b420f3c12283191b4645b414780e9010e031c08680330ede26d44ce8fed20ce0aec0e185150caa0e72144c5190ede06841448da3062a367c1898da1048a0e3c53b4519823a366c0d082891b460c5c6d383131b420f3c18a8d9f048a0a3c07480c7021a00cc4ce8fed0576070c32a865b073b17343c88dac85130a246d5838f834203a44be4289873a367c5378d5f00c604746cd81a10642369c18d8da1079e45b406a810d071614744ae81db0512105c44b8da4851345b41c78288853f45b43288c69053d0e7628c839c87a312446d5439da2da0a3c033811d1b36021c0639067034203a4019832d227a) (ReplayFast.packedGroup 6 0x1c7c7f882770712003c67d827f1b4618cc6d08279018e36640628ba304ea07cc6cd400f8192367412080110e3e3fc413b8da5000e000c0768a6f1abe018c0608733084a003a008c01101930a846d2400f8112021c0078da11b3632a413b40c5818e366400180ed14de357c0448087018a36846cd8ca91f8500460088d9c800f031c6cc8da703f2000c0768a6f1abe2f8454f8d9f0722038400384a11b5101c630e86088023451c0014007808206e4838871f001e3fc413b4003802236ac0b680030a5e45d46d9400382da05ac6d780111b5601c454f8d9f150229bc6af838b000636640fc81f303f6369c6cd8db3178e023c42d8da11b6a1a7c003818901822f942f9861d0f69001e0088dab15022a7c6cf816d000636640fc8da7071607cc6cd808f00e207ec6d9885b1b6a05ac6d7869f178e3684180916d05221c9c3c491411b4a0a846ce400382d636bc06480111b5601c45408a9f1b3e0c045378d5f00060e2c0c3818107120624148871f1fe2037c13b827d1b42001c04890ab0fa203ac6d68da9063e06846da429194de357c3258a8082db03240088dab15022a7c6cf830114de357c8b6914901922a0454f8d9f060229bc6af916d00c605b483380111b56022c6d685290fa105b65378d5f15022a7c6cf816b1b5e1c5c0dc8da9002236ac244816c837301048a140c9819236bc0b5c01107a10326008914c818f000c8aa40c18712000c1c5818902d61e62036c19f030100460368daf018200446da40c194de357c5408a9f1b3e0c048b6875a80db11d45408a9f1b3e0c045378d5f22da0e2c89c80c10a1e36d40638da101220c7c075806d1b3206e4148808b01910a46031873320ce41c4629871f136a001c874816f04ed06e60fc82951b4d031e54f8d9f14de357c54083010a1e44e46da84750182000c12282911b4e0c9406382951b32238404780931b3636b40fb843f1b6643dc677816d0caa1df43d782bb0372130a14ac1fb109a36ca063ca9f1b3e0914044850f14de357c540830122da018c001838b0e66419c629871f136a43a413b818902de031a148ca9f1b3e0914044850f14de357c540830122da018c001838b05221ccc833871f136a43a413b81890722031a148ca6f1abe2a0454f8d9f060245b4001838b03f2366414882771fe21c7c86690e8852307e46cc83891c61091e0448063007e0b5c12180790e3e1c9c67d8789175a42740e0833507da1a1439941c185fe45020d0c5371c521f0c21e91430d061c7c39184be82f31c34393410b8a1e1eb2060cdab1b3e03046ce81791b6a44e48b440c1860201a48b5850b00060e2c89f8db50a5a14cc6d68db3011610fc0608aa30e66419c7da871f20c611e450383890a324232060c003071607ec6cc8a6f0182357c82887a70f523ed439490e90a3206240854179865203a41c588191512357a0b6c30122da000c1c58717136a43a42b1818917ca042e1c4817e81c336640fc8a6a802309fc6d180111b49031e0c08d988023129c6d8810922da149c07080111b421c7c67d810b1b3e0c8c063401194de357c001838b0b4a0044874410b80060e2c7f880df0712137c6cc83911b4e0c9421286970caa1f3a070ca6f1abe0424293838b01220c7c7ec80e300e236646d584a71b622f942cb90e90d1e4144064cce11b59031e1c5806f20b20a3434b8da11b3a19545d640c180060e2c2c89153030100460c4818117c9000e1a48dab0192366c001851b0a2a143c6d98dad1b5e00362ef8f2680070d246d580031b6a00446d98a6f1abe06846cc80c700ca030400680e10382314c0fc884d1b4d000e00680111b660d246d580031b3e0384063839a801b03040018d9f069236ac0d08d99018e05b408582471b6a19440068da7062e0c746d18da11eaa1e146d787770f52306451f8dad0c0e36a2085c0e90182000c6cf80111b660d246d581a11b32043405f916b22da36bc6d1810b06320c4c0bc8db51b421d543288c76848f03040018d9f03423664063810d064a0c7c6d38da103f20e44327416d8182000c6cf80111b6603246cd81a11b32031c08685df1b5a022c0b682911b6a0c946d381f9048d0a460b680c91b3600446d985df1b5a173406080031b3e0d246d581a11b32031c328800d1846369c32d831d1b4105b607480c1002236cc0d08d99021a02fc8b5916d1b5e368c0858319062605e46da8da10e9e32b40b640c18006367c0088db3069236ac0d08d990716165c6d880c122d645b40708daf1b4603a430d810b06320c4c3028db51b42194441d8c7b02d903061a48dab034236642cb8db10006367c0088db3004a00ac06081f91b4e29bc30e829f1abe36d414882491b5e44e46d18bfb085223fc8af8da4852303a414540c18006367c1a48dab0182369c1488317063a0c946d18da11b6a022412289d485230a440d08d99052a05bc03280c720ce1c5c8749168852b0d246d581a11b32165c6d880111b660a5414f8db4818306846cc80031b3e0194063839101820a546da81c120ce1c5c4da8cd90a3242346ce42958182000c6cf83491b56031c32884bb052300446d980c91b360094015838b011636b429585df12ca03aa060c0111b6603246cd838b01d203040458dad0bbe1832060c0031b3e06846cc8065018e419c4da80c11b6a0c7c06f8da081830d246d580c70ca209f2001c0111b66)) (q (ReplayFast.packedGroup 6 0xd7c1e18b829b43121453d4125824a179a6cfc5b71f81367636c8f1a9b3719f405782f89b333ffc3514d699fca1ab26b2c6670e05357e1628fad04e93556435856d211200da6a8c4850da92ee611f8bb8890b21ac2424d4d828225ae435896a942721ac1338a610c722f92229c67b0e050f6e16080af07b611242298a1287b721ac741803707b63c326a4c86b011a426401b8f0f1a5b11a42c34d238b3a07b40ae816102363dea546c86b02aa2a32597cb2f030134461df829d070d1d6e187875a99e710ec22f4cef8876409a66cc6790eb933067d786ea98d331a41c04cb78cf619c2454cff10e3e40b2447c50f08f1064e0b7819290d722a444788a91f9a21aa454cf8111510e76057839c996b02fc03b4ca9a072390264fc1590b161b4c1c04c8f9d9a391a642c2c907c931ee02e8f6698ef0b1459383e30da20d94108877114f531ce2b2864896ff171c0a98b7f18d31b4c2c4497d8cae19bc18f90ca8fbb0c744be441581d21052012c033004a2a243ee892298bf139c39e4c3b811e35224f6c9ed13e5309e37e862a9847308c6f480f91bbd308e07880f31d75306604b80028bb7176c2958c64982b02240438e60882303645ad841088ff147423f4bff8b8616325fccf0f0b150a7e19b829e97e72fcc2cf85931de52fce77a85971df5118e2bb804b08c52f9637a86d50adb15b42b580368fcf3bac34f8ebc8d231f9c3488dc109d639425f0c67d1b852f6602181dd17b12e8e289869f0a8d2d0e083842906992c76102862a8adf160c2b74aff84ea14b453d4adf86522bfa183cadf16862c742d38af6848b091418382b696db01e444b803d000505a61628168920316a44804b1f8a5a406a589c0911a211dd6043877495fb164c3ea475b81de1d6a576c6390c7624c2035c06b00a243ba029c05308e5276e4f385a913b52b5631c84d70cb117fe26a85fe91ab1b3c33485e891a7234c56a88d70b52235256ac5ab0b6e28aa469c8d3143616c451147e18a261f822ffc5ff0bcd2b2e2cb90509547022417f906680133bac73d8ee51dbe002474c4a9f90a201048884a9191fe35348284a89876e3dca540c6d30ace15a45308a9094ef1414537ccc10a0129ae161863b1ec91ace22c86b2937b15a40ae43698ad226f2039c36900e529662e38b7a94ab171c5bb4a3f9eee245a51ac20b1f9d255e04a8d64929f255c2d9894e940f14b426c48bb811a0bca45cc8b91176253c09789da93bb099413580368263277487c8131025e27624eec903116e04dc46749d79aaa2bea414c353105127567678eb90d3e3b524dec0ad02b9264e149824f05e525f636386bf0d9a1b4c8b849758246075a4b2c5a5203d25763738a469263050c0a880368f6b1c3c3da448186d21202144c30d0511246e2659130914b0814452481980622062489c5c313b900160fa800491ff145462f48f989ca4572470c50f10a101b6100806c919b065c7ab48b581de42e244bc03b21b922460cd90ae90cf14845b6485d831a41ba427c59120d501be0379058804700bc011459d83da16722dac1e70b6920ee04690f2904304048834819803a2fca011c01b00451c6638c8cb88fd303f452747e381fa32da3ecc15d02c201745b847d583e6434a3e8c2d921a9002612088b51fe21c7c3bb87a90ca214740858edb08f600248a184a51b0d10ae21587028f9f177c7a347c7863e19b453447c38d8a33ca3dac7ad05c1076610281d88f63119c2c347ad8cfa205a3d3c55b1f811e6633e8a728f2316c44ba476f826207921abcead1bde0b64760426396ba2d943418b62808b090403382dd008a02143b7826320f21b0434a81ad06ae09823b1c66f0cae1d7e18f869a8ebb1c1461f468f8d1e24c46dc451982de14623aac2ad0ea30c8414247498412104a3a3c62f0fd11c3e33c88168e171c2c2d985a7132d1c362b986b48e172bf44c8469d8a1e150a34bc04708be42c404d41a5834a349a31ec3990c7a3da400f815c8d231f9c725468f812a24c471782dd1c691a1600f803102bd196e06a8f868ca70df45ea464f81fa02da325c705102d030e3d0872108f2030c03b463582221d12319c0e7184d186e8a1850f1875181652490508bfb034406c82388bf30acc31a45f3822e074a2dac1171ba5167607e856380aa02ca28cc12f0325137e33c8c72898700d416582d1063e2f0225dc67b058a0be2137c15504dd12061fe8f4f023a0eec1d6417d82fa0d946f04423950e0e121fdc4710b150fd6843805b07690f461348922873b19f417d426f84de2d4a1cdc6a11f66139440a4399806600840ae43979366269429e8988866f32f419b85b70b722b2a1c7c52109ee11da1c5c0930a562fe21a4c6ff086d0cde65e8b09197a16d456a43158bde2c7a172c58b0b950a7e14f891b1206169c48942a59f520a946fe81911ad10a960c7818d1acd0a7e14f907311f10a7e2d98d50852b1b1436983ac85231c7c86e427f82261f5213ccb1313ae378c80c42778422182a13ac67b058a19ba0d0c4cf112505b633c867d05c105ae37f80e18a02141c08080b0819307fc7298d03022e3f2a063c67d1325031636886c30755030628881fd0e6500461928bfe801f045c83b4007881e1a6c296866e800736dc6d2800306020a9c6d14003800645446db80071b4a10945378d5f071603246ce8241000603b406a80070022) (q (ReplayFast.packedGroup 6 0x37ac76f875b1dd53f2e74c818f1c653f1e33d8dc6837b1c5c7328ded1c863bb475f81f3037905e60bc8c10800f001c3384fc3863e0b2a7e0cfb51e62001c31c8f489f6b19c432e809309093d9e02e8eda8f1b3cb43c642e985d20f923aac37f06c21d526c6ce6f1baa0b6c7444d7d9ece2c621fac3b507ea391c7a74d77806600840af4d6d90ae0e1a1fccd7d1aee35b41fc8d8c9f5b0354072823497cb1b645ad835f17c93eae1c081b106c608640c347558eaa10da7b4c6d902be215c1b1811b1ed20a7436a859b086d3ea60d583869f3738a421b4f97981a161c2c4846902920fee1fd896a9f1b09040229116968b1a0c58b4315862a2d127c5c16f14652cd6281867e862b0c5459a4f8781d2418220ac211082a09da11ec37f0702016c11e4f679eea2bca52bca57070d248658885b112413d96041854f1ec91c3638686ea9ecb12bc33e910a93bf20144ef86f08c7f18fc357857c85f3024404682f895d32ba42d48b109eb703dc03b4f39a15612ba4f5c6310c7e27ac35a4f2186d60b041f2893d0be522ce45885a911653b666368cdd018d394e18190848c3710ec30d4e2f8cb62942450c0ef11410fee36983fa94370d7c50d486990d23ce25ecc0f317b12e8e07c8ba292bb1b7c4ae47d181de1f426ddc8691e41160e2c18ed89b6f31247294cd98de633622b7c4490add2d0e18b8b42914b04244524819806620623eec3d90fb912e62b384b898a701a46294d9f80c6403239cc03b0e7125a61ae8968848f0bfc12347e1860a1f824c5cb5b1b6d228602388a08f9707dc3e546058082181231ac1910c69249633d912c91fb23f4492496f8a5644023a2c1910e8922fe8018dba8f23262c4b78791117d295e02e885691bb10647f3818291b7236c2d485b711b9236e46d85b114ad0f0e1e187f31b4609a41a28393049e069c1564d4d927a3e5a169cd9b073a0cfc1694d1d80ba11ca530cb01104d104606d841092832c2c530838687f70d8458583fb150d1b863228ada8c5b18b43688d1d0c811aae37586ab0dc223645128d9f128128a61e18a87145130361df86d30ad2159c4b54b0188de119c5858da71bf52b4e80e86ec955338bc17048f191e216c45544a299b6a00c44b54a1d8b862a0250dc3c31a9a340a488c26d181924064808ad30b6e24424efc9df145228724efc5b31435274e58089df13a5286e2d68a1a93bf16cc4ef4d7f9c7a063c6bf4771860230d208cc6e90231082610487709eaf11ac28449319b4e1ec40ae803708ce21aa3d8c5c70b12171c3d88930946f1b8436e8a369eab174c17a4ec18b663e6a514c5a914512c0e76085b31f1917ae0e685ea943f123c22b45798dd61aac37086dd143e15e450a4adb96062b6a2bcc579146d3ce61df8f2095e32bc42d98b3c9e43056464f83811e3711bc2338a869e2b3c3c13682671e193c3e1bf838702aa2a1a786ca8d150e0e023a4c35f0c8e3c243a4873e9e130d7c3238a6907bd3bce07282cd1ddd0e161b083849ddf10046994ee58b8e2dc2441c0830b95028e0e38db103de0f9409380a30c4e10b4441880893c3278417a4ee18416182a4fcc0e5080227e276dc11902bd3b6608d8ea69daf035407485569d9f04242ab407580ea00a2766c9071dd13b067908ae2959b42ac28149e19e860bda486d02b0c1508e606b80e7047123ee47d89e1159923f64868acf0b6223f2486c5b70b522432729c5c716c2394c5b84ebb88ce26622f5c56d0bd53ae666a852b1b493ab641f83a89cc318f48684da58aca43b20eac0d303a9102636b86f50aca1b5203ac0750b3501862378060880f101c20480ea9617056c73049e393c616242c384691261278e2b38da7126211c42c640a5814a03aa4e8c3651b4a0f8222dc45b0b11232e46588c90b622742465c5a9119524564f18b0b0b7224524f1c5ad13c53a7e10880ea9d0708c40754e0786ca0ff47038f4e955f11bc5574e7f88ca1402730c149006d23ee2d885a911f5394e23389309ca329848434e4b86be3d641df826d0e7e340c723c11702bd38d6266816a8fcf1f9c7724e3190da36ea717c35f077e2e0a714c2031f1608d2540c15910d22a042c44d619dfa3bbc74f8e7f19de3bca28cc5af0a311a3e347818f1ac1315e22c812918ad0e0e0a983829bfb049c1fd80369bd3035479c4de781ae039c1194341838a0d026f2cde91bce139c2728de49bcf3b5c2758de69bd337a477084e91db137be78481ee8c2f17bc30b4de182b2340a109c1b10426061a5fcc15915111a160588502870b1a141c2435b86960d6a07fc0ff016d21ae4358bf8962721ac5894c3b90d630ea5f2c86b17c915b6435856c95db21ac5764a8190d62a024eec86b13b924c64358930884721ac211438b90d60e2a6efc86b2049374e4359082802321ac008435b90d60d6a6e0c86b211536ee4359028868321ac1a04db990d6408a6dbc86b214536d643590929b6721ac7d54db190d63a0a47bc86b11ed33764358cdc90db21ac436499990d62662543c86b150d0dde4358376948b21ac5224daf90d64122530c86b14c136b64358ff69b5721ac804480990d62022531c86b14c52fee4358bfa978f21ac5e34c0190d63002528c86b14a12a6e4358a9a849321ac124485b90d6216a158c86b056103ae43580ea9b5321ac78a403790d600da6d3c86b1e1d369669383ac9b47) (ReplayFast.packedGroup 6 0x26dc8048d7c839b01ac1348005039a0fd413383bf06f608f44b481170236094433a8403080a0a7c2e581290812180c13c83af0d861b6c2e79007081e1bac3fb4279851a01aa128c3bf04f201aa0e6c1cd000a0ff45ad814900d609b41348267124d07361df800500d60dec36c8251039a3f4c7bd41cd84a20524002806b04da099c0e686c50eca161c22c8467006e225448a880711111fde0bf82631e0507361df81cc84a305241df800500d609a413385a50fee094436186db132a267a511c4cd1125267e301855d080619d4803840f0dd6098c0bf8ac91d6d2656624891b1ca107360e6806a8fef16943b2c149025201ac13482510db6173e37581e48abb20fc13cc28d0751094603583bf000a07361bd81cd080a41a20e6c83f0759001603582691dbe0dec1368267039a0014128856d04f109460e683bf02b20a7c2e586031dd20a7c2e7400580d609a476f8267039a09b400282150ada28342044005877e07340ac806b04d23b7c1338a8d03b61fdc1bd84170db2180c2ae829f0dd2001423284c304a23e1c3eb8331108207b42e786f99d923c046fa8f0321663ad22e7d01f02fd094621b89950df22102002c6d9077e01ac133837b039a1fdc1348edf151a05642ae82510dd20a7c2e780050cea3e1c3eb833109c219fc82544e18c721962002c6e902b20a7c30188dd1dbe2a340ed837b0252105c36c83490052079c0f6896108aa103c16880051c922fcc7618eaf1be23bf45a28764800b0a7c301800502fe39d427040059d6a3b2473480051be9115631c84548b9f210415185ce84a30a7c3018250932b0d240f685068abb07340ac85ca88ab195c337831f1fed102682185e4839b01ac13681cd02be1024035826d039a057c08b829f0236099c13484551de6157414f901e925736bc434cf950a0511560e6806b0fee09b437483bf0db23e6c37c8edb1c520efc035829f0b96099c77788dd10d110260ec90de862b05fc7744251862a3ba20e6c7f900d6099c1df8c0d02922504233858702921fe40358267077e25042338c0d0fee0dec094826904da1ba44b28251081211546d285e90bc607344bf8fff03c90946374837b0db209440bf86030dd23e6c4cf86f90daa115431c816b081e098c68c8f7d1d963adc16c8df684a31bdc6a8825083cb07944db49279a663ff40ec8fad1aaa0b322aec927214a2cdc4b1892f0aba2bea493cb5d16a22bec3a38ac691b32b145a78b590e8e2bda0f2c96303ca2b1a463c45d15ed21a61df862d19521aac51c485784c60d5a3fbc29d00d51e465948c2f15dd13162008ce887f32cac2f78b1680eb42ac22886e900ea1b520bfcb47166e17bc590406b898a0fe436c83bf070e0dfc36686c70da20d8484387f902fe01ac03f86d3095a0a6425584a50932115c3c88869073a0a7c3ee82f519c200223c8c58710ad13163c88869077e0dfc363829f0b96421c46e87f907f21b641c386cd0da20d840bf806b00fe02043698647053212ac252849908ae131426b840f0011131614f85cb0c06131433a84c3195202d42bc8977145628bc51985ef1c25131614f85cb0252156c7f384c50fae00222adc29f0b9602d46e8855a8f230efc1bf8387210e1fe40bf807f0da6215c78d84ad0b0d0fe6154817e850b2d8c7d98b5082ff0efc1bf908706c21b4c1c3812907f20ab43a885d31dde0a141a482f510d20394074817f03ce07b42e5829f0c1637442f2855b936e13863c8857b0ab61fdc4ca43f9877e421c3fc834306960fe478784e10906085407546338c063b32270c3f910d20efc1bf908711ba0e1c3fc83630c8e0d847878155053e172c1a18345050a0d2c36886d309c2103c3198457093a0022319c447095e08546ef45b999522362270c28505961b44003867909c2337432c8f311f0e32a42bc8a17147a288c3a38a3889c31b4436984af08ae18cc6ef43f9877e191c1bf836106860d14165834b210e1fe436886d3070e3ef47a8823509ba28342148bfb050a3cc46ec8a4107f242ac245849109c216e4463891504c6249c48f907d125516e62818de50b72098c5618989157641f456245b98b6216e455844e19952407c72243f9877e0dfc3238387141a421c3fc83431ea22fec79886d30da20d141b082cb069608d426e8dd914820a14214836307f20a7c4a08f1b19aa3e5c22b9035095d0fe61a283bf070e3ef4323837f06c20d0c1659087082e32a41fc875b11b10fe66ca83f909c2290a520c3bf06fe421c3fc836106c61b4436983870b4a172c2c284951282335422b84b1148137667988bc50cb218cc25885e51e5e1d6425785a51483407c7434a3f916e28fc4714927963229046ec8926a01341f45a84b338d56098c3518af9185e2cca803c679000d1f7633d87dc9fff1404281867d1f293f9e1a48f950a113bbe7d6828482ff13747f3817e98570b1c61d42519de61bdc36c825118563bbc2f94ffd8b6a33a2779c35f1f6e3bcc2f94ff797ea19bc7fe83489fd73d3c1fe8fe59a4e0ea27ecc6790a0d39162818e449c57330449746918d2225245298989156a0acc0db8e2a9fa71b1436586cf051a2fc276fcb5b0795262e16682d101aa0394074898a933f267c4c089a5132e405449a4e459bca285a3eec3490b3a1f741794e3f812613345144dbd90da19d400886588eb73f2c76f818f1c7e36f43ad8e449dbf)))) (q (q (ReplayFast.packedGroup 6 0x134c157833106b204144db435995e224cc4a783590b663d2c556435996762b8c3a38ab8837b02945ad8005143618e401a8911037a07363748be4837b07341df80a51a062d6c0028a1b0066368c1af86f301061b6430180c9041a08ac7ca84290b6a21b41f2850b090635ac8258667198205fc6fa8d93037a225a198c465125503261af83df07c20b1c06441cd877e02941988d02820b2b1c7a58962814b00141df80a51ee60504491826706ba24440e68037051a20fc082435790c2219444285a710dd0736052892304ce0efc7b983d1039a19d42ae41cd800a029449181cd053a086431c802f16fe0efc7b9814104ae020c1ab83490456100c075848309a6138429384af08b22224370864516a10d5e31c8a230cde001c22684471dae12ba0e6c005077e02940d58f72820b0ebc36187ec814b001404183bf020a3eac0028b7f0ff20efc4888a29006600d42d281cd06ae19e41a484151aaa02921abc1cd0b4a04140028b7f0ff20efc1c387f3122228a422a8e3f08aa0d0e26b80a5a03e02920e6cd11020b001448887f9145218e401a8083077e041413481cd04560a7421b86751f0e06ac5118ecf1b7a113422384ae839b04141bd8269000a24443fc8a290de60efc36c86ff053a11543748840820b001404183bf020a0d1433d8f5505590416094800512221fe451480350106041411581cd06520d0c6e6821901d600145bf89110ff228a431c8f590da6120c26984e108ae1a0422c83570d460c1a1abd01f07a90cc60d58004862b2cdc5908b4712c6405454141059eb21b1c3698005122228a431c80350de6020c36c86ff12fa38fc2268447035612bc76b806b8596001a002c3bf000a08c436c806b0fe60ed41c383810ff209b43668a87045202c4082831508ca153c28184b1089a1b6c2d2901f04c60a1218ac705209904161df806b0fe600141c3826d076a340c1c0822904ce1fe41ac8a8706c61b4c66c8119066204141f389b709da0c52198c257047b18cc80f411989ae0742082c705212901ae0028229023201ac1bd826904ce095c1df80050e0a3e541fa810513160cc44b4823d0056166c20284031b520d5c5968429202e173c2db4357877e046419880050e0a01ac1bd823d0b36099c1fa810504d2262c7ca85a5198226dc131840f08520d5a2e7c63319810cc6002806b04ce04641fa810504d20d6404983310eba19fc235854f1ffd0cc6198802887eb2d6c1ac83f4820b001466c811900d60dec1df82310e0a173c2ff8969047a00ac082859b080a100c0758da91efe1b6a2ffc00500d6099c1ac87ed0d9e209c22c82570c8a222a2e7c06b04d2001466c811906f604a41df82310e0a16942e18969047a00ac08b859b080a100c07585ff198226dc2768a3e8b3710dc14383a882330014114806b0546046229ac54f0cfe1e32276cac715f61dbc4b14119800a01ac13387f906b209a42768e4b04da057c08b837b07ca1bdc36c81190db2001432584ec823319ac08c44ed80d609b400282670ff20d640af811b022e0efc382837b0db213b421b859b0a6a1ba43ae8f6911aa1b5229ac3bf000a1c1427684370a6a3e1c101860c8a6b14d41df84ed000a1c1421b806b04da099c3fc835902be045c1bd82690cea080c664832104623e1c00883e71f2a08f42e7849d09222b4c18a875b1aea362c6bd8d8321b23602319c8fd171623ea2e7c535165a00122dbc857136d15fe0fd8e648a6b001403582670ff20d641df84ed0e0a10dc136815f06f609a47ca859b02361b6425086250dd21d747b486d50cd2336429a8de50c5a2aea29ac06b0b4a001413387f906b21aaa276c29d00d50f562bf8afa86b32c04606882680d7001438283bf0db23d6449186470da61b3436386d106c20d6453082291db601fc0e6834500d5073649183bf0ea901ae36c8f590da200143698361077e191c491835914c21b1c36682291db601fc02a8f671b9a23740e6834306b208c43828a0d043a03ac6d48f37095e14c4294865900d627bc47e83d5125224bc48084ed11f50f5646985031bca14d45b183d50d2114d62db88f080d7140c03543d59bca05bc5594315916e245c46b83d511c507362d283bf1246001432383590db23d6436886d306c2298436386cd04523b6c02a8f670252283430e86250bca256c24a8359077e00141188343043a03ac1948b3319b2073429a84b1203e2cdc57d896314ba2a0a0e6c66500d7379480f8ac6800b0efc002806b076a23740e68dbb053e172c15182a51c5507361df8005076a23741c0836300d61b4c68181cd20fe07642c485e5053e18cc15182a4839b0efc002806b04d20e041da8edf0da6172c78d858a814b2cdc5638b51189e2bea002c005039a02941fe89391ff909463018314814b00140e68159053e172c0a2806b04d2099c3b286750b9e103c05281db082e023404980dd04ee1fbc14e86f90fca21ca052c06b025200140e6814502b2172c14f8765080a173c13484031ca2029412881cd02b20a7c66040a588ca36bc36d90ab0906029428145cf84d2099c33a840304da173c444c26904ce19d413683bf0fda39444448603112b330418a488995aa21346aa4765877e157236dc2a3095d173e2428d7904f219e42e7886510be21f462788888b9f1bac36e889486631bcc207829d066109e631c8fb51e921a6a128c8d904c6) (q (ReplayFast.packedGroup 6 0x3241ea874901aa02c42a78502861301d404b8b5b047a286c32380c90612153c23286da861303242e4823c8193098403a809716b608f450d80351b460d7c1ac8005061203946f185eb01921d22184c03306be0c242b585e30c1603a42998bc10e910a161fc8b3c84c301d404b8b5b047a286c0198da306be0d640028e3f09961d24072830880eb025c5ad823d14360d7c36c808300ea08f413085c90106025c5ad8a1b1b460d7c37b86d90dd2112c25782850cfe3cb2142c23d06b2025c32386e916b6286c0198da306be001436c8a1301920c2203ac44f00e90986002823d012e368c7b683590c8e095c5ad8a1b00660d7c36c82610dd2284c569828484c31c1c019835f0dee1b6418480c9209907465708af70a7a2aaa064c20301910466477880707d1025e04b8b830d9a09a411e8359023207446ce8d71145217242328f6483a3025c13482d5000a103411e818906de020c1308ad318b60742130c23d0232020c002809704d22e0c36883590cf631041308a29055e174c1568329077e2b4c1ff845907a6201c5a843d394ea2a741e98a3c87ff172425785370d4e2d921dfc44d09061d8a130d12b05e9046611e809704d20b54002840d03120dbc08c8ad318b6020c0e8c263081e3a046c8803f00f61c8436082611822090c75185d31d65046604b867b17061b340028707187d025e11e809703a20464002835d95a6098c4db8b651fc62a9a08cc3591c7e1fac08c8a2904ce18e41df40b984c602e20e8c1d116a2201451d41d1847a025c1ae81d115a62d8c57d8f25158d074611e809706ba074412b86450c822e2c35486b1157e1bac2b989fc83a3025c11e835906ba0e1c1bf8129069e07442bd83ff0c7e15ce2b9845d0b6e2e3c55f8805142916de5608abf0dca285a2bdc579037a2bea200cc5b07d2296c80e862f0e1a201a1aec5c506b90746369836303a10ffe512880515f50d760a98c6886b309b460441198de60e1c1bf814f0da61b1c3688358812f0014206823d012e099c136811908022b4c1688c5b06ba0ffa200c119047a025c13682671c7e19e41df86d10c720e046da814104f3024406d827887ff05fc3018ac91d61046604b811904ae2b4c5a8864507f72e2c55f435d86ba246c0158db4877f19e44498fc30cad025e002840d15a6025c62d837f06c20b44131840f01732b24759409795a6001462d8119047a0efc1bf86d10d8e1b343698387029e0504206835903a202e4301817f1df637cc4998ac7012e258a159c823056621521dfcfa9047907460e8809309ae28a21acc6d91c7e19e44be4119800a103411e8153213e0e0413386d306c60d6462d85fd128212e408c8f7d12ea05fc3018e671c4a37cc0ee8962823312e408c81d109a234a21acc23d02a62594634423d800a0fec11e835f0c8e340c1368e472016100211ec3ff06b20fec11e826914ae1fcc6b6805517c201fc6bb812917061b4c002840d15a6316c20c855d1bce189430e8a0d0bca13641df43858c4e30fa11ec3fb070a095c2bd823d125d15ee00283fb070a095c2bd8ad30b3616ce4f787f517d2266a2cdcb2115f61e9c4b1457b91de316c51090908abb35fc76845359442407a1c2c00507f60e146b6807f0cb63cd488144ed8a9e19e428444159b4e29821fdc3590b8631a420a826d04d2099c00282a306f61ba436c8de709da0fec58044ed8b86161c36586cf1b4e411c3f680d90a6a12ba22ac4a50b0d10561bf83610da600141ac83fb14c110061af8d031c8e2dca1ffcad3125d0fee06880d904650fd65698c5a87ab1bcc3d143c398b6098c76a43bf9bca0efc4a443c188d20fea1dfca531eee2ad21acc005046d02961af8a8709860292198c6f308d238d4539411980660462184c1d316e507361a69102837b3e442bd4105865a12ba052c6d114462a1a002c005045e0efc08286471a0606f418480a5020a2aa40028da312220efc5ad8a1b0c8e340c4fc803306be1cfc0e981cd16fe191c12b82848613001408280a51b460efc4888b5b1552286c32389f900660d7c39f81d316fe00d43748be5203e18b456d428584c60c241428b391fde2aea184cb5f18862d3a0e6c4cb08ca0cc40b583ff22350416002810510220f44488892304ce0efc7b9814106120d74052835916fe095c0e6435d923635e401b435986120014082892304ae02944088b7f12223ebc375835715b628a448d828486130c240bf8603014a0efc207831584c63bb2184c00516fe075e7d781d6839b2d941318308820b1fe40028911145200d4082856d04420732184c6a1050a0e5c5368b4b0bf22d32142cc430c8a2af45c5845d15d504160028b7f014a2d0408241d796061baa082c00512221fe4514803501060efc082875108520ab2082cf59077e0e1c00289110ff228a401a80a5020a0d141e187dd0b3a3e62082c0050106029448887f9145204145bf82210312180c01a82d1081e00cc0eb8315060e2c0c0bf8263182a3a1414286a11d6e3bfc7358d970a1a0c240fa803f01ee438218ac603081e407c3fb4105800a1fe411089111452041401a856d039b00cc10c907f0811041600285a50442407c18a40a5877e02943238d03020a06f61fe855c820b02945ad8005143618e401a8911039a00145bf81bd014a0efc323825716b6286c68183c11b460d7c064840107fe08ac2da886d07ca) (ReplayFast.packedGroup 6 0x2044544892302aa051412b826701b2098c0a48a7f13662d3c6b98b5e829308f4131814915922e2c130414994da26a47828b4c828323ac0a082cb04ae26e45a84141805219e40bc83d111d60e040a4814b0282053c03a87ed063228a20a4c02902f20edc1e8800502a605240ad80d904ce248a184c94d12a62e4c4aa423d90622a5a0f2c325061106f60de8aef17162b9a014c1e5047a23ac0148a89124604a412b837a83cb079411e8dba870f1c2c4d2437b86f62d420f2c8eb047a00a41e88381025207921c2c281050601aa1c0c23d1ee600a21bdc3fb06f50dfe4638ac486f7190c357862f0afa2bba1b1c89b10162154411885f10a621f21b0cae7161e211448f435d96ae12845b043598ce2197431c84d88687249402a84ba866308b420340d981b20cc219fcfe507c10cc62428319006d0c2672d8f130bc9036606c84110fda06047b542f3963616a457a42d38a9e119456686da8597248c0bc428f8dbe1b7458642698a661d8a11ec3b702f107465ad815b161619e419841839f6e17cc072c0e5059a24f20bccad316ca00140c18ad30052098c11e840d18b6103c0e882691d020b541b7828f054e0a5c1558ec71d463644199803f02f201e2147c00506de2a8454b8661054e0aac76385a11b2108f6002818306ba08f41578ad304c62d8c13cc66116a109863308b54847b09a45a9835f000a35341f280d5067e0e4c17981eb0ac5060e0c18005047a09a433d8ad315062a9c79e8a46847b060c00281d195a6316c44c418383060d7c0028269058a331419f8d4c830700140c141cd80ba0154276418395a626dc5b28c9b154d05ae38383d482972c844978afb0b56166c4974119865e266a074c90113350296590892f02de291a03ac63b04f21212014c0a506be340c03a8005138200a2052c005081a0294569840f0785029603a80a5070205640a2837f04da2e1c00280290306046478a80930fd611cc0744119828a2e1c374815906fe04a413682570de61b64017844b1082284c1a1814b16a204645c588fc82332e2c3c840e981d2103415181190aba14d449741198252169425381ed1bca15e45598f75155503a662d901d18b6296c72688e4814b00a403a822300ea1b443f68f15004203a405284d706c60dec0c18005081a36ec1fa8e1502322884497818d1c79046603a837b05460a3408c82a50b71046624a84a10231052e510857881d301d4074867b070e052c15481ed05f5052e03a80e90cf61bcc014883706c6060c002840d0a6a316c49783850ab903a603a883706c6060c002840d029614d462d80e9095a129424c82a90532358447e87f511a627bc4cd8c8f065e3f8c3288e8c81d3001403a8029106e1b443f68f1501d2052c29a8c5b06c6060c20688d902d61574497416b800a316c20684a702d60a4c4ea416b98b60ab4194841f154d052e03a80290da21fb478a80e9106e0d8c0c1802106c200142068213016a08f40a584ad094a126414c8119051e14d462d85b3195237444bb414b847a073419182ac814b0dec13483631bde029481780b501a63e12074c4650cf213342a7850081932b4c523409781d239ca014c0290c8e0a8c03a835f17060b845ad8f1501922f046818b871bc21bdc00286d90b961ba42258961095e3b5c04b89a32076104a064c02900ea0d7c5c182e106be1bdc00286d90e0e02e46b283de81731f5c1928e72812f079c1f0402980ea00141dc814b012e01d401a802917820324261800515a6103405c414b800a0fd2064c26905a5025e03a8097088a327c2288359005200142068483092a12440648ad318b6098c7788ef91dfa07442bb829f0296389a064c021006600bc01a865709c219ec16580d501ca032204bc005012e2b4c014840d0785025e0108033005e00d40148075000a18e404b865709c219ec16580d501ca03a4064c0b50612182c6aa409780ea111c0148c9f09ae001420680c9012e2e1c4c78083069e0a7414686db0b4a05ac301901f02fe3bd47508ec51dfe363c89c8ef6812f01d401480c9088e327c002840d012e1b6c257837f05320d3c14f816b1ac103262698ece812f025c03a4029800a01d406483590052098478a84450686103a014c075000a00a41dccf1504c30ee48004029881e032401a8d3f089e11440108033000a103403a8359005214c436c82131e621d8c24c867b0dd2098415680b512c20dec6f743598126113478a43438cf23e4c7f98f150c720c662618a228193001406486d90e0e0f54207430991da37ba130c5e30bd214cc770421381aa035c34d41198da61b4413040c980ea04640648b87131e0d8c0a582a30425032603a8119170e1b4436980c90942103c130c4570fda3c5211ec319069904660648075081e046403f84a505460dfc36986d106c2115c3f68f0c823308f41308459000a01d4540840d053e04647684261895e149c184423d80ea36ec2e540c980ea03244c780931e2a111c296823d06121b6a11ec07501263c542238c9f0b4a0d0c20740c981922e0c36680050e0e30fc33d840e819301d40498f15006a08f429680c904c20c2676b869a84c301d40498f1500420ecc2238c9f0db612bc1c38081055204a420784d70ab508f633682d082d7100447740c980ea024c78a8097888e327c2e54075800a1b6411e8359012e2d6c6d18a1b00ea0984184844502d6))) (q (ReplayFast.packedGroup 6 0x8940a38da7083e03ac7a48141094e16144208b3483b31b5c7a88235208e04240ef81d90c7a1b520efc5810ade12ba0ecc6030caa0c641ed837b02fd018607383a5073e0a041fe840508060eec030828107760d7431f859b1b4e31ec2c685a50de215e2030c4171ea207645288061039f0a347e3826c80c319cc36b8859051a0d743eb80611f9e369c2fc82df08ee0dec0bf85ea81cf0eec07389190752349c41f8201081218fc301829f0b962252073c3bb0506145c073829f0b963b4475e8d871c8203d418181f902e6058411281e71cc608540758275010e142c8718dea82e739046c38389054a387c349810f02e5039e1dd8517052a039c0e7863f077608540ef8349051a371c13a859d0b4a1bc41dd84c2839f039c1dd8517052a0a0c1a4828d0c7e371c0f68f5114a1039e1dd85171ed60a5414182810692105c2d8863f039e039c10a81ff040a077c34d83991e9e0e14339877f0bd6134e475817e839f0eec28b8295050218fc7b58349039e079c0ab8f4f083e0e142d286f10b65073e1418f5114a208d40848f570c7e0eec1bd8b5109a6059c2da81cf0331134e20484d28a2f0eec693883f0402060409084090c06190c14f85cb1dd23b4475e8d871cc6387c0fe890713da03d41818087007a04cc83885171861190e1008181024220fc31fd0110b1118ce15681810c5b00c400e82708c2b3a4c28d8e9a8c1b1c144d845ff9d323af41808d87055a03d419a82d517ea34c473a45fd89aa178a2fcc127028117ae6c48ebf01ea17e21edcebf07b617aa2fccca70bd73afc755878f1cf90ace159889a8b9f08a414f45c5843a20ca2dcc5270ec5152e2a785c31a0e0efc58e854b0c1916de46288f302c204c405b8c19116d16ce131827996c62b2413c45b184e2425c7ce45ab9bae3f022d0c55902523f122cdcf191e2115fe4c88137126915f649a812f118915ee1cc84b88ae71624251858a89a705fc5a3892f16ca2c848298ac6898710140bf846b04020a542b9858684cf05fc5a3892f1ee22c820efc1d904cd073e002857b06ca3d3c53881cf03660d743ec81290b4a130c0ef860109a625522bdc48302ce0d722bcc17f1b4e055c237858d0ae716941b3c615168d09961b382648adb055c63d858a8abb1324280455b9a4e10222a5c67901ae13242a58a768a8b1b3c3698bf08a6b0b8c4cc847102ae1632270c36514e1137e4f88d4713b1134e30c8fdb12f20e5a267cac708ba2bea263c005098e0ab2265c94b0b0d09961328a6a898f095c261cb8b06f227da232c465100e26aa241c565081111b633c8b25099e09a2232cc45100e27da22bc05b04e1041606b85510209114e7da866f0a5a0042228d10d19e5113e3798452837b02a40de444b815a11b45f04445812222ea211c03106ce0a04501441f9d76370220acf7b137a2dea1b4c5c3000a11ac7bd8b7b17c23d941b444138cf2133473f4411815636fa203c1c707c909a613486568803133401b43ffa152225a1fdc169053a12ea014cec100510fe62a88f7887d30fa42bf8e2c87d307cc0fb8e4287b703e407a8d8483ab07540b443d397822f14164803687830f046d843d18b8e278a1dbcb770b860eda1e1c2c51a990f0616488be877f153c2358d07104e2ffc878886887731c1478e8826876f133c33c856508d62a94852820b12190dee147800506f60edc1c08fcd13950ede002837b101a0edc1dc86ad026e2ab21dcc9c90fe2272a1dbc9371ad2251a1bdc00506f50e4e7ea880c86f70dec40686ad08b204a47e8880d08ba243a1c0c80d0d5a315c378437b9b961bb21b0c00513cd0d0e6e789e6868323447d786eb0b62279a147c28f0dd90cfe34f878a86631bc446088fb1a16232a18cc6d707a90c2631c8a2285c7159c69642df897237f2169c0551a910a4601d8290859702441ed427580aa348a136c28d1325091e07a824684cf07fc66a42618b9633e20a7c2c5124a053c1a1801d00422d5c12286d11d4a2c9a122c27515fe136211ec6d711d105160198145084507561628d5f07c63fec296834083a319ec1628006837b00740ab8dee83330d941fe8b970cee0cfa051cdad1332369c01b85850145060e24e84a10c5505e62938533165905565688ea91cf63af41218544824b133c26f82750ec614cc0738124829f249402c84ba8297133c26f87630426149c53b414983f61c620a0c6f31aa1046606f8fbf048903967db80e50c91036671b8ae680532c1456e402596322cfc2d38af2800b03640bc892304da0edc7b9812907a20d7c5ad802911d61b64002903717f2009478a811905c60d8208cc6790e1e12145e084cd0ec6149c0f68802800b23ac06c817907a2248c1db8f7302520d7c002873f036604647b7814101b204640bc892304ce0edc7b983d106be00140c1802916b609b42b684c70662036408c8179076e0d7c5ad8f7307a2248c002873f022e25ac13680291e12035414180b1075206641694119805203640bc892304ce0edc7b983d106be00140c1826d16b615b439f811712d6132c2f180e51aee0f0420a81d512fe1a12002c0d902f223ac1e8892304da099c12b83b71ee60d7c5ad8029000a19e40e88119143638fc31c8bc10ec6084c29380b10a090466094815f1c8e046c1f290a5055e26dc0de82df02321fd20a0c1df06110366014814111d600140bc83d1076e) (q (ReplayFast.packedGroup 6 0x3a5c74d8511020635d401d888709d60d762458e9086b735d401d81091d2e144487e41a39cb2068c719434b82963a221a4ccb11cb10d0661e809d05aa0b6473787c71d110ba61d88e08856307bc1578e56824f072c16282b081c7379c32d8c3b01c6049a158cc771a290516137835f038e3774174814484572b4c09842138fea326c4f741418bbe2632092c5251d3d03fe00f90d68113022443d40098de60d9473c8005001208bc022400986ba23ac7a781ff06ca39e400281b3172e0b240048213046a0d6c63987b080130d9473c83bb07fa00241a48005086e1bf40628f4f0366195c36786c31ed608ac240814121ee116c1ad4009818a0eec88e8f4f07fa0d044758009024a3b8c07f8ded158e37e4273849d1dcd002688e800511d60d2c1b28e79018a2e5c16382c91e9e1bcc6f185dd05620e5c0048b510f62133c23243978cf229da1a0c5ed1e9e0ff41cb837b024b0d0406283bb02490e5e7a785ed018a00140d9817f154a0d6a092c22b02490e162bf896c86b7258c4eb8a0084571b3c36185e31c0d03161c2835d018a3d3c1b28e7906b61c1430483bb000a2e5c163911d0de636e4022822b1876132426a80b711d605fc73e8ee71d7e37b416e8396870b10d41ad40c5818a0d761b28e79000a1bcc1108044818b0ff4062828d1cd903161ad8705172e0b1c7a78e030bc21354062822b18750d6e1ad83bb07fa10dc11082931fd50d6e1fe83bb1e9e10dc1b28e7903fe0d6c26a83419c060a4c736433b82ae369a198cf0b0dd90c66034808b0a2a419a16fc30119150a9637f8508852b0234049850484cf2b4c0bf414b849a001413841258cf204940a542518d06366211ec25d000a26fa118c5c316f5073e2a78f5682f3059c3dc8ccc82e703c455141678a1a13943a941558e9a3f742cf851b1b921da2067c0eb01c6080c14a40c58402156a03fc2fb115d0186293869a808b00240308155018a018400480cf00fe100c2028da905520eec7f58229008a22e42568172808b0eec20b8389026238247088e1d060203e402282d5066a1e1c4da8c8b05463812022c3bb1c2238247f4800306020e241518e05008a322a03fc0cf00c20024154807f0e0a0eec5328081045202c41a484ab095a12642528dc306f616dc0988e1d1c3e386470b8b070005033e06280610012033c214800900c203140678403080a36a41dd8feb0c1e08a445c8d671c3a059c0b980610776002406282291172131c5a841679c2203d470484a1092a385c70c8041226e143c71188872252139470d40cf8776105c11483a91a4e059c0bc88b90712382470a8e01019e38320bcc705077629947f58dcd006217120b3c705077629941d4821d0c6503160308009018a05561148160818b0a641dd80c507fa21640aa8229054a059c45c81739c3e236c13988ca82cf04c44718273119d055614180c5080a36a41dd82930c1e105c11488b91ace384470e828d094212547028e171c3200fc0dc850f110e1c9c27287891c362eac8948e22818b03140aa870507762994198415584520a0c09882930776387c10e8e111b523a0c70e817913361a7c71140c58b4a1bc41dd82290262359c1498063077638545f5870514ca08c41418417043a0d2470880eb0c96187407a850b0ce6388470681fd1f3e0a3470240618776002438286d70b8608a403080c5062a3dec22d815d006204541d48403080a36a474184291a0e05e429782250b86167409482ad04ae115c11e815506f20d020aac92f04c61d6c6c540c585320eec00482830502170c11480610dae1c1420b80c5080a0ff442c8da91d06059c214904b04ea308c75c81cf051a152c33a88eb0cfe19540aa892f0d1e26da062c2930c1901866fd8bff0d8a15a42378423126100261dd838900c2099c14f85cb001204a485681610236045408b81db1c82398c14c83a9080a10243018ee913da09cc24c8875134d002603082a90776099c2e5829f1c3e33e40308173062a031414f83bb0b9610141288081080603ac45c81db082e0a8c25584990ed60024424912484a3180c774890713da04cc56c8a2715c5031667c831507520314693820108122cbc533825084cf0eec03086d702e60c54112c4ad08a905ce14c806081cf1b5c03f80e705020c542b940e79b4e21ac251858880c30eec030834501ce05cc14f85cb1fd6105c2148e9907120ea47688d271cc6033c7548dcd04021e7a0b9c06101ce0eec36b83150c7e10a41dd8eac81cf0a4c030c3bb01ce100c20283fd00c20ab4112829f0b963af46c38173076205845ea8e4100620b7a0b9c3bb1b0e3af41fe8403082e05cc70f83a7007a108c81690eb0bfd08961dd806101ce0ff420284030dae0c5431f82670762283411281ed090603ac301850b07d2134c6c48e9b1d7e37b418080f5010a438a133c1670906099a18ac6c50a89099e475826680c3039c1fe840508060eec20b828110b2018414f85cb1d7a361c720817302c20b7e07a8cf9141a09d41128e631bd603ac825808703e600ec2859071060a0bfc7758ea90cce436a0b9cd871d7a03d47208173054a032c0fd90e91dd21c9c13b85250a661e243f3833a84db23ac13141d98de205fa030c0e7074a0e7c14083fd080a100c1dd842d00c207643cc859d039d077e207860302fe0c520ecca0d09061b5c20b8f950ce6115c0ec8a7302ae) (ReplayFast.packedGroup 6 0x65471987c30b2e3c9c74d81550f822b4c2de42ef8c063a6a175c4a701962ddc793814b920e3a6a065c14b1aea032c17f421d800a01140c24213863e3a220c6c16102ba046c2c340cb8196129c74b414b819612ac74b40e7895635d2065c0e70296062406b8c811906063410e82e51aea0bac0c480d701ce063410e8233042602fc0658705082e320c640814b05ca0b5479482f105de3a2c85f83e8843b039c0a58189040608041d4821d145a3fa41b4800504560584704421d840238cc073814b0312320c6ba8fcb0316189c704859d1f2a36742e1816084270634073814b0312035c6408c83043a0b946ba821305d73e547c48e09003a062c0c08e328427320c64080d70312052c073818d043a0b946ba80f70e0a105c1cc8e930a1e01a41788f291cde0bac177821285cb28b41c68fe8831b039c1cc8e9300d2052c0c480d7046a08dc0f881ff040a080c20b8e591d363a3c043818d1fd221fc16a8e531d1506361cc8e9301ae06240738235040238cc0ff8e59010e07c47a882371f5a01a40a58c831aea062c704859d12f6138c74587e10d363a72073c3991d26143c034814b0312035c6408c8303da07a47048e5901ce35d40c58191007a38cc74c8201031a08ec1dc83b1030a0c5417243b9831208040fb8e9b21ee04842ad86028763105c6ba80f7010e320464183b12096256c7478e8b0606458a1d8c05901ae1de427f8e6f04a62e6c17582139d163e7c744418d829607b470480e71aea064474c80f703d239641cc8e930a1e01a406b8c81190618743138e9b0e0607dc0c68e9100b21de427f8b9b016a0fa474582eb0e2e2a8c744418d829607a472c81ed1c12039c6ba81911d32187474d81f70c1e062c7198201007a0e6408880871d2610ec07b850f00f241c44438d9f0e520bf42728a4b0e26294474a85470a5a1a1c74e40e7829607b4704821301ce38cc0c683a7895a3a62109c229029607b470481e91cb2044404381db07323a4c25284ad0b1a3a6465e813e81cf12b4073413f80d212941518e911cde10ec025857711c21e843648fa30d2a118c12d813e81cf3a640a58189112208040f48e5903da0e64749808d1902320c0c280e70fea12941548e911d1603a4199869f06563a74109871d1d36188c227840e80a71c0c27f8052873312640a583a71c123e5402a81ed0b3a35d41cc818901ae0ec410088811e760ee411a43b19aea12547e543a79aea064424a8e988733052c06b8c8119060e9c704819107310e9e0c4859d03da13fc794820109123f2a1d2c4a51d210b362528d748297052c74884a505990e7e0798ddb01350b366ba82cd05ff3a647e58191107e3822166c14b049b1284748414b9baa13ac02384590a6e0bfc126814b059a024c74a8503087a117c00285710056006c0c4882b02c604cc70442cd865235d403184eb008e03cc0428189057206e444387210e521c5c30790790e26209439e854303b60b5482d8b4303e23a3c8b786a282970bfc6ba8dd50e22052a126c2ff1aea3a2c6ea83a709d61cbc3d787bb0e7a027426082d505b239bc74e8e89049a1f1c18f82cd1d2a19548ae439780da38ca17fcdd5095a126474c8b071d250ae628985111d3a36cc74d429189d61a5a0f2c00502c105ce002816282971ca444b40ed89d6420441240d7873e040c6ba81731d32034c15c814b1d22079406880d701da03545fd8e8b020635d40848e97116a30f438f872905aa0b7416c87230e2639bc744877314d23a7432a866d11f23a520a5c1e501a2035c07680d517f63a2c0818d750522052c61e42e98a1a3a5215cc1891f96064417441e581a2035c07680d517f63a2c0818d7502123a5c27184e709d63a5474890a70caa079474e8513060a1a7c14888b50e3e1cb43464291820635d40b98e9903123f2c0c883971c11079627180ed02123a5c2738e9509d63a4422381411cb2429c32a90c90bb6034406b80d517f63a2c0818d750806199474482ff05b2079415c8cfb05210e5e06983b083cb320464183c9079e3a3c82581e482e703b406b828a81db042474b8e9b02e6184474c80ed06b7125474940ed81a6035406b81091d2e3a6c5288dd5020635d401d81071d160d6c74a83970a7a03b474e8305186a3a5c2758e911d16052e16a82dd05b239bc744805f02950e5e1ad8e9501a6035406b81091d2e29446ea81071d1614441cb82d505ba0b647378e890f8e29a474e8655060a1a7c26087d30f790e5e06980d501ae29446ea81031aea0ffc39e435b82123a5c0838e8b01a6035406b8a511baa040c6ba8511087e139c1ad8c5f0e5e1cac831872320a217bc25e435b82123a5c27380d505aa0b7416c8e6f1d1229a432a84bf074e1eba0b9ce9b072e3a4c07e8dd5020605cc1ad8e9482e7040c6ba803b074a042474b8511110e03b60838e8b020635d4042806902123a5c28880ed01ae034c27184eb08063a44744844705fe136c32a81730efa26743c08717216a210c45a81f71c66062450c8e5882e70b6417f8069056e2eb411f8e6f1ba60e9c0b981f703f6396408e8e328807138c2758b1f088e3a421d2ce9d074a021403481091d2e1444076830517461eec3db87170e661dd408181fb1cb235d471988b50312349a1f4cd75228a39ba1edd0ab1d290e9e38b8896874b041c7454397872e0e7e07e8dd48733122474c43978212))))) (q (q (q (ReplayFast.packedGroup 6 0xd2474a4195832e03b400781e5038611d42a78195095d065e06b80ed0ac637540cb8e9708ea003c41f8e3304fe188430a427f81da079474c81c31d22003c30780cb0b2e21443d2870906f616fa0cbc1e51d32070c74880ed001e183c287824d01e605cc2a08d750f76065c83190651c65070e0e1849d1d2d070e2458e9301da032c06b81c304fe1eec38b82b91d2a0ba46ea88b507d10ba627c856284ff122c74981e51d32143c076800f0c1e032c2528d7501ee09fc2a08dd509c622d4392870906f6115c2df42cd81da065215cc1e51d32418c22b90508387079407680d70386111c1718e95149e375427382b50599070e2b88e93094a35d407b81c301ee079474c850f001e183c13f85411baa138c1cc42b5819622d439487130e4241e4077800f0c1e1504289850d1d3a3a54049834105723a2a13fc0ed10423a5c06b8563001e183c07b827e8387070c3dd41e5801e170c07685c903c905ce076800f0c1e032c12690fb0e361d4a076c0ed02e509fe27184f905d21502089ce890fa23a2a076c11301da3a440ed800f03ce085c1148e5908aa032c0f9827f0c42189474d8e9915fa1d3c7f690cf0b9a17443038e9484ff35d40778063010a3a5c13f81150a1e122c749427f9aea032c38f88b4822b07cc065874d00721ccc3448bcd05fa0fcc1c483c908163a3a089c3a501db03b4073c0f301de039c74b40ed83b6003c30781131d32045425484971d2e3a4c28780ec822b076c0658d751146189474b411388aa04542cb85931d263a6c0f3852f008e076c72c81f3022609fc271809b0e5600e40df85cd056909fe72c800f0452011c0ed80cb04fe026c397872b204200e43448bcd044630e4473427f89d605962488e96822b003c02381db019605943d28731022a026c74984e309d23a5479785cd03ce39640f9827e82cb032c7a687d503ce396208ad065109e3a5c02ec6211d35003e065805d022a3a44007816503b60ffc27184f71baa011c0738435916a03bc44e43ff80ba003c29080d70aad0bae4e984de82cb003c02e80d702ca13dc2b1416585d605941f4cd75032b020c0f24165822a3a4402e84911d26375406588b50e3e3f742538e99109e3a6c3909079001e148406b81651cde155c2718c3d013a3634745820514c5059602e80cb001e148417580d700b600140b285570062138c13882d51879003e02e840305d6003c0cb8d75022a3a4474a843d00ba032c2488e930a2a06546ea88b509d20bfc38f85910e463a6c25e8525041e260a0cac1ed00aa0bac79d800f9d2a017406580d71c66129c24884ab1d323a4c6ba8597032a0bfc8288dd50f4a158c7a684e30faa2a4472c85cd03fe003a0d5cd75019601ea0cac1151d22032c0ed88a102e707b46ea4115893a017617584351d2201740d58115032a05ca0d5ce331d2e06ac74c84511d3610d474880cb08b63a4c2cb84a51aea0ffc53e85cd1e9a1f5472c85df1d2a2a4417f84e307d1118e29980ea88b710d41ae41759fba1d3423c801502e9114622a8e970a2206ac74c861108b635d4231845088b706ac74c85931d2e1844065845a88a3032c22844638b2607ec065874d0f922bf42fb8e590b9a16d2228c0f70e3e43a221ace9708a23a6c28881ab1d32184406580d7086a38cc2c9846303f639640f385b503fe173411a85f7034e1f346ba871721f5118e2288e9b03563a6474b84351c66164c30880cb15fa3d3439290fb1aea116e0d38908886b0bac06b81950402065c11a84351ae911460d58e9905d6035c1028451034e43942e7823a88a3108c74b4197822a01440cb8172838735d40658794835706ac0e1424d81ae138c27585631ba9070e74b824d038612b46ba41c385d6032c06b806301ee43ec38f874d007210d41a38161046e08d474d81f1040207fc10185111c6639642628e8f0faa044c344877507e6237c2f781c2886b032c0ed81ed11463752211c6030b9a032c6ba90fb0e3e1c8c6668e950a56092a1ffc0cb14fa3d343ea85b51cb10bae1ff8e9905d63a5c2b8845b1d222dc42118e93095e10d422884631ba910d62cb8435032e38ca211c0cb093235d487d87290e26108c1edc16707b5118e1ff845b16e23a4474c82eb1d2e15c406584631d2612646ba90fb0e4a1c2421185ba88c7116c74883ff1d320bac74b8571019611d447084af0f4a1c242dd86111d36069c10281ed21c9116e1ff8e9905d63a5c2b8846b08ce12942458d751d260fa41ccc39908af165c22ac83f1c650e6606588b50e4a1c2438f874d05fe16ec74a86111d3620fc0a083991c651146470804709d6114221ac5910b2e3a6c8618e32884718447ae8e9a87ff0bac74b85710b0a160474883ff09c6108c065804121f61c843648cf306b50ffe2c28e9105d63a5c2b880cb092a3a4c21d843508aa35d402083ff21f511562c08224886b161474884eb07d1108e1128d74880b43ec272843d07ff2f4439042eb893a3a441ff8e95087a0bac2b880cb01ae129c74c840502a605342b18dd5008e13a422f87970e223f7439488b51aea124c4668e93159638ca202c49d094e2dc40a543ff87fe100e2538e988297032c301814a87ff0bac290849d0b4a2dc4632858687d316746ea43b992a216f21d4c4911d250e663ea8e58871b165c17fd12111690bae17581ab09223a6423582eb16e2161c2b880cb1d26) (q (ReplayFast.packedGroup 6 0x1d84748800f1c1215dc025820b01ae024c07580cb017a38cc08787db0e861d2c67d8fdd0e2241947498f2f218e138c22f8017018a07a451a40c58caa0bf41e482c705763a2205ec00d1baa02ec74d81e9209d02ee0068dd503d202ec0068dd50962017c74b80431d32003c70480cb145a13e4748858d0aee020c45840bb801a3754258805f1d2e010c74c86110a22003c70481db145a138c27c8e91009615dc05d85410f76418c3cd884f08be3a4c21c8529065902ee02f8e971d3200346ea81db0962010c51684f91d22003c704804b09c63fa430885110366032c05e80bb01f23a2c06282e71ff238cc7448e6f0b26090c0a485610bb1010e6ba80f70085017e0068dd50962035c6408c830a4213dc02f8e9b0226076c51680b319ca35d4021802101ea136c745867b12b63cb46a741138226003c5b0800d1baa13dc74c8e0902722084748837b0aee253209cc00d03d23752089c00d1baa07a4820405f89ee177c1058141071e00cc01086391f0a02d433d8a7b0c3e403a006ce990126003c70480cb027235d407788b5001a39640ee8635022600540bc8e90801b04e4258805f1d36177c79384b10272017c74d85df001a3a4c2958e97002a076c8278f4102e638ca006c4b10272017c74d820501ae0e2c2958d750126003c22681971cb2177c863800d002a076c32481d31f9e413c00e8123058e06c471880e2832f11340078e0903ba079209cc139092604e42468529012a3a640078e091d2e00540ed81dd1cb2031471981971d3620f486385df09da3d020cbc0f30a22164c0cb413989563a4c74c800f1c12032c74b801503b6077472c80c51c6605cc3048e9b0c2204e20b9c00f1c12032c640860f02723a6c2ef8623196200cc4c683d51e8d04e628781fb02e503168278f45165a3cfa02fcd7501de010e74c8e95001e38246ba803d0196010c74b80770e3e1c947ee8709018a017c748884f21563a4a062cfdd0c223a5406585290a5a3a4c74e859108fe193437685be80bf3a640218e970c2235d428880cb001e382401e80770e521c4c2a084e30eb217346ba8e991d2e003c70480cb007a01dc38f87c90c2214442458e930b2217d2021ce99001e38246ba803d019601dc38f8fdd093a3a4442783a8803f448403b4015803e3a2c1488d750346005402f80cb0e820b5416c834a803f0a7400ac291002a35d40658740802b070c6ba800f1c12007c0878e33022239641038015021a3a5c0798043012a032c06b8d8d14c601dc38f87211fba41e45ed8e950a5214ac7498e9b111e16440368e98803f068c0078e090086025404280cb01ae093474c827f088e0a446ba8063086a22d43a084e30e3e1c8416a8fa3027604e42b8857506de0ad4749909b1cde070c6c6837104ba0964189868b069a1104239801f1a42373406282b9146e1ad215cc91f0442256215ac48b03450a4625281a284ff093474b80f3001e382402180cb1d2a139c04d872f0e6e04ec0d180cb001e38240218e971d323a5427384351aea03cc04d87350e2614342a085a7149a1234749424d8942068e74b8e91104a1cbc39b80cb114635d40078e090086093474c81a3027209fc24b8e9284ff2094397879b20c61cac275808500d210ec08584610d16096c5c541a3801e3824087811103450936412872f0e6e03cc2bb87db002a0a420f2c093001e382402180cb116a10d42718f2f02820792109c50f09d60e7a0f2ce590b9a044a0e1cd751cde032c4e68e8a832f02140078e090196035c08781fb176a0bf461d4113801e38240ee81110e3e1c8401c9079022606fa0cac00f1c1239640ee8d7501de032c74888a30c6a100c74b4113801e38240ee80d703ee07d474d8e8f0a562024600811282f317343034173821e167c2fd876882cf003c70481110a36032c2c887cb0b9a181c748815f909e40cc3ed41558ba206fa02ec48b00b9046e87d871b02cd01767488e970c1e032c24c805c81db3a4474b860f019601766ba90fb0e521c4c1ed405184023a640078e090196076c1118181021a1f6c0da872521f612646ba400f88aa070c74881e51d32003c0658051022e39640768d750082046c74b81ab0e3e1d3457e805c823703b46ba805102aa3a4c0e18e9102e6144c6a08e9c81db01440f281c30236161c166405183863a440f280ed001e035c6408c8302be3a6c31182050c423a5c12680511aea0ad40b98dd50a263f242b18e9d1b3a0bc4589913309960b4a028c051034e00140ae415f82be39640f28e9901da003c30780cb0b262bf43ab8f4d0e2a1c942dd857107d2070c74880ed001e032c06b8c8321f622d474b8dd50c523f242b18d9d2131057e03281c31d22079474c80ed02f23a6c2c981fb0b6a28345b8815f034e35d40ca8e970a2205ca0cac0ed141a070c0f285b516e2057c0d38d75001e08bc1e485cd03fe0554749860f0196035c6408c830a4618a461d82fd032a0f347968dd5010a22d4077871f182e41b474a851f089a13d48188e9c832b0bf4007860f0196015402d8dd51cde021445a80ef0e3e41b467d851f1762084c74e417983860794076820b1962177466885f31d2a161c2e6815f03863a44007860f0c42069c74b81791ae9057e0b0815f00b6191a0aac1c303ca3a64076800f0c1e032c0ca85710b0e046c41f8e330b2e42f43e08fdd0e9a055482887d51d36) (ReplayFast.packedGroup 6 0x1644177404f8002080406b80171d263a642c88e9b003208ec6ba800f1c1200f40ed800d1d2a10fc034808b019605ec02780531baa02340f48e59022225fc74b84af01ee112403b8bb9006d014e000820100a5013e7498e990b223a6c0ed80010402013c6ea805392fe0052027ce931d32164474d800d03d217a430140338c6e0d5435a401983b60004100800f1902320c11186210c4606140c08015095e0c540198dd50c7e1c0c27f8472802f076c00082011d26003c6408c83033606140c083151ee600ac0198045112237ec2568e990b223a6c31188a5002e00540298dd4802f3a640008201030204340068e951d2610fc034808b001e38240658e9100961f6c2bb81b50db6240c46480191cde096c47d40019d2638cc00b80010b2e0e9a000c0011c66003474a8e9320a2003c704810f001a3a5421f85150196035c3d087a5195a3d3425f81770ed21f5487f83891d363964747808f10b61ecc3fd40179c663a4c0068e95001e38240658d75007a005c0279050802f35d40008e331d26167c2cb8e9b1d321874102800f1c1200f40068e951d2610fc28a80cb094e3a5c07b80770e3e1ca47ee87230e2642ec47f84bf002e150a021c205001a3a5428a80cb21f603dc38f872914621c8c38988f9199a38ec00bc6830b9a403c74e4001801e3824719810f001a3a5474985150196000474b80171d22010c74d8051840a18844bf404f8f4a1ea47a68729196a32e200bce3300023a5c74980171baa013c24f8d74809f003474a80cb09360e3474c40179c66000474b84e3001a3a547498515001e38240658c81190620840f48e5903e6005c745849f1aea00f407a804f09363a62027c59700ee05d438f401780b213f44ad8f2d207a128424f81b08003138c0078e09021e003474a8e93087e01a404580cb01ae139c2728dd51d2201643f482530fc6076c72c81f3002e03dc07c8d751d16128c17382ed1d323a2473785970002090c409401783e6003c704810f1d26003474a80170e9e40847f68319037e0bf42e88e9b040a29442998e9d060a0c2c74582e71d11005e0f9800f1c12043c0068e951d261454034808b019632e43b485971d363a6410284a31aea00f403b83b1022a1c7a006c00d094e003474b835b0196005c74880511aea43ec39487130e3e3f7438b80f700c6013c6ea800d02160194719806d0042080400e8e59010e01c40fb8e9b0a560a2a038c50f0126035c83382fd01d614b474e80890d0e0c14744869d1d16138c60140658a1e003402e80cb002e3a440288d7521f61c7c3a6871701ee018c06b87691d361874304838b1cb20bf404381f320cd01760078e09021a043c1cb4051895a0032027c00f001a005c704804f1cb2077400a84a90329013e042800d001e382406580211c66043c0388e9b03f6013c6dc82fd00a23a4c30a859f01ce2ed2028c48f0019013e00680211c6601c474d81fb001e38240878065010a005c748804b0196035c74b80f3009e144474985291876125c17e90050355013e28780438ed2167c3ab87a910a1008608e806c802f1284006c043016a00342468e90801b013c0ed80b5089a14a400b8e5900423a6c0fb800f1c1204440068dd51d32032c22c85770fb616343a1874d007221740df8e330b9a136427b8e970c220144571404f816a00346ea8043009e008474d8e99001e382406580d7016613dc27c8e971d2218442bb80b70b76164c02e8f3f1c6502de3088511009e035c05984e3001e38243e0873b0e9a1eec42e85411c6603e45028e8a816b00346ea8043009e008474d8e99001e382406b8e930b2202d405984e309ee13e474b8e9111c2443482240b580423a6c74c8e930086003c70480171cb2044406581db02be0e92021c0211d36005c72c800d1baa3a6425880d700863a5c29084f709223a4c02b81db221e059a02bc591001e3824065882106f63a442bb83b9109d00860078e09001a375474c80cb00ae138c27b84f91d2e3a440108d7521f61c8436490451d2603b4211402180ae00346ea8021015e13e474884f71d2e138c74c8093001e382464184991d2641143cb8fdd20ca38cc107819b043a3d12010c00f001a375402b84f91d22035c70480171cb2044427184f71d2e008405881db01963a643ed81b50e4a43ec6ba874b0e22411424c8e928043003c7048e99019600840278d7521f61c84364904510963a4a02bc52b001e382400b8e59022200346ea8e990196035c05d8e9100ae02dc05a80fb03b600846ba87db0c6a13643a180bf0b9a211a02bc00f1c1202ec748804b002e39640888087001a375406580d705aa02f4010804f00ae2adc6ba8e6f0caa018c1c582fd057e3a2412182b70efa1c5c34c90fb08760ea474b40bd81763a442ed852b001e382400b8e59022200346ea8e990196035c6408c830166076c3ed8743007202f423b8819211e17340df80bf03e607d43a28e331d1e35d41d08394817b19ec32a81db0bb614ac72c809301ae3204227838b040a188c15f8e8910f23a3c42d840906b102ee295800d1baa035c6408253214e113c10286230c15017e00e836d164e02c200bc00d1baa024c06b805f1d2e02ec74d852b0bbe082c07582fd002e076c6588fcf003a00cc09180b301621f3c53884e305aa216c18b8e9d1d16144c19f401780be3a5c74c800d1baa02ec74d852b0bbe))) (q (ReplayFast.packedGroup 6 0x3dc217804501cd03de0838233054e07fa036c1070dae0aa410582a705260a740ff8b850002316411d806d19f2063c510892e80db00fc24a84a7094218740e18ced19ea33ac67e859f01ee10ec6078175021a01b20c7c6fd0e02063c0c88c0f107e0392105c6d7085e082a0ffc6b70d7e1af41018205040207fc1d68cfd0bca039c10b8266841708a42e78260840f1aec3808b1483e71af42fe41e58dae2c0a0f0cc9717dd039e37e86d70e021b6407341d7881e098c68041c78dae075a0e1c4a7094212546768cf50c3633aa0dfc6d9136e3f7c50041bd96f22e443288ba4836f03c416e8334836b0a5c67c41ab86d632120d1c223103906662a78294832f28e40128b8a832b28ac4cb8f5f161d06363288000830f080c4b9412382463d820c2c12318a5030609180c08303048c8b7417982463f5a0bbc12320e105d60918a0882e7048c60e416f8246304a0b3c1230d15059609190b482bf048c399415d8246419a0a5c123134104e609c8cf8829314cc13b41458a66092a0a0c03b0ee104fe7d88b36827b04f416d82dd194104f662882d918a904e64858bea824f194c1be87de801b0c1c341800c802f04a400b412391561bb436f887082430314378411f8b86107a085ccd5040a120a03ac0a9015e049c0e382c5198a042c03a85aa82371b3c2b485650ace042c12281bd006d03ce33c85010a1202ac07941159a1600141a189f282272fdc5f3869f17f9039e0b0822b01c9036e048809301b603746b1402b805a00ac073410b806a19ec31d810a81db0244076410b858603b207dc0371b5a439a079c093080103b63388a070cdd039e800803681cb2fac5f6870281c715f44b640d7840a118a065c95d164103165698fcd019603142d28b1b16222054621845904ae16341c181290d5a279a065cfcd000a0bcc4ed8ae915ae20542bb86ac8053032c56d80cb0052001417588151f9a1bb435686dd0aee2b3a065c0cb0252001437686ad1b95032e1c9828e818b24840658005018a27ea065ca210b4a205437684590dbe163409486ad06c103161c08a20818700144ff40bf838e0c242428679117e0824338407180e207a46f340bd800a0f1a05dc18d0b1901c60ff8070816f00ec21a40439cf2010a05ac02b028902ce0798bda816300240cc404f8dba013a047c6d301c9011e0238212811700fc45482de81130eec532401f88d6153c00f8f950549021e4d78683136502160778bc916d901de462896d02662642038c1e91c5d019652f88e302de282a02ecf8b16110096012897680b318045a740579946171c497405392ae0782027c6e31641010e43683de80671c0c35f83de804b08f451c4021883240fc2c5401f8b862ddc2a5401d9cee02c459180e08033015408b81eb02b9005e05782b11b35005607a8bad007e1dea007c0a905ed00360148024800300041ae800f1c12005c74c8577019600546ba800d1d2a000401e840502c9005e24a8000802b1264000c00f1c12032c0008017002a00640cd849f1d2212a474c858d0aee23d200ccd75001e382401e8017001a3a5474980cb2245005600b8e93001a3a540078e0901963a5c82887a90e5200546ba803d1eb500560068e95002e3a4c00c800f1c12076c00a8dd503d239640888e97011612b409f8e988033005c0008e93001a3a540078e090196006474b801d1e7e35d401e80f7003d007600c8e97002e00041008e93001a3a5406b8c811906183c00e819b05ca375407984e71e65007600c8e97001a3a547498515004235d200cc01700023a4c0068e95001e382406580190c1e189474c801d0766066c6ba82ff1baa414441087a51d221c245de401d803218940008c811906007400c86211d36189474c801700023a4c0068e950196066c6ba82ff1baa153c02b4019802e0004100800d1d2a3a4c21f800f1c12032c06b8f3f046a35d40cf803d1d320bfc6ea9051018620843d286c91d221c24822857709c60dec2de40178002080474980191d32164474d804f002e25fc74b40179d26006474c8001002e013c79f8d75001e382401e82010b1e16540068e95087e1454034808b019603dc01080770b4e1c7c3908fdd1f4642ec0218187021a1a2c019813c80873a4c00c8e990002005c0278f3f1aea003474a80cb001e382401e80f700ee1c7c39090790e46145401085ad0b223a6c0218e9101ae080411a843f02f6014c6ea87e909c623fc25f85cd0caa077a029c00104023a4c0068e95001e38245ec84e71cb2431447f404f9d26006474c85911d36005c0008201001a3a5428a8c811906183c3108e97004235d40cd8185003b0c5400e4021801a3a540078e09019600f407b811b00ee3a4439487130a82138c27387e91ba9007600785891d3208040068e090196035c11981851a4e3d3c1da8e590bd204c445985f1036e236a00cc0170002080400780d7190601b40cf802b0242047c10e80e2802f0004100800d1d2a003c70480cb03b6005c6ba803d003201b40cf805d0042048472c80650c3a189474d8e9703ee174407b8f228033005c6ba81db00023a4c74c85911d36006400e90c1044600041008e9300a625fc6ea8e9700b2010c74840199d263a642c88e9b002e00041008c81190600640278221030a349c18a80658812052a027c0171d263a642c88e9b00320004100800d009e20e45d385e91d32) (q (ReplayFast.packedGroup 6 0x31bc24e84911a4a01440da8c9480a300fc0368cdb205a1c7c7ee8d3508761c5c07a80630602022c67781730712355c086884d1aa6146c106815d10a205c460f400d805200cc0c3800d09221274026807b01a20184036870105ea3f747f880d900a21b5c88c806f190e31e4427801505ae326432a870b0c4203144d240d9989a1e146284051999e31f4665843b00a101ee0c3803300520034248849d009a01ec068c109101101ee03d80618e3e40b4030407b864212747ee80d100f632ac657884f087642ec65d847b1966084428e80931b52052465f40d198c6318485d884f18ce31c4049824880f73f74031806d048601ec6678ccb087611f40b38597021a302c1d1820c80f7005432a80c516b9003624880290066061c03686bb0dae1c0436c849d009a1f5c068829f066e0d5c06c82eb00f61c7c7ee80dd055a0ef45698fdf070e0bec17a810110ce0c740928657001a066a06ec3210212080c07540d1830e00cc3eb855501a208445e387010d7619c406287010d7619c403682f504c6338c63a8cbf05ae26da068c555005200cc0c3806d0d761c040688203101236a433883210382031407a826319c500a624880dd17222e7435d87010d7a148429385250a9215345ca86571742178c0148591130d0376248849d030e00cc3eb8ba5041e027614b8b8480df01b46679119191101a60d4827480c301b436c807900f603bc0c4819104ea2f9a028c241111900ce0c3805101a200cc37e818700da1244253854f03060134030809d00d231c466f8d39060601bc0f881f903ea36a46108c47174e349c141810680df01b466f80f500f21c5c0bb83190a3a35146ad8ce1081e01bc65d406980da07f40348ccb1a3e349407a83030a3616440c2409d80da331c0cc80f5149101a603681fd00d2336c69a80f50606146c0bb406983fa018c036806900f21c7c7ee884f199e318c18181c3182e34f46978ce1081e32bc037c655002901a603680f501de333c2ce859112162f9a030c06d17022e345c48b9d17222e84181859100d2146c42781fd1216418c0ae8b6b01e216745b3403380a21b5c019849d094e01845c68b9d01b22c0c2674061830e12740268491094e3b5c030806f10ce03bc03c871f1fba06640cd83110416070c14b8cfc80df124435e84a7030e12740268ed700c2178c0d3806f01ea01e438f8fdd04da066a037c06d19b6337c062817e8067061c036870100660bec17a810109f6219c0d386b700a2103c0c3806d0a92124425381a300de070407a818f19c501be037824f0ba60a5c0be89d08067138c37e8051030e1afc35c87010a92037401983e10ebe154424e8491094e013404e8c2b0345027603686d7013a332c6678cdb19be338c28e8591066e2a7a04ec0f500f21c7c3908fdd20f206640cd8303038631c407a809d179e04e443381a70ced070e0fe851f02ed037635d80510a921c0406e876310ce13cc35e846d0caa138c0c3806d0922129c1098233200e19c419181c319b6337c0f2817e83871b5c0e18b7518de31445d783370f2631320e1c1c316ce00545db423380da1d7c6718c7503862f4a109c04d0d761c0434086710ce6063c10783050415083e5c68b9116ea33bc5bc420b81de01e438f87171fba06641058d391912147c0b7420b80c6147489b815f03fa32620c7c06d1996333c62a8cef18f903be03680f501de2eea06ec05100da103c06e818f06360b4411f849d0922129c0d181c101ea332c6678ce30ece31f20e0c40f030e127424884a7009a01e438f8fdd0336098c0628d35226e32520cdcd3d1aae34ac4278d5a831f103c036832705062b4c0cd827881bb1524167855100a2103c0c380d10a6e01b407581f1093a1244253804d0346037466d818f19c5068e2078b9d031e2e9206ec0f500f21c7c7ee819901ba31846318c6f109e31c20cccd051a12344c4278d1681bb03d4181817701ba32bc28d8cba81bb03d403c87270f12091c35081c081a31c0406880dd01b606642ab849d1f25066635f8e7900da111435e8f8f0dae1c0436c819903460dec1b141ff84ba2712026c175171a01345ba41c38dae01b4380809505ba027417d872f0e2e225c5ce88c3070e2e141de89de834f1aec38085b90cad061e1508187093a33aa0cfc3011f7640b20cdc6bb0e02174c3388262830f2e140c3828d000212440368cc301ea340489b8cec831f0314131418780da0a3424886b70d7e330c5c2800119da03d4020843b205a129c38f872119f23f744278cfd109a0eac673818719c232943e28c93072204346a18c0e830f33e45c2806d198603d435e8cf10c0a165c6078ba70bd23c9a0bac041007e3182036c70100da05d414e82f882eb0a9c03680910e021aec049866f0d7e39e4046801b005a1b641388ca5177e316415982db1f02207a09ccd5b193244dc69c40d995b60362083c6b70d7e121a036c17500da062435b86bf0dae0a9c0418293053a2e140008c59048200fc03d871f1fe2041c67384870512303c0cf883f174e33e409c83e114b616a462d4107820e1aec18b8c01030e42844b8838915fe322c207830f1a0105d6036822f04321adc214842f03121afc35e8ce701ee2e14149829d090e000462c8241007e01ec38f8ff10512303c5d384090c06099c67e40f78336126425681a7181e33b467c8597027101b635c86d900da) (ReplayFast.packedGroup 6 0x447c37e87010db2225c03c81b9177e00f467580e5094209d2034c06d0dfa1c0420b8437109a33f428880670e3e1e0c44b8079066a2efc01e82d51f2a0392033c0630eea057c61b81fb1a4e303a030c06d223e018c37e86d90d7a0624874871f0e4e1e240308417086e088410c8cf500021a7c1808d01066a213403f82d519fa178c316851103a61dd461b40618e4e1e2412b806d223e018436c800106020cd403380691f022712034c33120ae2a5a033cb5d101e2a52030c71f1fe2095c195800100c22d74402827c80c33e0435b86bf0db210745c583e713ea0eac3b68a3880b7030420e404d8dae1b640b084dd03da2ea41448bc280971b5c36c8bb300d62f7a01fc04b00da0034023911f00f6002402d804d007601e461a872706061e2420e833c80771b640ba803d007600fc2508bdd00d22eba026c6d905aa01844758b4f0c020132030c6d913fe313412e8b4f1f022d2202dc2a10095014601d8bc9112d013636c89ff169e01340288f5f033d014601e8c7e809b2e2c5a7404b8db227fc036800d008e447c03d8009055a0004180804b031243a4393878906720b544758b4f00de08fc7af913480971b644ff86fd0dae1c04025806101c9012e36b86d900b6058c0b0862d03da0b540a08bbe808f01345b5809f00961b5c023849501d22e72023c00d173201445c6804b009a2dac36b86d902c2076c5c8804703da2d9a026c6d9009627fc36b804d00c324b40998af8809b01840288b8d001a2e742bb804d173a2e6436b8ba1184e1844571404d809601445c6800d0d761b5c3808b9d095e15dc57b80c5215609a2025c051171a02dc5b5804b009a00345cc809b172a139421e800916f2019c5c282a1035e06745ba8b9d16de09042bb810f024502de026809f83522e12026c00d173201445c6809b172a139421e87010a0200245bc8b85054201345ba80b7013e2daa05bc24100ce1b644e780b7125e2b0437640b7826604ac091409f96ea00345cc8051171a2e54272843d0e02140403d80f900da1b5c36c81610b3a076c17d8b670d2e0b744c488bd09e2259a04dc00d00a23ce404d8061801a444c0368009055a01445c6849500c22e4204dc09b00f600345cc869f174a33845be911316ea0b5c0368009055a2de43df838900b2046204dd11316ea01ec0068b990d3e2e946708b7d01f2105c02c878e80ff01b437e9129086d0146889800d107601ec004806d0d721b5c15684a109162e745c88051037a01fc04d80b70b2e027c0748b6f065e080410e87f4816f2e7436c890b00d22daa04fc06d0dae1c042cb859113de2dbc5d080fd0402027658982f481372e740368b7500f61b5c38082fb16ce0b744f7407f801201b42458b9109420ab45ce807f121606a45b5407f973a165c0ce8b6e80a300242458b9116f22dd4120807b222e3e343bb8b670f52014203dc00d00da335c5c0911f00f61c7c7f8800918fa026c03f809d198606a4497809f18aa09040e382290f7e0e247c0827a813f01b41508cc2813b01fc36b86d902c201b40d48cc280ff00340368cd71702002463e911f01361b5c38086d917ce027404f80b7105e04c44688d0b19860a8403f40b7801a01b466b8b81001231f488f809b013a027c5f380d915a6040204fc06d177601ec39090790e2e1b5c0ed81ef0e82228c05b80b305aa332c2718cd3088e027c4b7910919be04f4288816f173e331a04ec06d17ce003466b8b81001231f488f809d01ba03c4080c6d70db201b466183c50842241207ac6d7220a2b9a078c0dd001a01b466b8b81001231f488f809b044608840788421152503c60368cc303b600f403d87211f460674605810f027603bc0d78cda81df169c48540eb8dae277a06ecad301b301b41de8cc2813b01b45f3809b0dae1b6445c892f00da2f9c01e807b0e423e8c38f874d0e2e018c0ed809d1816043c09d80d101b21f540f48c3281b329e449740d18b52242a04ecd2703b601b46618be7007230cc08880fd04024174663830d03ea030443b818119be32845898ce2813701ec39090790e3e018c03681891986026c5f381910316336c60581a5013a03f482e8cc7061a030466f90b7068e18741dd8ff4813b01b46198be71776077441284a11995026e0c4806d0dae1b6472a816103b602745dd803b104a026c66584e31a3902760c486d70db201aa03dc06d0dae1b640dc8ccb135a225c03c90e918aa2eec01e818917ce330c0938e5502c202bc68e406188b211d40d784ae80130034004806080d707b40b04061852e33d2004c297051a01b4006809d223e00242e98cc318b2329403080151a02016632a840e801323ac62c89ad0e521c4c38f8723007e01b4661828105061aec37e870116ba075c32a80070012016434f8d010ebe338429981f319e233f447c8ceb030605fa02cc6d715ee01ec5a740098d761c0436c82d500d60024066832f00b1033636c81ff152d01ee61a80cd0e8e150a037cb4f0dae1c0436c90971a6233ac284837e80c300fc36c869f13fe0c1436b8c35205a09743948b4f15ca1c4c4f48b311745014683a90bb172900ce3738996805301b409e8bbb175e0b5c5db400d894e1aec38086bd001a148429385250a9a178c32b8029018a05fc1318d5a8053003429286bd0d7614842f1854d0e02149c32b8d571aa60a147c08262801b00a40198187001a)))) (q (q (ReplayFast.packedGroup 6 0x12e4fa8a3916722c3c28c8958808b28044dd8b50807300e45bb846b16ae170c0f3810a8073002c37483b716ee11ac52a8045007219f4014403996ee11ac005800516ae015c09485a50de22d7401c8193032d0116000800516ae1bd402a8e60807306544f2402d9002009200dc17f0ba9002e475846b003600140168edd0016170c1188275039d002e002800b0de611ac00d8f93005a3b74022800102d500b6002800b0de611ac00d8f93005a011401c8231046d00e6002800b0de611ac00d8f93005a011401c85c3046d00e6002800b005a1bcc235801b1f26011420a81cd046d00b6235801b1f260ef42e38a5915da05444f1858705c6012c140826512321f0c7e480e11eae13242cc88090ce1002e235801b1f26002c04183bd0b8e3b747728a5902a2050c4f1858705c6012c73b8a4505021b3c7e4825513ba0ab2005c46b00363e4c002800b007200b4301817f009a0eec67f8044809b00140058039046d00b6002800b007211ac00d8f930dea01143838e5e801711ac00d8f931226002c00283bb008a1bd4301817f19fd002e000891300361c1c5b4800a8053129c7ab400b92261c1c301817f003629cc36582250015006e4758679000a2d74014801b005a013464d8b5e809b3564026402d952e2a847b189c4803719e433e86fb000a0eec0288045016200b4048801b106a0acc1388e7080a319f433c86ff077e11ac02840298cfa19e437f83bf0df600142358823005226141dd804500a33b940ef4029883a19e433e8b5d010e26bc4d483e700520d9437740298cfa19e44d78b5d132e1b8c4d4800512da26041a98028809b2d3c7b189fe809711ac0408104808f015400c8daa807f2abc08f403d8a92157201dc8010b42206a01cc00d0b86112c20a4029902a1acc5c7401f87be0f8c1a781b300a60dca00ac0010f59003600f8230801318ec01882c906d606ac0d08ea4800703e430c40018002020c00480030dae0aac24c82991a0233b40c688fc801300042568001055633e2001c00305560002001c0010dae000c4418001010633e436b829e8007000c67a806d1986000437e86d70e021b6424c84ad094a33b458e8cf90c5633ac08180f716263294004892f160e2efc13a82a301ca316417a82d700ed002667c86d71441000e255800180da0034004807b008e018c88f803f0002000c0c490e90e3e1d343e481a9035e067400a832b007200ec0148c1b00b63082014c06d223e00a442e803d17ed00a60148c98807b07ec2c98c068077352c60f8d530a2207ec0af4039801a0024023800300020f140d4819d00f600fc00a832f00720ef40c480eb007600f410286bd00960514301824b081208e40f481db04c602145e9404b840a081c30540398002000c0ce81af03520f141de8189007e011c004800d184e00ec5698038807701b488f8bdf02262f5c69d81e0807301ec01f800d0012011c0008003031206bc0ce80150c1e088c36c80390d3e309c10d822d065e01b488f90e90e4a1c2436b8385009600ec2e0404b80da1c046ab82a1013900ee001822301ea15dc4038b5c807301b488f8c91183600a664b841c802b000400181af03520f1400686d70db22a2c00a8bf71a9603bc068890504462a4a00ac00d0002000c1de83c50dae2a2c0ce81af0352011c036911f031243a439387890e4a1c2401f807b00121a7c01480390446087c1eb8015066a0bf418088f717be327464a8c050a62277c06b80ef123a16fa01cc6d70db22b4c4e289051002283a014c6d900522a5c82a89c480531b6419889c6802b033408a8a9880070004023807b0012003436b86d9000632440148bf702c200540ed81ed18d61ce45e5402980f600340048003192200040368047223e1ae436b86d9007a20b403c871f05423fc4635808b071202f41158425042a343c8b9821d18350056036911f0dae1b640b0812703b607b416a80511795000e03d803f0d3e0004036800d008e447c03180090d720a8401d80790e3e3fc40018c9d18ea0c040458389017a449c2128d1b018245cc6ad8c25040a0872001c06d223e01e439090790e3e00e436b86d90006313400a804b17be06b40ed8160802b3134416802903b606b45d980fd03d230b4088804d18f2016400a404d863e338406b8c8d193207dc0aa40298dae1b6445c400380da447c03c87270f121c7c03186d70db20c04026802900062ebc5ee88b901fa02347f8803903b607a4614811100c2314418f8ce101ae319c63881f7182d018606f88770712317421280bc80070c047f8806d223e022c88c8389017a105c19a82d505ae000c11486d713be06fc5a840038dae1c0436c822b00062f8c07e864f19c229ba014c30100f21c9c3c4872120f200a404581b70712105c05e40298dae1b645ee802903b620bc40781308053025404c80b300c200a2026c0790e4241e438f8ff100da1b5c36c816103b6013439c8099027a02cc030cce118cd013636b86d902c207b45d7824101160e2405e84250099000601f806d001a011c88f807b00121adc35f86d70db20ab40308cf500021a7c1808d0100d201ac38f87210e9a41e40338cfd109a0eac07381db00de2f540f6862d177e0b5486a406f8dfa1c0407283b300dd019e288806680df000435b86bf181e0ebc087818b142202e4673406b801a002403d8047007e01b4156806119ea) (q (ReplayFast.packedGroup 6 0x3a00dc00f042e00643698b27001e08a4011801b008a0f94157807f1a1a019200dc6d307ca0af433e80af05960ddc63d85088033003c1148023010a006c00e81ef04460064025803d004a028c2588bd50da612ec1f280479c72011200ec00f0452008c0548019007a028c04880fa8033003c1148019010a31dc022806700ca09b41cd401b86be09bc05a83e501f60af4048809d01322a6a00cc00f000a011a007c6f70036024c00780650cfa02bc00e81ef0e0e0014110842d0032002c1f0912f0739003e0338051001e09b4350401b81120114007c01b00ca0174037806700a20b1403b867b0d423f843408329001e368200dc2c50cf61bdc057801d0ffe1c1c00d808e811301fc042808900ca19f41288066811312dc32a808500fe18bc136865e80a3019c29e805c8097024c04f4047802a1bdc057867d012607bc1118623001a028c2c18c6c805708bc01b8229008e022404180b900561ff406440478112001402580ab016e01440158046816f02ac13940898e0a02dc04483fd017102de0028041015602da05cc005015601041398062816f200406440479002011a059c0850163415c02040ab84520014020822f010604bc02640a580721622051c5e5027d027e2f3813e813b17a409f409b89ae04fa04cc4d1027d024e0e5813e812315ac09f408fa0060752046c05b1aba032202fcfc5010500de0028040805f3d0c0a740098012024c05684f9006e00bc08b805e80ef0db4203405387ce0d941f2841b0366014c03b81e281171074545406b883a01aa043c8150089005e00b8040810b23ac5a8402991d600a2041c8eb125d020647580ca80ff23ac5ae407b91d6133a03cc8eb12bd01de475890480e723ac2a9406f91d622b2036c8eb114d01ae4758a8480d323ac553406791d62d92032c8eb158d018e4758a8280c323ac590405d91d62d1a02dc8eb15f501664758a7e80a723ac4a2405191d6250a026c8eb12c5012e475893a808f23ac49f404591d62d8a00fc6e706a21db420e837504b6097c1f383f107de04b421083290666007c16080451b6e04fa022c55f0c2e3c1c35a853b088605e2021c8eb136d01064758a00807b072409f40398aca04fa015c3bb005500ce2b285670d9e19ec076811a804311a4010402f9f2621aa016c083077a05ec0d885c91a9e08e46f480cf00e500ae11780b0804b335409f402188e2028a00bcd3704e6095c00b40018002113a00ec0010f69006e000842a803300044ad400d80023cb2005c00b15a6001400c86790072003400d85a503b20d9a00dc01d004200e4006846b0b0e2dec05d855900aa141c258801b027d006601c813f003200740068021005615ec005846b004a19f473b817f06ce02b42d28414804b24bc025802501c604bc7af893e804b00b41bc4021801a007400c8039027e002c2e38a5902a604a4010867d0cf20484017802b06f231fc01e8033004900f61bc8c7f004a26bc1a889ea805f2d344fa895914da218c4d44021809a0082015c9f31276270c80a89e4804300e400e846b14b2054401080e10962171c2c38559027e1754006803902fd00862358f9307a2171c2c3855914b2054c00c800b00422b4c0658b6316a218c435a802994020d4c5414021801a002c01c846b04ce171c2c386cf0ab204fc1618f531125003600e836900190076235801d122608c40f684ec803b11ac00e858b0ab216342d2800b1dba00e41338ad301962c8405285a2803b11ac76e80190072002c3018267003a002c569800108d6002c01c826702b204a476e8021003204fc01483d50056180c2198e42805311ac0178039005200d40f68e76805f11ac76e8159001600e413386030252008400c813f0cf204840158e430556076c2718d6f1c9e010467b81ed1b890076206801c805724bc032805d04e626fc72e89e4805311ac0f6802b1f2600a2015c15708d63b7400c800b0cfa00f401783cb005500f633e867902b214d42d286f10089007605e83f51da5006601c801d0032011c235816d07f23e4c005858b09721b3c2b4804310d6014405782e1007a0f040d583d310da0822028cf931cee0f041648452808711ac2c586d3097205b41fc8edd082202ac2a48e7703de071461d823b058e010a023c46b003a00640b68f930072051c0ab80470a6a0cec01b8051015e0b842668413090a287a028c01d08d600640b68f930072011c014c0290a69011e0ab846b02da0fe47c9800b006a011c73b803d07820b240d5886d017d011e05781eb03560b8200cc01d08d63b7448982310a9e2874276814701e600640d5401d807211ac02385c30462003441382e30cfa2f847908569003a0b4a023c0470cf2048401c817f06ce16945bd80470cf2014401c846b0cfa161c047800501fd014600580470cf211ac2e38a5902a6161c2ac8b5114022c845b1907b148d011e01c813f08d63e4c026817f008e014411b4047800a011a00ec15b1f262c2c0048f210039011e01c804d02fe04fc23580530af6011c2c38b7b0176156402a8e771ea63f62023c0010016013401c817f00a624bc025857b102e11ac09f85a500b210c4213805b0b16011c73b8f5702d214dc4db861307ee27ca02dc5590da6175a02cc00b08d6008401c817f0c060294721405388d63e4c01c813f00a3171c52c815107a2161c79085591ea60382026c00b15a5) (ReplayFast.packedGroup 5 0x3600b800d00c6000411080831052016a00bc01f0049000600b80c30046000400b807904e6001c02c4025a0aa021200fc01f0109005e034800100b6005c01b804d1c16018a010c3330841005e00380208003019c00b806900b60194010800700c60014020882901060094022800104461c1a012cf250109005e00b802380ce01a4010cc9b0085007e12e8042802f001400b800f00c500260048272803b06cc258809c80273e8c4ce82731a6e012402b808306a615c40ed8a8f02761564042801303763c5c7c182b7113d006e1f683cf003500260948008803712d42ec40098a7a3f6c30b80088033190456f86a6801300e47d040078032006c0b484bb0536006400d8169058a00247d384bb000e07441439012800f006400d84bb00120d94593811d04d6001a00dc01900120b14270867b001a025400d801d1ee6007c05680a1005e27841948052803f003400c8009003a0d94593867b01b6001c3f180a7005a01c2003c2c51f4e19ec06d8006803b0d9459382c51f4e19ec06d811700aa001e2428006803700640048365164e0ef40384009801a00640048005008202340264009858a19ec06d801b0da20db4337801d07c60fec00480d30142431404d8dac803b0b1400d86d10cf619bc4d183fb001319ec004802e80370b1433d83c314e224f406a8973064a27840b4865d0013133400440198036020400c401b86ca006a00cc01900ce0114064800500c200340368069009a021402087fd010600ec00f805c80370214022801b055e09b4330401b9e5601a200cc067008a021403f880704a219f403d40158ab21a9401c401184ba00da007c0050166010c006c00f045201a43ce800f04520044011800d07be009c369803e801b003c114800d012607140118085055e0b140228631004a0b0415e867d015e00541bb80210a1100460088a7107be0abc15e8085001e08a4006809300e601140e281b300463c5c3188663096201941bb80c680230034049807306be010400683dd069e024c0d98011008a0dcc78b82571b360192008c00f06be01041a7800d04523c7c33d80750975003600786f7010a006400883e319d20f8415782c505820db40228631004a19f4057800d03de088c2848ed91f723a9a008c00f0452008c00d80110ada007407d8035007d0076018803e8023003c11480230dee0214008867d015e001400681ef04463954284850518f63a9c2588dad00ee2c9c023401187ce003c11480110116003c114808508ba01aa008c019010a00441b283e5164e00f2008c00f0452089c00e8023010a2dcc04b86d107b2004465b8086807b01141578631004b312c032401d842e))) (q (ReplayFast.packedGroup 3 0x3f6c6ff8539007200dc1fb814a8027003c006801907ea018c00f83eb07da002c032800100c201b40418057029a3e9440880a5002a01040098617096614fc0b2402397fe00cc22c8086803f0034034401d80020d4c1ba8129025e017a008c0430022021200cc00d083a01a200bc08500860014058400d801a0114136800b010a019c1cd80648017002c000400d80560014000800b002e0d14032805100ce0184020800d00fe0214317804f1716095c00c8dc70f56018c04a82af00fa13bc44f85590abe007200bc0170081003604280050cf6010482b8042800300dc006804d00c2016c000813717260172000c02b0001) (q (ReplayFast.packedGroup 2 0x2c032806d003e0004033800f0086001c0028063008200a41ba8d37003a107409a812d04b6156401c83eb0042006c707400f85aa005a001c00f0002002c001805d000a00a40208063010a0dd469b81290022008c6fd4003803e003c0318001010a002c032806100da00641f683eb0842004c2d786190006) (ReplayFast.packedGroup 1 0x2c006800100c20194001805d00ce003c0218007000a018c00480408007000c026800d010a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39713 : (runProg 6 (evenMask 217) (s39713,get4 s39713 0) p39713).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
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
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h80 h84 h94 h100 h107 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u116 (R u100 (R u84 Z2702 84) 100) 116)
  have u114 := (R u116 (R u100 (R u84 Z2708 84) 100) 116)
  have u120 := (R u116 (R u100 (R u84 Z2711 84) 100) 116)
  have u124 := (R u116 (R u100 (R u84 Z2712 84) 100) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39713 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4068,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z5417 u63 63) u124 124) u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1582,Z6172,Z1582,Z1582⟩,⟨Z2431,(R Z7058 u28 28),Z2431,Z2431⟩⟩,⟨⟨(R u100 (R u84 Z186 84) 100),(R (R Z4646 u63 63) u127 127),(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R u84 Z945 84),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1791,(R Z6410 u28 28),Z1791,Z1791⟩,⟨Z2825,Z7538,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),(R Z4865 u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1971 u110 110),(R Z6566 u28 28),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z3204 126),Z7837,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z541 u107 107),(R Z5233 u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1337 u94 94),Z5986,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2166,(R Z6840 u28 28),Z2166,Z2166⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4240,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u80 Z796 80),Z5469,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),Z6222,(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2489 80),(R Z7134 u28 28),(R u80 Z2489 80),(R u80 Z2489 80)⟩⟩,⟨⟨Z285,(R (R Z4720 u63 63) u127 127),Z285,Z285⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z5648 u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6450,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),Z7602,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4893 u63 63) u114 114) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1172 71),(R (R (R (R Z5816 u63 63) u107 107) u124 124) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2007 71),Z6604,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3352⟩,⟨⟨Z580,(R (R Z5291 u63 63) u127 127),Z580,Z580⟩,⟨Z1379,Z6018,Z1379,Z1379⟩,⟨Z2208,Z6889,Z2208,Z2208⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4344,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u1 Z814 1),(R Z5504 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1675 1),Z6272,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R Z7253 u28 28),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4775 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1054,(R (R (R Z5746 u63 63) u115 115) u127 127),Z1054,Z1054⟩,⟨Z1895,Z6492,Z1895,Z1895⟩,⟨(R u121 Z2954 121),(R Z7696 u28 28),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z469,(R (R Z4965 u63 63) u127 127),Z469,Z469⟩,⟨Z1210,(R (R Z5849 u63 63) u127 127),Z1210,Z1210⟩,⟨(R Z2052 u36 36),Z6656,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3390⟩,⟨⟨Z623,(R (R Z5326 u63 63) u127 127),Z623,Z623⟩,⟨Z1432,(R Z6064 u28 28),Z1432,Z1432⟩,⟨(R Z2268 u36 36),Z6911,(R Z2268 u36 36),(R Z2268 u36 36)⟩,Z3725⟩⟩,⟨⟨⟨Z87,(R Z4556 u107 107),Z87,Z87⟩,⟨(R Z885 u20 20),(R (R (R Z5558 u63 63) u107 107) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1735 u36 36),Z6370,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7340,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z328 71),Z4822,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5772 u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1923,Z6524,Z1923,Z1923⟩,⟨(R u57 Z3022 57),(R Z7754 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z489,(R (R (R Z5055 u63 63) u120 120) u127 127),Z489,Z489⟩,⟨(R u121 Z1270 121),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2100 57),Z6717,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3447⟩,⟨⟨(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R Z5385 u107 107) u115 115),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z676 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),Z6120,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2339,Z6983,Z2339,Z2339⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4100 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z5427,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1591,Z6188,Z1591,Z1591⟩,⟨(R Z2451 u127 127),(R Z7097 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4688 u114 114) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z998 84),(R Z5615 u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1846 100),Z6422,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2837,(R Z7568 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4869 u107 107),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u7 Z1143 7),(R (R Z5800 u107 107) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1976 u110 110),Z6574,(R Z1976 u110 110),(R Z1976 u110 110)⟩,Z3317⟩,⟨⟨Z546,(R Z5266 u124 124),Z546,Z546⟩,⟨Z1341,Z5994,Z1341,Z1341⟩,⟨(R Z2185 u110 110),(R Z6845 u28 28),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4260,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u80 Z800 80),(R Z5474 u107 107),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u80 Z1640 80),Z6238,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u80 Z2500 80),Z7158,(R u80 Z2500 80),(R u80 Z2500 80)⟩⟩,⟨⟨Z290,(R (R (R Z4730 u63 63) u124 124) u127 127),Z290,Z290⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z5708 u107 107),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R u100 Z1862 100),Z6460,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R u57 Z2939 57),(R Z7648 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R (R Z4900 u63 63) u127 127),Z440,Z440⟩,⟨Z1182,(R (R Z5830 u115 115) u124 124),Z1182,Z1182⟩,⟨(R u71 Z2016 71),Z6620,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3359⟩,⟨⟨(R u80 Z584 80),(R (R Z5301 u114 114) u124 124),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1388,Z6034,Z1388,Z1388⟩,⟨Z2245,Z6893,Z2245,Z2245⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4380,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z828 1),Z5510,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1694 65),Z6284,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2626,Z7261,Z2626,Z2626⟩⟩,⟨⟨(R u7 Z312 7),Z4789,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1067,(R Z5753 u107 107),Z1067,Z1067⟩,⟨Z1900,Z6500,Z1900,Z1900⟩,⟨(R u121 Z2958 121),Z7727,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z476,(R Z5010 u124 124),Z476,Z476⟩,⟨Z1222,(R (R (R Z5854 u114 114) u115 115) u120 120),Z1222,Z1222⟩,⟨(R u100 Z2057 100),Z6672,(R u100 Z2057 100),(R u100 Z2057 100)⟩,Z3417⟩,⟨⟨Z632,Z5363,Z632,Z632⟩,⟨Z1447,Z6080,Z1447,Z1447⟩,⟨(R u100 Z2286 100),Z6920,(R u100 Z2286 100),(R u100 Z2286 100)⟩,Z3750⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4596 u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z901 84),(R (R Z5565 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1743,Z6380,Z1743,Z1743⟩,⟨Z2751,Z7392,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z332 71),Z4828,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1108,(R (R (R Z5778 u63 63) u114 114) u127 127),Z1108,Z1108⟩,⟨Z1931,(R Z6536 u28 28),Z1931,Z1931⟩,⟨(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R Z7763 u28 28),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127),(R (R (R (R Z3069 u107 107) u115 115) u124 124) u127 127)⟩⟩,⟨⟨Z493,Z5198,Z493,Z493⟩,⟨(R u121 Z1277 121),Z5956,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2119 121),(R Z6754 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3491⟩,⟨⟨(R u80 Z680 80),Z5390,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1554,Z6128,Z1554,Z1554⟩,⟨(R Z2346 u110 110),(R Z6996 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3988⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4196,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z751 71),(R (R Z5442 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1603 u127 127),(R Z6196 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2459,(R Z7118 u28 28),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4706 u63 63) u115 115) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1002 84),(R (R Z5631 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6430,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2851 u63 63),(R Z7589 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4873 u107 107) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1149 7),(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1986 7),Z6584,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3321⟩,⟨⟨Z561,(R Z5275 u124 124),Z561,Z561⟩,⟨Z1358,Z6002,Z1358,Z1358⟩,⟨Z2194,Z6855,Z2194,Z2194⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4286,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u80 Z804 80),(R (R Z5487 u63 63) u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1650,Z6248,Z1650,Z1650⟩,⟨(R u57 Z2512 57),Z7204,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z294,Z4741,Z294,Z294⟩,⟨Z1027,(R Z5718 u107 107),Z1027,Z1027⟩,⟨Z1871,Z6468,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7657,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,Z4921,Z453,Z453⟩,⟨Z1198,(R (R Z5834 u63 63) u127 127),Z1198,Z1198⟩,⟨(R u71 Z2022 71),Z6632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3376⟩,⟨⟨Z596,(R (R Z5309 u63 63) u127 127),Z596,Z596⟩,⟨Z1392,Z6048,Z1392,Z1392⟩,⟨Z2252,Z6897,Z2252,Z2252⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4402 u115 115),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u65 Z854 65),Z5534,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1701 65),Z6354,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,Z7278,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4798 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1074,(R Z5757 u107 107),Z1074,Z1074⟩,⟨Z1908,Z6508,Z1908,Z1908⟩,⟨(R u121 Z2962 121),(R Z7737 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z481,(R (R Z5024 u107 107) u115 115),Z481,Z481⟩,⟨(R u57 Z1239 57),(R (R (R (R Z5862 u63 63) u114 114) u124 124) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u100 Z2069 100),Z6688,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3425⟩,⟨⟨Z646,(R Z5373 u107 107),Z646,Z646⟩,⟨Z1464,Z6092,Z1464,Z1464⟩,⟨Z2310,Z6955,Z2310,Z2310⟩,Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z915 u114 114),(R Z5577 u115 115),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1756,Z6390,Z1756,Z1756⟩,⟨Z2767,(R Z7502 u28 28),Z2767,Z2767⟩⟩,⟨⟨(R u7 Z337 7),Z4849,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1121,(R (R (R Z5782 u63 63) u115 115) u127 127),Z1121,Z1121⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6546 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),Z7775,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z512,Z5214,Z512,Z512⟩,⟨Z1296,Z5964,Z1296,Z1296⟩,⟨Z2136,Z6794,Z2136,Z2136⟩,Z3501⟩,⟨⟨Z705,(R Z5401 u124 124),Z705,Z705⟩,⟨Z1559,Z6136,Z1559,Z1559⟩,⟨Z2405,Z7005,Z2405,Z2405⟩,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4224,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u80 Z790 80),(R (R Z5463 u63 63) u127 127),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),Z6212,(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160),(R (R (R (R Z1627 u16 16) u28 28) u30 30) u160 160)⟩,⟨(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R Z7130 u28 28),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z268,(R Z4714 u124 124),Z268,Z268⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6438,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R (R Z2875 u120 120) u127 127),(R Z7593 u28 28),(R (R Z2875 u120 120) u127 127),(R (R Z2875 u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4882 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1165 71),(R (R Z5812 u107 107) u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1993 7),Z6592,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3325⟩,⟨⟨Z576,(R (R (R Z5284 u63 63) u107 107) u127 127),Z576,Z576⟩,⟨Z1372,Z6010,Z1372,Z1372⟩,⟨Z2200,Z6884,Z2200,Z2200⟩,Z3633⟩⟩,⟨⟨⟨Z35,Z4328,Z35,Z35⟩,⟨(R u80 Z808 80),(R (R Z5497 u114 114) u124 124),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1659,(R Z6256 u28 28),Z1659,Z1659⟩,⟨(R u121 Z2550 121),Z7234,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z298,(R (R Z4750 u63 63) u127 127),Z298,Z298⟩,⟨Z1047,(R (R Z5737 u63 63) u127 127),Z1047,Z1047⟩,⟨Z1885,Z6480,Z1885,Z1885⟩,⟨(R u121 Z2950 121),(R Z7688 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z461,(R Z4946 u114 114),Z461,Z461⟩,⟨(R Z1205 u20 20),(R (R Z5841 u114 114) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2032,Z6642,Z2032,Z2032⟩,Z3384⟩,⟨⟨Z615,Z5317,Z615,Z615⟩,⟨Z1423,Z6056,Z1423,Z1423⟩,⟨Z2261,Z6905,Z2261,Z2261⟩,Z3690⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4420 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z869,Z5543,Z869,Z869⟩,⟨Z1712,(R Z6362 u28 28),Z1712,Z1712⟩,⟨Z2732,(R Z7322 u28 28),Z2732,Z2732⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4812 u63 63) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1079,(R (R Z5767 u63 63) u127 127),Z1079,Z1079⟩,⟨Z1919,Z6516,Z1919,Z1919⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7743 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z485,(R (R Z5045 u114 114) u124 124),Z485,Z485⟩,⟨(R u57 Z1248 57),(R (R (R Z5866 u115 115) u120 120) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2083,Z6700,Z2083,Z2083⟩,Z3441⟩,⟨⟨Z651,(R Z5380 u124 124),Z651,Z651⟩,⟨Z1484,Z6104,Z1484,Z1484⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6973,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3822⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4636,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R Z940 u20 20),(R Z5581 u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1787 u36 36),Z6402,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u126 Z2806 126),Z7518,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z344 7),Z4861,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1127 u94 94),(R (R (R Z5787 u63 63) u120 120) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1957,(R Z6554 u28 28),Z1957,Z1957⟩,⟨(R u126 Z3195 126),Z7790,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z519,(R (R Z5221 u63 63) u127 127),Z519,Z519⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5978,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6818,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3517⟩,⟨⟨(R u7 Z722 7),(R Z5413 u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1578 u63 63),Z6152,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2425 u63 63),Z7037,(R Z2425 u63 63),(R Z2425 u63 63)⟩,(R Z4044 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4084,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u80 (R u71 Z739 71) 80),Z5420,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1584,Z6180,Z1584,Z1584⟩,⟨(R (R Z2448 u107 107) u127 127),Z7083,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩⟩,⟨⟨(R u100 (R u84 Z187 84) 100),(R (R Z4648 u63 63) u127 127),(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z948 84),(R (R (R Z5586 u63 63) u124 124) u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u100 Z1792 100),(R Z6412 u28 28),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2826,Z7561,Z2826,Z2826⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z4866 u124 124),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u7 Z1137 7),(R (R Z5796 u107 107) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1972 u110 110),(R Z6568 u28 28),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),Z7850,(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z5234 u63 63) u127 127),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1338,Z5988,Z1338,Z1338⟩,⟨Z2171,(R Z6841 u28 28),Z2171,Z2171⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4248 u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u80 Z797 80),(R Z5471 u124 124),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1637,Z6224,Z1637,Z1637⟩,⟨(R u80 Z2490 80),(R Z7136 u28 28),(R u80 Z2490 80),(R u80 Z2490 80)⟩⟩,⟨⟨Z287,(R (R (R Z4725 u63 63) u120 120) u127 127),Z287,Z287⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5649 u63 63) u127 127),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u100 Z1859 100),Z6452,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),Z7604,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4895 u115 115) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1174 71),Z5819,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2010 71),Z6612,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3353⟩,⟨⟨Z581,Z5294,Z581,Z581⟩,⟨Z1384,Z6020,Z1384,Z1384⟩,⟨(R Z2212 u171 171),Z6890,(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4356,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u1 Z817 1),(R (R Z5505 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1678 1),Z6276,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z7254 u28 28),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z306 7),Z4777,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1056,(R Z5748 u124 124),Z1056,Z1056⟩,⟨Z1897,(R Z6494 u28 28),Z1897,Z1897⟩,⟨(R u121 Z2955 121),Z7701,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z470,(R Z4977 u124 124),Z470,Z470⟩,⟨(R u84 Z1213 84),(R (R Z5850 u120 120) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2053 u36 36),Z6660,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3412⟩,⟨⟨Z625,(R Z5338 u124 124),Z625,Z625⟩,⟨(R u84 Z1434 84),Z6066,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u100 Z2279 100),Z6912,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3727⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4564,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z887 u20 20),(R Z5561 u115 115),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1736 u36 36),Z6374,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7358 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4824 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5773 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1924,Z6530,Z1924,Z1924⟩,⟨(R u57 Z3032 57),(R Z7756 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z490,(R (R (R Z5056 u63 63) u124 124) u127 127),Z490,Z490⟩,⟨(R u121 Z1271 121),(R (R (R Z5871 u63 63) u124 124) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2102 57),Z6719,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3449⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5386 u107 107),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u94 94),Z6122,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2342 u110 110),Z6988,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4116 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u71 Z746 71),(R Z5429 u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,Z6190,Z1600,Z1600⟩,⟨(R (R Z2452 u107 107) u127 127),Z7107,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4692 u63 63) u114 114) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z999 84),(R (R Z5616 u63 63) u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6424,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2848,(R Z7578 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4870 u107 107) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z5801 u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1977,Z6576,Z1977,Z1977⟩,Z3318⟩,⟨⟨Z548,(R Z5268 u107 107),Z548,Z548⟩,⟨Z1352,Z5996,Z1352,Z1352⟩,⟨(R Z2187 u110 110),(R Z6847 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4272,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u80 Z801 80),(R (R Z5479 u107 107) u124 124),(R u80 Z801 80),(R u80 Z801 80)⟩,⟨Z1641,Z6240,Z1641,Z1641⟩,⟨(R Z2501 u110 110),Z7176,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨Z291,(R (R (R Z4731 u63 63) u124 124) u127 127),Z291,Z291⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5715 u124 124),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u116 (R u100 Z1863 100) 116),Z6462,(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R u57 Z2940 57),(R Z7649 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z443,(R (R Z4901 u120 120) u124 124),Z443,Z443⟩,⟨Z1191,(R (R (R Z5831 u63 63) u115 115) u127 127),Z1191,Z1191⟩,⟨(R u71 Z2018 71),Z6626,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3372⟩,⟨⟨(R u80 Z585 80),(R (R Z5305 u115 115) u124 124),(R u80 Z585 80),(R u80 Z585 80)⟩,⟨Z1389,Z6036,Z1389,Z1389⟩,⟨Z2246,Z6894,Z2246,Z2246⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4390,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z830 1),Z5513,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u65 Z1695 65),Z6292,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2629,Z7266,Z2629,Z2629⟩⟩,⟨⟨(R u7 Z314 7),(R Z4790 u107 107),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1070,(R Z5754 u107 107),Z1070,Z1070⟩,⟨Z1902,Z6502,Z1902,Z1902⟩,⟨(R u121 Z2959 121),Z7731,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z478,(R Z5015 u114 114),Z478,Z478⟩,⟨(R u84 Z1225 84),(R (R (R Z5855 u114 114) u115 115) u124 124),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2058,Z6674,Z2058,Z2058⟩,Z3420⟩,⟨⟨Z635,(R Z5364 u107 107),Z635,Z635⟩,⟨Z1458,Z6082,Z1458,Z1458⟩,⟨(R (R Z2291 u107 107) u124 124),Z6921,(R (R Z2291 u107 107) u124 124),(R (R Z2291 u107 107) u124 124)⟩,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4602 u107 107) u115 115),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z902 84),Z5568,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1749 100),Z6382,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2752,Z7396,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z333 71),(R Z4829 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1112,(R Z5779 u115 115),Z1112,Z1112⟩,⟨Z1937,(R Z6538 u28 28),Z1937,Z1937⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R Z7765 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188),(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z499,(R Z5199 u107 107),Z499,Z499⟩,⟨(R u121 Z1279 121),Z5958,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6757,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3495⟩,⟨⟨Z683,(R Z5395 u124 124),Z683,Z683⟩,⟨Z1555,(R Z6130 u28 28),Z1555,Z1555⟩,⟨Z2347,(R Z6997 u28 28),Z2347,Z2347⟩,Z3992⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4197,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u80 Z785 80),(R Z5455 u107 107),(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R Z1604 u127 127),Z6200,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7119,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4707 u63 63) u115 115) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z5636 u124 124),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u100 Z1851 100),Z6432,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R (R (R Z2872 u115 115) u120 120) u127 127),(R Z7590 u28 28),(R (R (R Z2872 u115 115) u120 120) u127 127),(R (R (R Z2872 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4874 u107 107) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1158 71),(R (R Z5807 u107 107) u115 115),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1987 7),Z6586,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u140 140),(R (R Z5276 u63 63) u127 127),(R (R (R Z569 u16 16) u28 28) u140 140),(R (R (R Z569 u16 16) u28 28) u140 140)⟩,⟨Z1359,Z6004,Z1359,Z1359⟩,⟨Z2196,Z6878,Z2196,Z2196⟩,Z3611⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4288,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u80 Z805 80),(R Z5492 u124 124),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u80 Z1651 80),Z6250,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u57 Z2515 57),(R Z7217 u28 28),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨Z295,(R Z4742 u107 107),Z295,Z295⟩,⟨Z1032,(R (R Z5723 u107 107) u124 124),Z1032,Z1032⟩,⟨Z1873,Z6470,Z1873,Z1873⟩,⟨(R u57 Z2947 57),Z7659,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z456,Z4927,Z456,Z456⟩,⟨Z1202,(R (R Z5835 u120 120) u124 124),Z1202,Z1202⟩,⟨(R u71 Z2023 71),Z6636,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3378⟩,⟨⟨Z599,(R (R Z5310 u120 120) u124 124),Z599,Z599⟩,⟨Z1393,Z6050,Z1393,Z1393⟩,⟨Z2254,Z6898,Z2254,Z2254⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4408,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u65 Z856 65),(R Z5540 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1703 65),Z6356,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,Z7308,Z2633,Z2633⟩⟩,⟨⟨(R u71 Z320 71),Z4803,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1075,(R (R Z5758 u107 107) u120 120),Z1075,Z1075⟩,⟨Z1909,Z6510,Z1909,Z1909⟩,⟨(R u121 Z2963 121),(R Z7738 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z482,(R (R Z5027 u107 107) u124 124),Z482,Z482⟩,⟨(R u57 Z1242 57),(R (R Z5863 u115 115) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2071,Z6690,Z2071,Z2071⟩,Z3427⟩,⟨⟨Z647,Z5375,Z647,Z647⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6098,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2313,Z6959,Z2313,Z2313⟩,Z3757⟩⟩,⟨⟨⟨Z141,(R (R (R Z4620 u63 63) u107 107) u127 127),Z141,Z141⟩,⟨Z917,(R (R Z5578 u115 115) u120 120),Z917,Z917⟩,⟨(R Z1763 u114 114),Z6392,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2769,Z7503,Z2769,Z2769⟩⟩,⟨⟨(R u7 Z338 7),(R Z4857 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1123 u94 94),(R Z5784 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,(R Z6548 u28 28),Z1951,Z1951⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7778,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨Z514,Z5215,Z514,Z514⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5968,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2138,Z6795,Z2138,Z2138⟩,Z3503⟩,⟨⟨(R u7 Z716 7),(R (R Z5402 u63 63) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1564,Z6144,Z1564,Z1564⟩,⟨Z2412,Z7006,Z2412,Z2412⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4226,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u80 Z791 80),(R Z5464 u107 107),(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6214,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2485,(R Z7131 u28 28),Z2485,Z2485⟩⟩,⟨⟨Z269,(R Z4716 u124 124),Z269,Z269⟩,⟨(R u84 Z1007 84),(R Z5643 u115 115),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1855 100),Z6440,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R (R (R Z2876 u115 115) u120 120) u127 127),(R Z7594 u28 28),(R (R (R Z2876 u115 115) u120 120) u127 127),(R (R (R Z2876 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4887 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1167 71),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1995 7),Z6598,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3326⟩,⟨⟨(R u80 Z577 80),Z5285,(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1373,Z6012,Z1373,Z1373⟩,⟨Z2202,Z6885,Z2202,Z2202⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u80 Z809 80),(R (R (R Z5498 u63 63) u114 114) u127 127),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u1 Z1663 1),Z6260,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2551 121),Z7235,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4768,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1049,(R (R Z5741 u114 114) u124 124),Z1049,Z1049⟩,⟨Z1888,Z6482,Z1888,Z1888⟩,⟨(R u121 Z2951 121),(R Z7692 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z462,(R Z4950 u124 124),Z462,Z462⟩,⟨(R Z1207 u20 20),(R (R (R Z5842 u63 63) u114 114) u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2038,Z6644,Z2038,Z2038⟩,Z3385⟩,⟨⟨Z618,Z5320,Z618,Z618⟩,⟨(R u84 Z1425 84),Z6058,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2264 u36 36),Z6906,(R Z2264 u36 36),(R Z2264 u36 36)⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4456,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z873,(R (R Z5550 u63 63) u127 127),Z873,Z873⟩,⟨Z1718,(R Z6364 u28 28),Z1718,Z1718⟩,⟨Z2735,Z7332,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z325 71),Z4816,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1082,(R Z5768 u114 114),Z1082,Z1082⟩,⟨Z1920,Z6518,Z1920,Z1920⟩,⟨Z3018,(R Z7744 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z486,(R (R (R Z5050 u63 63) u115 115) u127 127),Z486,Z486⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5867 u63 63) u115 115) u120 120) u127 127),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2086 57),Z6706,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3443⟩,⟨⟨Z652,(R (R Z5381 u63 63) u127 127),Z652,Z652⟩,⟨Z1487,Z6108,Z1487,Z1487⟩,⟨Z2332,Z6976,Z2332,Z2332⟩,Z3823⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R Z4640 u120 120),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z941 u20 20),(R Z5582 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1788 u36 36),Z6404,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u126 Z2807 126),(R Z7527 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4862 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1128 u94 94),(R (R (R Z5788 u63 63) u124 124) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,(R Z6556 u28 28),Z1963,Z1963⟩,⟨(R u126 Z3197 126),Z7791,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z522,Z5224,Z522,Z522⟩,⟨Z1322,Z5980,Z1322,Z1322⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6819 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3519⟩,⟨⟨(R u7 Z723 7),(R (R Z5414 u63 63) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1579 u63 63),Z6160,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2426 u63 63),Z7041,(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4088 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u80 (R u71 Z740 71) 80),(R Z5422 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1585,Z6182,Z1585,Z1585⟩,⟨(R Z2449 u107 107),(R Z7085 u28 28),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4668 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z969 u115 115),(R Z5606 u124 124),(R Z969 u115 115),(R Z969 u115 115)⟩,⟨(R (R Z1817 u107 107) u115 115),Z6416,(R (R Z1817 u107 107) u115 115),(R (R Z1817 u107 107) u115 115)⟩,⟨Z2828,Z7565,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4867 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5798 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1974 u110 110),Z6570,(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z544 u107 107),(R Z5245 u124 124),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1339 u94 94),(R Z5990 u28 28),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2177,(R Z6843 u28 28),Z2177,Z2177⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4252 u63 63) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u80 Z798 80),(R (R Z5472 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u80 Z1638 80),Z6230,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u80 Z2498 80),Z7142,(R u80 Z2498 80),(R u80 Z2498 80)⟩⟩,⟨⟨Z288,(R (R (R Z4727 u63 63) u120 120) u127 127),Z288,Z288⟩,⟨(R u84 Z1013 84),(R (R (R Z5651 u63 63) u120 120) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u116 (R u100 Z1860 100) 116),(R Z6454 u28 28),(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7634,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4896 u115 115) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1175 71),(R Z5828 u115 115),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2012 71),Z6614,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3355⟩,⟨⟨Z582,(R Z5296 u124 124),Z582,Z582⟩,⟨Z1385,Z6026,Z1385,Z1385⟩,⟨Z2242,(R Z6891 u28 28),Z2242,Z2242⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4364 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5507 u63 63) u120 120) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),Z6280,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R Z7256 u28 28),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4782 u124 124),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1058,(R (R Z5750 u120 120) u124 124),Z1058,Z1058⟩,⟨Z1898,(R Z6496 u28 28),Z1898,Z1898⟩,⟨(R u121 Z2956 121),Z7702,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z472,(R Z4989 u124 124),Z472,Z472⟩,⟨(R u84 Z1219 84),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2054,Z6662,Z2054,Z2054⟩,Z3413⟩,⟨⟨Z628,(R Z5350 u124 124),Z628,Z628⟩,⟨(R u84 Z1437 84),Z6068,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2281,Z6914,Z2281,Z2281⟩,Z3729⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4584 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z5562,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u100 Z1739 100),Z6376,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2748,(R Z7359 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4825 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1103,(R (R Z5776 u114 114) u120 120),Z1103,Z1103⟩,⟨Z1925,Z6532,Z1925,Z1925⟩,⟨(R u57 Z3033 57),(R Z7759 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z491,Z5193,Z491,Z491⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5872 u63 63) u120 120) u124 124) u127 127),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2115 121),Z6720,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3488⟩,⟨⟨(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R Z5388 u107 107) u124 124),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z678 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),Z6124,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2344 u110 110),(R Z6993 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3976⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4120 u63 63) u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u71 Z748 71),(R (R Z5430 u63 63) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1601 u127 127),Z6192,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7108 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4695 u115 115),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5623 u107 107) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u100 Z1848 100),Z6426,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R Z2849 u63 63),Z7579,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z387,(R (R Z4871 u107 107) u115 115),Z387,Z387⟩,⟨(R u7 Z1146 7),(R (R (R Z5802 u107 107) u114 114) u115 115),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1981 7),Z6580,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3319⟩,⟨⟨Z550,Z5270,Z550,Z550⟩,⟨Z1353,Z5998,Z1353,Z1353⟩,⟨(R Z2188 u110 110),Z6852,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3608⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4276,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u80 Z802 80),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u80 Z1642 80),Z6242,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨Z2507,(R Z7178 u28 28),Z2507,Z2507⟩⟩,⟨⟨Z292,(R (R (R Z4732 u63 63) u124 124) u127 127),Z292,Z292⟩,⟨(R u84 Z1017 84),(R (R Z5716 u63 63) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u116 (R u100 Z1864 100) 116),Z6464,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u57 Z2941 57),(R Z7651 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z446,(R (R (R Z4902 u63 63) u120 120) u127 127),Z446,Z446⟩,⟨Z1196,(R Z5832 u120 120),Z1196,Z1196⟩,⟨(R u71 Z2019 71),Z6628,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3373⟩,⟨⟨(R u80 Z589 80),(R (R (R Z5306 u63 63) u115 115) u127 127),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1390,Z6040,Z1390,Z1390⟩,⟨Z2248,Z6895,Z2248,Z2248⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4392,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u65 Z843 65),Z5517,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),Z6350,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2630,Z7267,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z316 7),(R Z4793 u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1072,(R (R Z5755 u107 107) u114 114),Z1072,Z1072⟩,⟨Z1903,Z6504,Z1903,Z1903⟩,⟨(R u121 Z2960 121),(R Z7734 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z479,(R Z5019 u124 124),Z479,Z479⟩,⟨(R Z1232 u120 120),(R (R Z5858 u114 114) u124 124),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u100 Z2061 100),Z6676,(R u100 Z2061 100),(R u100 Z2061 100)⟩,Z3422⟩,⟨⟨Z641,(R Z5371 u124 124),Z641,Z641⟩,⟨Z1459,Z6084,Z1459,Z1459⟩,⟨Z2295,(R Z6922 u28 28),Z2295,Z2295⟩,Z3753⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4603 u107 107) u115 115),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z904 84),(R (R Z5575 u114 114) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1751 100),Z6384,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2761,Z7489,Z2761,Z2761⟩⟩,⟨⟨Z334,(R Z4836 u124 124),Z334,Z334⟩,⟨Z1114,(R (R Z5780 u115 115) u120 120),Z1114,Z1114⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R Z6542 u28 28),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R Z7767 u28 28),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z500,(R Z5206 u124 124),Z500,Z500⟩,⟨(R u121 Z1280 121),Z5960,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6760,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3498⟩,⟨⟨(R u80 Z689 80),(R (R Z5396 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1556,(R Z6132 u28 28),Z1556,Z1556⟩,⟨Z2401,(R Z6998 u28 28),Z2401,Z2401⟩,Z3996⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4216,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u80 Z787 80),(R Z5459 u115 115),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R Z1605 u127 127),Z6204,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z7128 u28 28),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z247,(R (R (R Z4708 u63 63) u115 115) u127 127),Z247,Z247⟩,⟨(R u84 Z1004 84),(R (R Z5638 u114 114) u115 115),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6434,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z7591 u28 28),(R (R (R Z2873 u115 115) u120 120) u127 127),(R (R (R Z2873 u115 115) u120 120) u127 127)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4875 u63 63) u107 107) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1161 71),(R (R (R Z5809 u107 107) u115 115) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1990 7),Z6588,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323⟩,⟨⟨(R u80 Z573 80),(R Z5277 u107 107),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1360,Z6006,Z1360,Z1360⟩,⟨Z2197,Z6880,Z2197,Z2197⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4308 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u80 Z806 80),(R (R Z5493 u63 63) u127 127),(R u80 Z806 80),(R u80 Z806 80)⟩,⟨(R u80 Z1652 80),Z6252,(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u57 Z2518 57),Z7227,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z296,(R Z4745 u114 114),Z296,Z296⟩,⟨Z1044,(R Z5730 u124 124),Z1044,Z1044⟩,⟨Z1876,Z6472,Z1876,Z1876⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7682,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z457,(R Z4935 u124 124),Z457,Z457⟩,⟨(R Z1203 u20 20),(R (R (R Z5836 u63 63) u120 120) u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2024,Z6638,Z2024,Z2024⟩,Z3380⟩,⟨⟨Z606,(R (R (R Z5311 u63 63) u120 120) u127 127),Z606,Z606⟩,⟨Z1421,Z6052,Z1421,Z1421⟩,⟨Z2255,Z6900,Z2255,Z2255⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4416 u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z859,(R (R Z5541 u63 63) u127 127),Z859,Z859⟩,⟨(R u65 Z1704 65),Z6358,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2719,Z7309,Z2719,Z2719⟩⟩,⟨⟨(R u71 Z321 71),(R Z4804 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1076,(R (R Z5759 u107 107) u124 124),Z1076,Z1076⟩,⟨Z1911,Z6512,Z1911,Z1911⟩,⟨(R u121 Z2964 121),(R Z7740 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z483,(R Z5040 u124 124),Z483,Z483⟩,⟨(R u57 Z1244 57),(R (R Z5864 u115 115) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2074 100),Z6692,(R u100 Z2074 100),(R u100 Z2074 100)⟩,Z3428⟩,⟨⟨Z649,(R Z5376 u114 114),Z649,Z649⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6100,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6961 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3818⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4633,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z935,(R (R Z5579 u115 115) u124 124),Z935,Z935⟩,⟨Z1765,Z6398,Z1765,Z1765⟩,⟨Z2770,Z7508,Z2770,Z2770⟩⟩,⟨⟨(R u7 Z340 7),(R Z4859 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1124 u94 94),(R (R Z5785 u63 63) u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1953,(R Z6550 u28 28),Z1953,Z1953⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7779,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z515,Z5218,Z515,Z515⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5974,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2140,(R Z6808 u28 28),Z2140,Z2140⟩,Z3505⟩,⟨⟨(R u7 Z719 7),(R (R Z5406 u114 114) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1574,Z6148,Z1574,Z1574⟩,⟨(R Z2422 u63 63),Z7031,(R Z2422 u63 63),(R Z2422 u63 63)⟩,Z4034⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4228,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u80 Z794 80),Z5466,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),Z6216,(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160),(R (R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u80 Z2487 80),(R Z7132 u28 28),(R u80 Z2487 80),(R u80 Z2487 80)⟩⟩,⟨⟨Z270,(R (R Z4718 u63 63) u127 127),Z270,Z270⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5645 u115 115) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6446,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R (R Z2877 u115 115) u127 127),(R Z7596 u28 28),(R (R Z2877 u115 115) u127 127),(R (R Z2877 u115 115) u127 127)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4888 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),(R (R (R Z5814 u107 107) u120 120) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1996 7),Z6600,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3328⟩,⟨⟨(R u80 Z578 80),Z5288,(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1375,Z6014,Z1375,Z1375⟩,⟨Z2206,Z6887,Z2206,Z2206⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4336 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u80 Z810 80),(R (R Z5501 u115 115) u124 124),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u1 Z1666 1),Z6264,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2556 u114 114) u115 115),(R Z7248 u28 28),(R (R Z2556 u114 114) u115 115),(R (R Z2556 u114 114) u115 115)⟩⟩,⟨⟨(R u7 Z303 7),Z4773,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1051,(R Z5743 u115 115),Z1051,Z1051⟩,⟨Z1893,Z6484,Z1893,Z1893⟩,⟨(R u121 Z2952 121),(R Z7693 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z464,(R (R Z4951 u63 63) u127 127),Z464,Z464⟩,⟨(R Z1208 u20 20),(R (R (R Z5846 u63 63) u115 115) u127 127),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2044,Z6650,Z2044,Z2044⟩,Z3386⟩,⟨⟨Z620,Z5323,Z620,Z620⟩,⟨(R u84 Z1428 84),Z6060,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2266 u36 36),(R Z6907 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4524,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z882,(R Z5555 u107 107),Z882,Z882⟩,⟨Z1729,Z6366,Z1729,Z1729⟩,⟨Z2738,(R Z7333 u28 28),Z2738,Z2738⟩⟩,⟨⟨(R u71 Z326 71),(R Z4817 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1088,Z5770,Z1088,Z1088⟩,⟨Z1921,Z6520,Z1921,Z1921⟩,⟨(R u57 Z3020 57),(R Z7745 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z487,(R (R Z5053 u63 63) u127 127),Z487,Z487⟩,⟨(R u121 Z1265 121),(R (R (R (R Z5868 u63 63) u115 115) u124 124) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2089 57),Z6708,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3445⟩,⟨⟨Z657,(R Z5382 u107 107),Z657,Z657⟩,⟨Z1490,Z6114,Z1490,Z1490⟩,⟨Z2334,Z6978,Z2334,Z2334⟩,Z3824⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R Z4644 u124 124),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R Z942 u20 20),(R (R Z5583 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1789 u36 36),Z6406,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u126 Z2818 126),(R Z7528 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4863 u115 115),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1129,(R Z5792 u107 107),Z1129,Z1129⟩,⟨Z1966,(R Z6558 u28 28),Z1966,Z1966⟩,⟨(R u126 Z3200 126),Z7793,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z525,Z5227,Z525,Z525⟩,⟨Z1328,Z5982,Z1328,Z1328⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6825,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3521⟩,⟨⟨(R u7 Z725 7),(R (R Z5415 u120 120) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1580,Z6166,Z1580,Z1580⟩,⟨(R Z2427 u63 63),(R Z7043 u28 28),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4092,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z742 71),Z5423,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1590,Z6184,Z1590,Z1590⟩,⟨(R (R Z2450 u107 107) u127 127),Z7095,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4672 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z997 84),(R Z5608 u107 107),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u100 Z1845 100),Z6418,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨Z2832,Z7567,Z2832,Z2832⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4868 u107 107),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u7 Z1141 7),(R (R Z5799 u107 107) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1975 u110 110),Z6572,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R (R (R Z3315 u120 120) u124 124) u127 127)⟩,⟨⟨(R Z545 u107 107),(R Z5259 u107 107),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1340 u94 94),(R Z5992 u28 28),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R Z2183 u110 110),(R Z6844 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u80 Z799 80),(R Z5473 u107 107),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1639,Z6232,Z1639,Z1639⟩,⟨(R u80 Z2499 80),Z7144,(R u80 Z2499 80),(R u80 Z2499 80)⟩⟩,⟨⟨Z289,(R (R (R Z4729 u63 63) u124 124) u127 127),Z289,Z289⟩,⟨(R u116 (R u84 Z1014 84) 116),(R (R (R Z5652 u63 63) u124 124) u127 127),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R u116 (R u100 Z1861 100) 116),(R Z6456 u28 28),(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),Z7639,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z436,(R Z4899 u124 124),Z436,Z436⟩,⟨Z1177,(R (R Z5829 u115 115) u120 120),Z1177,Z1177⟩,⟨(R u71 Z2013 71),Z6616,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3357⟩,⟨⟨(R u80 Z583 80),(R (R Z5297 u63 63) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1386,Z6028,Z1386,Z1386⟩,⟨Z2243,Z6892,Z2243,Z2243⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4367 u63 63) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u1 Z827 1),(R (R (R Z5508 u63 63) u124 124) u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1692 65),Z6282,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2625,Z7258,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4783 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1064,(R (R (R Z5752 u63 63) u124 124) u127 127),Z1064,Z1064⟩,⟨Z1899,Z6498,Z1899,Z1899⟩,⟨(R u121 Z2957 121),Z7704,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z473,Z5002,Z473,Z473⟩,⟨(R u84 Z1220 84),(R (R (R Z5852 u63 63) u124 124) u127 127),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2055 u36 36),Z6664,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3415⟩,⟨⟨Z631,(R (R Z5351 u63 63) u127 127),Z631,Z631⟩,⟨(R Z1443 u124 124),Z6076,(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u100 Z2283 100),Z6918,(R u100 Z2283 100),(R u100 Z2283 100)⟩,Z3732⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4592 u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),(R Z5563 u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 Z1740 100),Z6378,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2749,Z7367,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z331 71),Z4827,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1105,(R (R Z5777 u114 114) u124 124),Z1105,Z1105⟩,⟨Z1928,(R Z6534 u28 28),Z1928,Z1928⟩,⟨(R u57 Z3034 57),(R Z7760 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z492,Z5197,Z492,Z492⟩,⟨(R u121 Z1276 121),Z5954,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2117 121),(R Z6738 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3489⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5389 u63 63) u107 107) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1553,Z6126,Z1553,Z1553⟩,⟨(R Z2345 u110 110),(R Z6995 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3984⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4192,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z749 71),(R Z5441 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1602 u127 127),(R Z6194 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2454,Z7109,Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4702 u115 115) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1001 84),Z5628,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1849 100),Z6428,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2850 u63 63),(R Z7588 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4872 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1148 7),(R (R (R Z5805 u107 107) u114 114) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1984 7),Z6582,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3320⟩,⟨⟨Z555,Z5273,Z555,Z555⟩,⟨Z1355,Z6000,Z1355,Z1355⟩,⟨Z2191,Z6853,Z2191,Z2191⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4284,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u80 Z803 80),(R Z5486 u124 124),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u80 Z1649 80),Z6244,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u57 Z2509 57),Z7203,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z293,Z4734,Z293,Z293⟩,⟨Z1023,(R Z5717 u107 107),Z1023,Z1023⟩,⟨(R u100 Z1866 100),Z6466,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u57 Z2945 57),Z7656,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z452,(R (R (R Z4903 u63 63) u124 124) u127 127),Z452,Z452⟩,⟨Z1197,(R Z5833 u124 124),Z1197,Z1197⟩,⟨(R u71 Z2021 71),Z6630,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3375⟩,⟨⟨(R u80 Z591 80),(R Z5308 u124 124),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨Z1391,Z6046,Z1391,Z1391⟩,⟨Z2249,Z6896,Z2249,Z2249⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4396,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u65 Z849 65),(R (R Z5520 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1700 65),Z6352,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2631,Z7269,Z2631,Z2631⟩⟩,⟨⟨(R u7 Z317 7),(R Z4797 u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1073,(R (R Z5756 u107 107) u115 115),Z1073,Z1073⟩,⟨Z1905,Z6506,Z1905,Z1905⟩,⟨(R u121 Z2961 121),(R Z7736 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z480,(R (R Z5020 u63 63) u127 127),Z480,Z480⟩,⟨Z1235,(R (R (R Z5860 u114 114) u120 120) u124 124),Z1235,Z1235⟩,⟨(R u100 Z2067 100),Z6680,(R u100 Z2067 100),(R u100 Z2067 100)⟩,Z3424⟩,⟨⟨Z644,(R (R Z5372 u63 63) u127 127),Z644,Z644⟩,⟨Z1461,Z6090,Z1461,Z1461⟩,⟨Z2308,Z6950,Z2308,Z2308⟩,Z3754⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4616 u107 107) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z907,(R (R (R Z5576 u63 63) u114 114) u127 127),Z907,Z907⟩,⟨(R u100 Z1753 100),Z6386,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2766,(R Z7491 u28 28),Z2766,Z2766⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4837 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1118,(R (R Z5781 u115 115) u124 124),Z1118,Z1118⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6544 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7772,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z503,Z5212,Z503,Z503⟩,⟨Z1288,Z5962,Z1288,Z1288⟩,⟨(R Z2131 u107 107),Z6761,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3500⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5399,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1558,Z6134,Z1558,Z1558⟩,⟨Z2402,(R Z7000 u28 28),Z2402,Z2402⟩,Z4012⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4220 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u80 Z788 80),(R Z5462 u124 124),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1606,Z6208,Z1606,Z1606⟩,⟨(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R Z7129 u28 28),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u16 16) u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z267,(R Z4709 u120 120),Z267,Z267⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5641 u114 114) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u100 Z1853 100),Z6436,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R (R Z2874 u115 115) u120 120),(R Z7592 u28 28),(R (R Z2874 u115 115) u120 120),(R (R Z2874 u115 115) u120 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4881 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1163 71),(R (R (R (R Z5810 u63 63) u107 107) u115 115) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1992 7),Z6590,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3324⟩,⟨⟨Z574,(R (R Z5283 u107 107) u124 124),Z574,Z574⟩,⟨Z1361,Z6008,Z1361,Z1361⟩,⟨Z2198,Z6882,Z2198,Z2198⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4316,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u80 Z807 80),(R (R Z5494 u114 114) u115 115),(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R Z1654 u94 94),(R Z6254 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u57 Z2522 57),Z7232,(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z297,(R Z4749 u124 124),Z297,Z297⟩,⟨Z1046,(R (R Z5731 u63 63) u127 127),Z1046,Z1046⟩,⟨Z1879,Z6476,Z1879,Z1879⟩,⟨(R u121 Z2949 121),Z7686,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z459,Z4941,Z459,Z459⟩,⟨(R Z1204 u20 20),(R (R (R Z5837 u63 63) u124 124) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2030,Z6640,Z2030,Z2030⟩,Z3382⟩,⟨⟨Z609,(R (R (R Z5312 u63 63) u124 124) u127 127),Z609,Z609⟩,⟨(R u84 Z1422 84),Z6054,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2258,Z6903,Z2258,Z2258⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4418 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z864,(R Z5542 u107 107),Z864,Z864⟩,⟨Z1706,Z6360,Z1706,Z1706⟩,⟨Z2731,Z7320,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z322 71),(R Z4811 u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1077,(R (R (R Z5760 u63 63) u107 107) u127 127),Z1077,Z1077⟩,⟨Z1914,Z6514,Z1914,Z1914⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7742 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z484,(R (R Z5041 u63 63) u127 127),Z484,Z484⟩,⟨(R u57 Z1245 57),(R (R (R Z5865 u63 63) u115 115) u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2080 u120 120),Z6698,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3430⟩,⟨⟨Z650,Z5378,Z650,Z650⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6102,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6971,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3821⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4634,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R Z938 u20 20),(R (R (R Z5580 u63 63) u115 115) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1779,Z6400,Z1779,Z1779⟩,⟨Z2771,Z7513,Z2771,Z2771⟩⟩,⟨⟨(R u7 Z341 7),Z4860,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1126 u94 94),(R (R Z5786 u120 120) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1954,(R Z6552 u28 28),Z1954,Z1954⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7788,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z517,(R Z5220 u124 124),Z517,Z517⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5976,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2151,Z6814,Z2151,Z2151⟩,Z3506⟩,⟨⟨(R u7 Z720 7),(R (R Z5410 u115 115) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1577 u63 63),Z6150,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2423,Z7035,Z2423,Z2423⟩,Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4236 u115 115),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u80 Z795 80),(R Z5468 u115 115),(R u80 Z795 80),(R u80 Z795 80)⟩,⟨(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),Z6218,(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160),(R (R (R (R Z1630 u16 16) u30 30) u64 64) u160 160)⟩,⟨Z2488,(R Z7133 u28 28),Z2488,Z2488⟩⟩,⟨⟨Z271,(R (R Z4719 u63 63) u127 127),Z271,Z271⟩,⟨(R u84 Z1010 84),(R (R (R Z5646 u63 63) u115 115) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u100 Z1857 100),Z6448,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2888,Z7601,Z2888,Z2888⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4892 u114 114) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5815 u63 63) u107 107) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1997 7),Z6602,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351⟩,⟨⟨(R u80 Z579 80),(R Z5290 u124 124),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1378,Z6016,Z1378,Z1378⟩,⟨Z2207,Z6888,Z2207,Z2207⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4340,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z811,(R (R (R Z5502 u63 63) u115 115) u127 127),Z811,Z811⟩,⟨(R u1 Z1672 1),Z6268,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z7250 u28 28),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u7 Z304 7),Z4774,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1053,(R (R Z5745 u115 115) u124 124),Z1053,Z1053⟩,⟨Z1894,Z6490,Z1894,Z1894⟩,⟨(R u121 Z2953 121),(R Z7694 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z465,(R Z4964 u124 124),Z465,Z465⟩,⟨(R u84 Z1209 84),(R Z5848 u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2045,Z6652,Z2045,Z2045⟩,Z3388⟩,⟨⟨Z621,(R Z5325 u124 124),Z621,Z621⟩,⟨(R u84 Z1431 84),(R Z6062 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2267 u36 36),Z6909,(R Z2267 u36 36),(R Z2267 u36 36)⟩,Z3696⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4548 u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z884,(R (R Z5557 u107 107) u124 124),Z884,Z884⟩,⟨(R Z1734 u36 36),Z6368,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z7334,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u71 Z327 71),Z4819,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z5771 u120 120),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1922,Z6522,Z1922,Z1922⟩,⟨(R u57 Z3021 57),(R Z7750 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z488,(R (R Z5054 u120 120) u124 124),Z488,Z488⟩,⟨(R u121 Z1268 121),(R (R Z5869 u120 120) u124 124),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2095 57),Z6713,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3446⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R Z5383 u107 107),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),Z6118,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2336,(R Z6982 u28 28),Z2336,Z2336⟩,Z3854⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4645 u63 63) u127 127),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z943,(R (R Z5584 u120 120) u124 124),Z943,Z943⟩,⟨(R Z1790 u36 36),Z6408,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2821 u114 114) u120 120),Z7535,(R (R Z2821 u114 114) u120 120),(R (R Z2821 u114 114) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z4864,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1132 7),(R (R Z5794 u107 107) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1969,(R Z6560 u28 28),Z1969,Z1969⟩,⟨(R u126 Z3201 126),Z7795,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z540,Z5231,Z540,Z540⟩,⟨(R Z1336 u94 94),Z5984,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z6839 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3522⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z5416 u63 63) u120 120) u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1581,Z6168,Z1581,Z1581⟩,⟨Z2429,Z7044,Z2429,Z2429⟩,Z4064⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39713 ok39713)
