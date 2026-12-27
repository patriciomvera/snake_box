import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s39920 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 122055857782806) (lf 57349)) (node (lf 10805829783) (lf 15301640199) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 116555346772026) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025113761) (lf 1103509462121775126) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 13490004101) (lf 3359091) (lf 104465416306736) (lf 13490004101)) (node (lf 15369347237) (lf 8265105198911463276568) (lf 15369347237) (lf 15369347237)) (node (lf 40136939708425) (lf 112163608428616) (lf 40136939708425) (lf 40136939708425)) (node (lf 136904835916005) (lf 1103486373450989606) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11879587985) (lf 819754097556504628) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 94566456573996) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972619) (lf 9150593986731289870426) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 1130525565414785092) (lf 8121147447) (lf 8121147447))) (node (node (lf 6715326495144419672198) (lf 1035933476472012864) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499191) (lf 9150449851752004452406) (lf 1499191) (lf 1499191)) (node (lf 1108007568553951382) (lf 1103464381473275916) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 8560172030501967134728) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1335429) (lf 3211591) (lf 855771894828744736) (lf 1335429)) (node (lf 53330676293649) (lf 1106026) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 123153758814266) (lf 5033730115) (lf 5033730115)) (node (lf 15504023779) (lf 1130531060154433562) (lf 15504023779) (lf 15504023779))) (node (node (lf 9887797121270128132100) (lf 3383707) (lf 122058542137406) (lf 9887797121270128132100)) (node (lf 88859811120685952352403462) (lf 1035911484293300248) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114362699776136) (lf 126457259802696) (lf 114362699776136) (lf 114362699776136)) (node (lf 876621) (lf 1103478677137915946) (lf 876621) (lf 876621))) (node (node (lf 12013723795) (lf 98965107228724) (lf 12013723795) (lf 12013723795)) (node (lf 7449468971) (lf 8412580087702768582708) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 126458870415456) (lf 123709085556881) (lf 123709085556881)) (node (lf 206716307161192) (lf 1130525565817438282) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10805780631) (lf 13422911560) (lf 10805780631) (lf 10805780631)) (node (lf 1499289) (lf 117659958689846) (lf 1499289) (lf 1499289)) (node (lf 9224371956382669815962) (lf 1130514566540247052) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211543) (lf 8560027917512914272268) (lf 3211543) (lf 3211543)))) (node (node (node (lf 2483101701) (lf 3391829) (lf 8560081973902582349860) (lf 2483101701)) (node (lf 123708011454617) (lf 774702705905336344) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571876035) (lf 900825487046672448) (lf 125907571876035) (lf 125907571876035)) (node (lf 13134550210374361710628) (lf 16442982432) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1187979) (lf 810731505138958360) (lf 14898937926) (lf 1187979)) (node (lf 15637815461) (lf 981879282807029804) (lf 15637815461) (lf 15637815461)) (node (lf 8043708269824413548682) (lf 13691240524) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407076245678) (lf 1103489672657010736) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235091) (lf 100064618692662) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622125) (lf 8486511179185817124916) (lf 35737416622125) (lf 35737416622125)) (node (lf 14430150867) (lf 1117019159881777254) (lf 14430150867) (lf 14430150867)) (node (lf 1810621) (lf 1130531064717836382) (lf 1810621) (lf 1810621))) (node (node (lf 14698111123) (lf 14228185172) (lf 14698111123) (lf 14698111123)) (node (lf 12953559213) (lf 126456051843126) (lf 12953559213) (lf 12953559213)) (node (lf 69825498701903) (lf 1130494775867523092) (lf 69825498701903) (lf 69825498701903)) (node (lf 3178789) (lf 91269397528596) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3375457) (lf 909818389160575014) (lf 13221798021)) (node (lf 12013887651) (lf 7527136356769936703512) (lf 12013887651) (lf 12013887651)) (node (lf 8412670170696942895236) (lf 8486511185782886891584) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 108203214782563847118798918) (lf 134701180829732) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1140957193) (lf 83572212711448) (lf 1140957193) (lf 1140957193)) (node (lf 90068884532267570048622602) (lf 9150503889449974857772) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 990904631520952460) (lf 981902374967394390) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023603) (lf 1130514569895690302) (lf 2023603) (lf 2023603))) (node (node (lf 30238247673875) (lf 119856096297018) (lf 30238247673875) (lf 30238247673875)) (node (lf 3959873587) (lf 1026920777309962294) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1130500272620437512) (lf 121510330671253) (lf 121510330671253)) (node (lf 3260675) (lf 87970057289736) (lf 3260675) (lf 3260675))) (node (node (lf 990895282853200020) (lf 1035947770123173978) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705567) (lf 105560230330426) (lf 69823216705567) (lf 69823216705567)) (node (lf 122610245099727) (lf 1130491477466808342) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211569) (lf 6272631657866327261206) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3244351) (lf 747682205236772890) (lf 548869)) (node (lf 12819095707) (lf 1117018060974129252) (lf 12819095707) (lf 12819095707)) (node (lf 17248559295) (lf 1008923970718318650) (lf 17248559295) (lf 17248559295)) (node (lf 1153045214564942032) (lf 1130493676758532122) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 221195) (lf 3252619) (lf 122057602613296) (lf 221195)) (node (lf 99517413499013) (lf 8265123213309972791320) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874309) (lf 954873080621727816) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257865) (lf 137999849930790) (lf 15638257865) (lf 15638257865))) (node (node (lf 1543675923) (lf 918833289090400308) (lf 1543675923) (lf 1543675923)) (node (lf 846773498580123812) (lf 7084369478396991160372) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1712209) (lf 1035947768177016922) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 134704133701702) (lf 7986798679) (lf 7986798679))) (node (node (lf 7896026205551422750854) (lf 12886007872) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11437512784544503578646) (lf 8412616117599299239990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1794139) (lf 1103472078054785036) (lf 1794139) (lf 1794139)) (node (lf 3260685) (lf 1071931485487415304) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1335431) (lf 3342663) (lf 10737991712) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 9060728938) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 125352782102586) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 1130494776672829472) (lf 15504007331) (lf 15504007331))) (node (node (lf 13758734477) (lf 3539327) (lf 936856480001867844) (lf 13758734477)) (node (lf 15503581351) (lf 83571340296216) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 116561923440716) (lf 1663051) (lf 1663051)) (node (lf 630829) (lf 138000118366250) (lf 630829) (lf 630829))) (node (node (lf 7748434236364146507923) (lf 864791193073483830) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702699) (lf 864790092957876276) (lf 11879702699) (lf 11879702699)) (node (lf 941365585509941392) (lf 1117015861346893920) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16712130793) (lf 16443375696) (lf 16712130793) (lf 16712130793))) (node (node (lf 10268876937) (lf 1026932874287022156) (lf 10268876937) (lf 10268876937)) (node (lf 2039989) (lf 981884781439172662) (lf 2039989) (lf 2039989)) (node (lf 1810651) (lf 1130525561656688652) (lf 1810651) (lf 1810651)) (node (lf 3326231) (lf 8560081960708442816524) (lf 3326231) (lf 3326231)))) (node (node (node (lf 2483200005) (lf 3359063) (lf 122056797306916) (lf 2483200005)) (node (lf 2617548835) (lf 98966247473176) (lf 2617548835) (lf 2617548835)) (node (lf 117111747322053) (lf 8265096213702441074752) (lf 117111747322053) (lf 117111747322053)) (node (lf 1099005867797004452) (lf 1130531060557086752) (lf 1099005867797004452) (lf 1099005867797004452))) (node (node (lf 1695889) (lf 83572212318232) (lf 1071978764487606342) (lf 1695889)) (node (lf 1450121) (lf 94566456180780) (lf 1450121) (lf 1450121)) (node (lf 981897982089117834) (lf 125358553464916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974931) (lf 1130514568956166192) (lf 974931) (lf 974931))) (node (node (lf 10268876933) (lf 1116992772206690358) (lf 10268876933) (lf 10268876933)) (node (lf 1369121227842879504) (lf 126455917625396) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14698602707) (lf 16644030584) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 76974940848136) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 12684894363) (lf 981902375571374166) (lf 12684894363) (lf 12684894363)) (node (lf 1548461) (lf 100064014712886) (lf 1548461) (lf 1548461)) (node (lf 69825364451407) (lf 1103486372243030036) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162407) (lf 107762072190996) (lf 3162407) (lf 3162407)))) (node (node (node (lf 188423) (lf 3514795) (lf 8781559997477323096102) (lf 188423)) (node (lf 55528894275619) (lf 8412580072309605793816) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 125357211287616) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870068535266394278) (lf 1130517866685792292) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 2214731785) (lf 83572212875288) (lf 2214731785) (lf 2214731785)) (node (lf 95669055742090) (lf 8486484153190006341676) (lf 95669055742090) (lf 95669055742090)) (node (lf 5436465223) (lf 9150593984532266614870) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 16845881406) (lf 1859795) (lf 1859795))) (node (node (lf 47832446984211) (lf 9060565050) (lf 47832446984211) (lf 47832446984211)) (node (lf 12148170899) (lf 1116992771199549494) (lf 12148170899) (lf 12148170899)) (node (lf 9003002017000365523092) (lf 137997836664840) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3350935) (lf 747672309632122888) (lf 3350935) (lf 3350935))) (node (node (lf 1302559) (lf 14630838362) (lf 1302559) (lf 1302559)) (node (lf 96114251522628260181950494) (lf 981894675969933370) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1008928926708973726) (lf 1103478675795738646) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3375413) (lf 96767089967126) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 8781587012478017601562) (lf 286731)) (node (lf 14966841503) (lf 15436144742) (lf 14966841503) (lf 14966841503)) (node (lf 106115557105825) (lf 1008926169741606970) (lf 106115557105825) (lf 106115557105825)) (node (lf 1153045214564843680) (lf 1103486372645683226) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 1269899) (lf 3449251) (lf 936853181466984510) (lf 1269899)) (node (lf 8412526040113556504708) (lf 119856968712216) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12101532530700077023300) (lf 9150566955237920948296) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 16712016073) (lf 1130517866820010022) (lf 16712016073) (lf 16712016073))) (node (node (lf 3422740499) (lf 1026919677798285319) (lf 3422740499) (lf 3422740499)) (node (lf 846773498580074636) (lf 864790088797077556) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 101553310987325458780586000) (lf 119855224012890) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 16712130775) (lf 138003608223814) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143619768329) (lf 105562445430848) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819292311) (lf 8412634131997808754742) (lf 12819292311) (lf 12819292311)) (node (lf 1558297154224275482) (lf 1103475376589717516) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 8781587002582412951560) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597579) (lf 3162443) (lf 127554087092256) (lf 1597579)) (node (lf 123705863954585) (lf 16644104312) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613893) (lf 868410) (lf 1613893) (lf 1613893)) (node (lf 57731139264549) (lf 1103486373048336416) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 385041) (lf 9060171787) (lf 8560226106682844512324) (lf 385041)) (node (lf 1368229) (lf 810742498040643628) (lf 1368229) (lf 1368229)) (node (lf 58829979639883) (lf 1026932872340865100) (lf 58829979639883) (lf 58829979639883)) (node (lf 69826438324303) (lf 16443064362) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46732801122323) (lf 918834388602028086) (lf 46732801122323) (lf 46732801122323)) (node (lf 11745452199) (lf 8412634130898297126964) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1117018059967381604) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 1130531063778312272) (lf 2105595) (lf 2105595))) (node (node (lf 50029859659795) (lf 13690830859) (lf 50029859659795) (lf 50029859659795)) (node (lf 1116998272919437464) (lf 123157516910646) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 14832804045) (lf 1103464382010146836) (lf 14832804045) (lf 14832804045)) (node (lf 3244315) (lf 114358605185036) (lf 3244315) (lf 3244315)))) (node (node (node (lf 10000343173) (lf 3359067) (lf 8781415882289246978086) (lf 10000343173)) (node (lf 6644097059) (lf 819738702179123224) (lf 6644097059) (lf 6644097059)) (node (lf 125907571875973) (lf 8265105220901695832128) (lf 125907571875973) (lf 125907571875973)) (node (lf 1892455) (lf 1103475378200330276) (lf 1892455) (lf 1892455))) (node (node (lf 1302663) (lf 963853892201398296) (lf 122059750096976) (lf 1302663)) (node (lf 1044931881714614408) (lf 105564659515436) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 44535388921869) (lf 14227947604) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 16845766704) (lf 2023669) (lf 2023669))) (node (node (lf 117108257235077) (lf 105562176487482) (lf 117108257235077) (lf 117108257235077)) (node (lf 106114751783085) (lf 12080627764) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 1130485978969063432) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 6124994647185017716744) (lf 17248821441) (lf 17248821441))) (node (node (lf 10805747853) (lf 1035945571099918422) (lf 10805747853) (lf 10805747853)) (node (lf 35738356244511) (lf 900825483422728250) (lf 35738356244511) (lf 35738356244511)) (node (lf 105784551419033653416149022) (lf 1130514567077117972) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3309863) (lf 122055723565076) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1237127) (lf 3178857) (lf 127554489745446) (lf 1237127)) (node (lf 11611185315) (lf 864774699795087384) (lf 11611185315) (lf 11611185315)) (node (lf 98530627489893313900199942) (lf 126456722931776) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720846502) (lf 1103509463061299236) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 5436088337) (lf 1026915282369413164) (lf 5436088337) (lf 5436088337)) (node (lf 26941055131685) (lf 1026915280154820652) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1035945569153761366) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 1130531062570352702) (lf 2040053) (lf 2040053))) (node (node (lf 84023517546408279848181766) (lf 1105978) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 7822284278442500816950) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 1130517864806744072) (lf 47834326425623) (lf 47834326425623)) (node (lf 3514795) (lf 7010528434717234380808) (lf 3514795) (lf 3514795))) (node (node (lf 6375612447) (lf 119855828156506) (lf 6375612447) (lf 6375612447)) (node (lf 105565935485086) (lf 109959619084346) (lf 105565935485086) (lf 105565935485086)) (node (lf 1843297) (lf 134700241305622) (lf 1843297) (lf 1843297)) (node (lf 3506485) (lf 8191210135125922136086) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522881) (lf 91270202834976) (lf 77978150488493595035746308)) (node (lf 53328528793625) (lf 126452897923174) (lf 53328528793625) (lf 53328528793625)) (node (lf 141300197630113) (lf 14630469690) (lf 141300197630113) (lf 141300197630113)) (node (lf 7181492323) (lf 1130514567479771162) (lf 7181492323) (lf 7181492323))) (node (node (lf 9887652990688889487364) (lf 3187075) (lf 1071961172301365310) (lf 9887652990688889487364)) (node (lf 10846928735012479320070) (lf 8486529178191163850776) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 114912455598217) (lf 1026930673317609544) (lf 114912455598217) (lf 114912455598217)) (node (lf 7181459499) (lf 1103509463195516966) (lf 7181459499) (lf 7181459499))) (node (node (lf 10403094675) (lf 12080021511) (lf 10403094675) (lf 10403094675)) (node (lf 4228259887) (lf 7379562419573154644020) (lf 4228259887) (lf 4228259887)) (node (lf 114912858317001) (lf 1026943867457142880) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577650871) (lf 138004682096710) (lf 16577650871) (lf 16577650871))) (node (node (lf 88520954929301) (lf 1035937874518523976) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499317) (lf 116560447045686) (lf 1499317) (lf 1499317)) (node (lf 9224371956933029675210) (lf 1103486371706159116) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178773) (lf 82472767504396) (lf 3178773) (lf 3178773)))) (node (node (node (lf 7158066364012550996100) (lf 3178833) (lf 7010528450110397169700) (lf 7158066364012550996100)) (node (lf 12953329809) (lf 136348502573176) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 136347898544186) (lf 55531042054213) (lf 55531042054213)) (node (lf 7047258181) (lf 137999447277600) (lf 7047258181) (lf 7047258181))) (node (node (lf 385055) (lf 1105931) (lf 1044946171204288582) (lf 385055)) (node (lf 1368201) (lf 819749697295401004) (lf 1368201) (lf 1368201)) (node (lf 99740291233317385855918090) (lf 126457528238156) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 13503516619794991923246) (lf 1130531061228175402) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10182836929063844724740) (lf 981884783653765174) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 16040452263) (lf 117659824472116) (lf 16040452263) (lf 16040452263)) (node (lf 5704933395) (lf 1117018060370149476) (lf 5704933395) (lf 5704933395)) (node (lf 2105565) (lf 16443572328) (lf 2105565) (lf 2105565))) (node (node (lf 10404368998033136959498) (lf 963886877550231636) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1414164371814629418) (lf 125356540198966) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690034775) (lf 1130491477332590612) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 82473304375316) (lf 3178785) (lf 3178785)))) (node (node (node (lf 11074117765) (lf 3277151) (lf 8191210143922015158310) (lf 11074117765)) (node (lf 15235063971) (lf 83569997725720) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 8265123235300205346880) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365607) (lf 1103486373316771876) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1695903) (lf 981868290979348504) (lf 130857453863016) (lf 1695903)) (node (lf 58827831877675) (lf 8043699245025388494892) (lf 58827831877675) (lf 58827831877675)) (node (lf 121510062301381) (lf 8412697199984778100822) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007219) (lf 1103512762401538096) (lf 2007219) (lf 2007219))) (node (node (lf 14295670933) (lf 116557292929082) (lf 14295670933) (lf 14295670933)) (node (lf 864788446912544912) (lf 954863182198292534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 1130493675550572552) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 82472499068936) (lf 3195139) (lf 3195139))) (node (node (lf 12684796045) (lf 1117010364392734806) (lf 12684796045) (lf 12684796045)) (node (lf 69823350956079) (lf 981890277923356730) (lf 69823350956079) (lf 69823350956079)) (node (lf 123710025195735) (lf 1103509461987557396) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244331) (lf 6493974572352735019030) (lf 3244331) (lf 3244331)))) (node (node (node (lf 9739988966106397196292) (lf 3244399) (lf 7010555475006696325162) (lf 9739988966106397196292)) (node (lf 125905692565667) (lf 8043699234030272217112) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217821735768159698950) (lf 105561572851776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500755017) (lf 1103475378334548006) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 11879456909) (lf 11543085067) (lf 11879456909) (lf 11879456909)) (node (lf 3020251173) (lf 126455380754476) (lf 3020251173) (lf 3020251173)) (node (lf 7449862223) (lf 14362329174) (lf 7449862223) (lf 7449862223)) (node (lf 2023543) (lf 138001863196740) (lf 2023543) (lf 2023543))) (node (node (lf 118208171548823) (lf 9329164346) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 8412580088802280210486) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672278) (lf 1103509461182251016) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 8560145008904202862600) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 1117015861950873696) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 112157300195386) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457250336) (lf 1130517865746268182) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424567) (lf 999881586957139990) (lf 3424567) (lf 3424567)))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 127553416003606) (lf 90117)) (node (lf 12819112095) (lf 15301927012) (lf 12819112095) (lf 12819112095)) (node (lf 12953575613) (lf 14227767354) (lf 12953575613) (lf 12953575613)) (node (lf 141302345490593) (lf 1130531059885998102) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 13490135177) (lf 3391859) (lf 107763951239216) (lf 13490135177)) (node (lf 12148056197) (lf 8412679151501408124952) (lf 12148056197) (lf 12148056197)) (node (lf 57729796874311) (lf 8412670170690432434248) (lf 57729796874311) (lf 57729796874311)) (node (lf 15638257893) (lf 1130507971215212582) (lf 15638257893) (lf 15638257893))) (node (node (lf 14027071633) (lf 98965106671668) (lf 14027071633) (lf 14027071633)) (node (lf 103915728511147) (lf 136350985551916) (lf 103915728511147) (lf 103915728511147)) (node (lf 16040714443) (lf 1008926171754922074) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 1103509465208782916) (lf 8523800679) (lf 8523800679))) (node (node (lf 7895918115861830975622) (lf 105562176831552) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 30239992635415) (lf 864791192469504054) (lf 30239992635415) (lf 30239992635415)) (node (lf 135254360342678) (lf 1130485979237498892) (lf 135254360342678) (lf 135254360342678)) (node (lf 3178765) (lf 936823494653034504) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1597573) (lf 3227975) (lf 104464342564896) (lf 1597573)) (node (lf 10625612834976808763408) (lf 868363) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 5033746499) (lf 125351439925306) (lf 5033746499) (lf 5033746499)) (node (lf 15369789635) (lf 1130534358689366042) (lf 15369789635) (lf 15369789635))) (node (node (lf 11611021453) (lf 3408255) (lf 127556100358206) (lf 11611021453)) (node (lf 12282290339) (lf 126454038577176) (lf 12282290339) (lf 12282290339)) (node (lf 1044949476249731208) (lf 13422641224) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 876589) (lf 1130500274902138922) (lf 876589) (lf 876589))) (node (node (lf 14161207443) (lf 98965375664180) (lf 14161207443) (lf 14161207443)) (node (lf 4228243495) (lf 8486367063997741006900) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 15033253984) (lf 123709085524113) (lf 123709085524113)) (node (lf 25233924214) (lf 1103509465611436106) (lf 25233924214) (lf 25233924214))) (node (node (lf 10268893321) (lf 1117002667811340360) (lf 10268893321) (lf 10268893321)) (node (lf 2039991) (lf 963870384271835190) (lf 2039991) (lf 2039991)) (node (lf 15101305051) (lf 1130517865075179532) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7010528436916257636364) (lf 3227927) (lf 3227927)))) (node (node (node (lf 4630585349) (lf 3424597) (lf 104464611000356) (lf 4630585349)) (node (lf 123708011454609) (lf 94568200896536) (lf 123708011454609) (lf 123708011454609)) (node (lf 117111747289283) (lf 8486421113790339317824) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108474425541) (lf 16845635616) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1187975) (lf 819738704125280280) (lf 15570108486) (lf 1187975)) (node (lf 1351817) (lf 1035922479140782124) (lf 1351817) (lf 1351817)) (node (lf 927853687049044106) (lf 117661971955796) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040706222) (lf 1130511270421233712) (lf 16040706222) (lf 16040706222))) (node (node (lf 12147925139) (lf 100062672109579) (lf 12147925139) (lf 12147925139)) (node (lf 35737416605713) (lf 123157382692916) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698586323) (lf 16643981418) (lf 14698586323) (lf 14698586323)) (node (lf 1153058959936684220) (lf 1130534363252768862) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 981871590588432522) (lf 14227767307) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1581245) (lf 1035927978309894198) (lf 1581245) (lf 1581245)) (node (lf 69825498701855) (lf 1130496974890811412) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195173) (lf 93468420816916) (lf 3195173) (lf 3195173)))) (node (node (node (lf 7231862348606289805445) (lf 3408225) (lf 11140644902) (lf 7231862348606289805445)) (node (lf 15235113123) (lf 7822284261949826400280) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172895966150788) (lf 123158187999296) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 108203214755541699262988326) (lf 137999715713060) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 2214731789) (lf 10201653272) (lf 2214731789) (lf 2214731789)) (node (lf 90068884532267569981440010) (lf 116559775957036) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 990906280989720716) (lf 8412724221582542372950) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2056419) (lf 1103496270666399806) (lf 2056419) (lf 2056419))) (node (node (lf 47830433718291) (lf 123154362794042) (lf 47830433718291) (lf 47830433718291)) (node (lf 3959840803) (lf 1035927976698921014) (lf 3959840803) (lf 3959840803)) (node (lf 1098999269653364932) (lf 1103486371437723656) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3285391) (lf 8191075019440519381000) (lf 3285391) (lf 3285391))) (node (node (lf 990895282853200012) (lf 1035947767908483083) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 96111964126363120197550110) (lf 12885426234) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122610245099679) (lf 1130493676490096662) (lf 122610245099679) (lf 122610245099679)) (node (lf 3244337) (lf 90170020102166) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 286727) (lf 3277119) (lf 8191102050933888303130) (lf 286727)) (node (lf 14966579355) (lf 125353386295396) (lf 14966579355) (lf 14966579355)) (node (lf 106115691323553) (lf 1026938369496236090) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976714698912) (lf 1130494776270176282) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 352267) (lf 3375481) (lf 127555160834096) (lf 352267)) (node (lf 125906229502117) (lf 8412697165899917639704) (lf 125906229502117) (lf 125906229502117)) (node (lf 44535120437257) (lf 117661166649416) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835899593) (lf 1103492970520854566) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 963869285364187188) (lf 1812111379) (lf 1812111379)) (node (lf 792728653582860428) (lf 819754095341912116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750412361) (lf 126458467762266) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986798647) (lf 138002668585030) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 1116998269764829248) (lf 1253401) (lf 1253401)) (node (lf 11437512780695877238806) (lf 109963377180726) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 52232909905947) (lf 1130493675819008012) (lf 52232909905947) (lf 52232909905947)) (node (lf 3293453) (lf 111059801817096) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1597575) (lf 3408201) (lf 999887084515278880) (lf 1597575)) (node (lf 12953329823) (lf 8456585227) (lf 12953329823) (lf 12953329823)) (node (lf 14161633475) (lf 126450951569466) (lf 14161633475) (lf 14161633475)) (node (lf 1035953273856082082) (lf 1130496975696117792) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 7527046280383705464964) (lf 83571943604235) (lf 13153910852) (lf 7527046280383705464964)) (node (lf 15503646887) (lf 136349643374616) (lf 15503646887) (lf 15503646887)) (node (lf 50032947060803) (lf 8265105227498765598796) (lf 50032947060803) (lf 50032947060803)) (node (lf 1957999) (lf 1130514568553513002) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 864791188308672523) (lf 1220629) (lf 1220629)) (node (lf 11879702695) (lf 8412616116499787612212) (lf 11879702695) (lf 11879702695)) (node (lf 1008921229322190992) (lf 126459138850916) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018089) (lf 16846028880) (lf 17249018089) (lf 17249018089))) (node (node (lf 10805780617) (lf 1035940073541779532) (lf 10805780617) (lf 10805780617)) (node (lf 1581209) (lf 119858981978166) (lf 1581209) (lf 1581209)) (node (lf 15101305045) (lf 1103509461450686476) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 8560145011103226118156) (lf 3490073) (lf 3490073)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 127554355527716) (lf 4630814725)) (node (lf 2885984291) (lf 819738698957897752) (lf 2885984291) (lf 2885984291)) (node (lf 125907840344261) (lf 954868681233039424) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003056068993060733092) (lf 1130534359092019232) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1302667) (lf 864774700667502616) (lf 122059347443786) (lf 1302667)) (node (lf 1908913) (lf 8412580083304722071596) (lf 1908913) (lf 1908913)) (node (lf 1679437) (lf 9150611997831264501844) (lf 1679437) (lf 1679437)) (node (lf 974899) (lf 1103496269726875696) (lf 974899) (lf 974899))) (node (node (lf 12147957909) (lf 100064618856502) (lf 12147957909) (lf 12147957909)) (node (lf 1369129474381430800) (lf 12080463924) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14430134467) (lf 1130480481410842632) (lf 14430134467) (lf 14430134467)) (node (lf 1720444884563509310) (lf 6493920521460625080328) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10403094669) (lf 1008923973335646294) (lf 10403094669) (lf 10403094669)) (node (lf 1564735) (lf 136351656640566) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 1130507970007253012) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211559) (lf 9932685332) (lf 3211559) (lf 3211559)))) (node (node (node (lf 319495) (lf 3539297) (lf 114360350015526) (lf 319495)) (node (lf 55528894341157) (lf 8486367048604578218008) (lf 55528894341157) (lf 55528894341157)) (node (lf 56630151028807) (lf 9150611986836148224064) (lf 56630151028807) (lf 56630151028807)) (node (lf 1071984270166999206) (lf 16443015204) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 3288473609) (lf 94561892663303) (lf 3288473609) (lf 3288473609)) (node (lf 94569476931722) (lf 981879283881033772) (lf 94569476931722) (lf 94569476931722)) (node (lf 6376005711) (lf 125358687682646) (lf 6376005711) (lf 6376005711)) (node (lf 1859763) (lf 1103503967247908926) (lf 1859763) (lf 1859763))) (node (node (lf 47832447049751) (lf 7114014731) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388643) (lf 100064014319670) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653250196) (lf 1103492968507588616) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3416479) (lf 7453232278088559411208) (lf 3416479) (lf 3416479))) (node (node (lf 2214846491) (lf 14630871130) (lf 2214846491) (lf 2214846491)) (node (lf 864796144030826654) (lf 1035937872303685690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1008928926708908190) (lf 1130500273559961622) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391797) (lf 7231979443291280621590) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 286739) (lf 3408193) (lf 127553684439066) (lf 286739)) (node (lf 8191210140627843104918) (lf 15435874315) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953460897) (lf 1026940568519524410) (lf 12953460897) (lf 12953460897)) (node (lf 1153045214430625952) (lf 1130507970409906202) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 1400971) (lf 3473785) (lf 12751257662) (lf 1400971)) (node (lf 1368103) (lf 981868290106933272) (lf 1368103) (lf 1368103)) (node (lf 12101532526851584983048) (lf 8412724213885960978504) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 1117020816129425608) (lf 16443031590) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 5570224147) (lf 1026919680147488820) (lf 5570224147) (lf 5570224147)) (node (lf 1433647) (lf 98963160514612) (lf 1433647) (lf 1433647)) (node (lf 12396576851988690042896) (lf 136354072559706) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 134705744511046) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143619751945) (lf 954873081225707592) (lf 18143619751945) (lf 18143619751945)) (node (lf 12282290327) (lf 8486421108292781178934) (lf 12282290327) (lf 12282290327)) (node (lf 1558295504352788506) (lf 1130496974353940492) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3260687) (lf 122054918258696) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335443) (lf 3195211) (lf 130852622024736) (lf 1335443)) (node (lf 123708011454623) (lf 16644137080) (lf 123708011454623) (lf 123708011454623)) (node (lf 55530236715075) (lf 136347495776314) (lf 55530236715075) (lf 55530236715075)) (node (lf 6778806341) (lf 1130507970812559392) (lf 6778806341) (lf 6778806341))) (node (node (lf 647185) (lf 105562176487435) (lf 122058944790596) (lf 647185)) (node (lf 11208532105) (lf 98967589650476) (lf 11208532105) (lf 11208532105)) (node (lf 58829979607107) (lf 125358016593996) (lf 58829979607107) (lf 58829979607107)) (node (lf 69826438324271) (lf 16845717546) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 29138736029701) (lf 963870384875814966) (lf 29138736029701) (lf 29138736029701)) (node (lf 12819226795) (lf 918833287144243252) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 125352782151780) (lf 5839167571) (lf 5839167571)) (node (lf 2056413) (lf 1103512764549021776) (lf 2056413) (lf 2056413))) (node (node (lf 50031738740763) (lf 13691347020) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638576115755) (lf 1008906380545622070) (lf 34638576115755) (lf 34638576115755)) (node (lf 1810645) (lf 1130485979774369812) (lf 1810645) (lf 1810645)) (node (lf 3277083) (lf 122055186694156) (lf 3277083) (lf 3277083)))) (node (node (node (lf 11074084997) (lf 3391835) (lf 96768163708966) (lf 11074084997)) (node (lf 11208532131) (lf 100065759117336) (lf 11208532131) (lf 11208532131)) (node (lf 125908377247941) (lf 963875880487796800) (lf 125908377247941) (lf 125908377247941)) (node (lf 61029942616135) (lf 1130496975964553252) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1433735) (lf 963853892469833752) (lf 127557308317776) (lf 1433735)) (node (lf 1400875) (lf 8412616112101741101100) (lf 1400875) (lf 1400875)) (node (lf 114912724082885) (lf 116556689129556) (lf 114912724082885) (lf 114912724082885)) (node (lf 2056437) (lf 1130525564072607792) (lf 2056437) (lf 2056437))) (node (node (lf 117110136316053) (lf 105557411708939) (lf 117110136316053) (lf 117110136316053)) (node (lf 12953460909) (lf 864791188308705334) (lf 12953460909) (lf 12953460909)) (node (lf 1744981) (lf 1130488177992351752) (lf 1744981) (lf 1744981)) (node (lf 141303889002688) (lf 6493929528659879837704) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 12684894357) (lf 1035945568885194763) (lf 12684894357) (lf 12684894357)) (node (lf 69823350956091) (lf 918839882200645690) (lf 69823350956091) (lf 69823350956091)) (node (lf 105785658228184424664121374) (lf 1103496267847827476) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3326247) (lf 127553281785876) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1368199) (lf 3228009) (lf 130853024677926) (lf 1368199)) (node (lf 12148056227) (lf 109961363914776) (lf 12148056227) (lf 12148056227)) (node (lf 98531217785703672605851654) (lf 1035933475868033088) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1130531060825522212) (lf 1908841) (lf 1908841))) (node (node (lf 5436219409) (lf 1035922479140667399) (lf 5436219409) (lf 5436219409)) (node (lf 26941055131661) (lf 125355869110316) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 126458199326806) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 1103512763341062206) (lf 2007269) (lf 2007269))) (node (node (lf 84023517546408279781031942) (lf 136348502523962) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 169328347856932) (lf 7896071254737473241142) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232641372183) (lf 16442785800) (lf 52232641372183) (lf 52232641372183)) (node (lf 3547567) (lf 93467615510536) (lf 3547567) (lf 3547567))) (node (node (lf 2080595991) (lf 119856096591962) (lf 2080595991) (lf 2080595991)) (node (lf 864796144030826654) (lf 981896874993221690) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 53332689952801) (lf 137998776188950) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522869) (lf 8560145016600784257046) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1106053) (lf 3547567) (lf 8191102054232423186464) (lf 1106053)) (node (lf 53330676293663) (lf 126452293746699) (lf 53330676293663) (lf 53330676293663)) (node (lf 9445602264933595480224) (lf 119855223881786) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6913024067) (lf 1130517866014703642) (lf 6913024067) (lf 6913024067))) (node (node (lf 9887797105876965343236) (lf 3219847) (lf 111063425695806) (lf 9887797105876965343236)) (node (lf 10847144907794593103878) (lf 1026904285038542872) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 128106595131529) (lf 125357748158536) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 1130531060959739942) (lf 7181262891) (lf 7181262891))) (node (node (lf 12013707411) (lf 12080701492) (lf 12013707411) (lf 12013707411)) (node (lf 7449485359) (lf 7896071253637961613364) (lf 7449485359) (lf 7449485359)) (node (lf 123709085573321) (lf 125359358771296) (lf 123709085573321) (lf 123709085573321)) (node (lf 1117028512710705334) (lf 1130517869235929162) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 84122774184073) (lf 13422362631) (lf 84122774184073) (lf 84122774184073)) (node (lf 1581239) (lf 954863185017077814) (lf 1581239) (lf 1581239)) (node (lf 9224371956933029675162) (lf 1130507969470382092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195157) (lf 87970325725196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1089541) (lf 3211601) (lf 8560054952304818077732) (lf 1089541)) (node (lf 15100813457) (lf 7895981166252251250712) (lf 15100813457) (lf 15100813457)) (node (lf 55531042086981) (lf 8486403099391829803072) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1130514567882424352) (lf 7047258149) (lf 7047258149))) (node (node (lf 647199) (lf 136348502523915) (lf 1071967769371164742) (lf 647199)) (node (lf 1908903) (lf 100067101294636) (lf 1908903) (lf 1908903)) (node (lf 99740291233317385788735498) (lf 13691076684) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503584176538181550126) (lf 1103512761998884906) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10182981044251920580612) (lf 1008906381149601846) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16040583343) (lf 963869284760207412) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 15435907174) (lf 6107619411) (lf 6107619411)) (node (lf 2105533) (lf 16846225512) (lf 2105533) (lf 2105533))) (node (node (lf 10404369013426501148682) (lf 1026937272333533268) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1414164371814629402) (lf 9150611981338590085174) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 53332690034767) (lf 1103472078591655956) (lf 53332690034767) (lf 53332690034767)) (node (lf 3211553) (lf 6493974571253223391252) (lf 3211553) (lf 3211553)))) (node (node (node (lf 13221601413) (lf 3293535) (lf 8560145025396877279270) (lf 13221601413)) (node (lf 11476983971) (lf 10201022488) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167502018) (lf 981890278997311552) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 56631493189671) (lf 1130507971080994852) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1695919) (lf 1008889888475185176) (lf 8781695136252470034526) (lf 1695919)) (node (lf 32438747488291) (lf 8412634126500250615852) (lf 32438747488291) (lf 32438747488291)) (node (lf 114912724033677) (lf 981902373625217110) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056439) (lf 1130534360165761072) (lf 2056439) (lf 2056439))) (node (node (lf 117110136283269) (lf 117656804573242) (lf 117110136283269) (lf 117110136283269)) (node (lf 1466419) (lf 963870381587251254) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 1130494775062216712) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3219847) (lf 84671522357256) (lf 3219847) (lf 3219847))) (node (node (lf 14832279693) (lf 117656804900950) (lf 14832279693) (lf 14832279693)) (node (lf 34638576148527) (lf 1008911876090232890) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025195679) (lf 1130531059751780372) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260715) (lf 7010483406417541988374) (lf 3260715) (lf 3260715)))) (node (node (node (lf 79791760533807327459983364) (lf 3285391) (lf 8560081977201117233194) (lf 79791760533807327459983364)) (node (lf 125906229436579) (lf 112160387203096) (lf 125906229436579) (lf 125906229436579)) (node (lf 1646665) (lf 136352327729216) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 1130496976098770982) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 14026940557) (lf 11543863340) (lf 14026940557) (lf 14026940557)) (node (lf 26941055082509) (lf 1035922480751755308) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027448523) (lf 1117010363788755030) (lf 14027448523) (lf 14027448523)) (node (lf 8523817079) (lf 1130517868833275972) (lf 8523817079) (lf 8523817079))) (node (node (lf 118209782161559) (lf 963875882433953856) (lf 118209782161559) (lf 118209782161559)) (node (lf 12148170901) (lf 8486367065097252634678) (lf 12148170901) (lf 12148170901)) (node (lf 12618104419007622332438) (lf 1130531058946473992) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 882780298453483528) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 123154363039840) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 13690830906) (lf 175926223028272) (lf 175926223028272)) (node (lf 193520556703776) (lf 16442900502) (lf 193520556703776) (lf 193520556703776)) (node (lf 3473719) (lf 111060741341206) (lf 3473719) (lf 3473719)))))) (node (node (node (node (node (lf 155653) (lf 3522875) (lf 130851950936086) (lf 155653)) (node (lf 14966595743) (lf 15301640203) (lf 14966595743) (lf 14966595743)) (node (lf 12953575601) (lf 116556688949306) (lf 12953575601) (lf 12953575601)) (node (lf 123709890896033) (lf 1130534358420930582) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379382255801213173892) (lf 3424627) (lf 11811733552) (lf 7379382255801213173892)) (node (lf 15369412773) (lf 117657945423896) (lf 15369412773) (lf 15369412773)) (node (lf 44535120453641) (lf 116561655005256) (lf 44535120453641) (lf 44535120453641)) (node (lf 136904835915977) (lf 1130511269750145062) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 14027202705) (lf 864790093830291508) (lf 14027202705) (lf 14027202705)) (node (lf 97318390292621) (lf 11543756844) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 125358956118106) (lf 16040845519) (lf 16040845519)) (node (lf 8523800663) (lf 1130534361507938372) (lf 8523800663) (lf 8523800663))) (node (node (lf 7896026202252887867526) (lf 105560230330379) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 34638307581975) (lf 7896107283534492270646) (lf 34638307581975) (lf 34638307581975)) (node (lf 135254830145686) (lf 1130488178260787212) (lf 135254830145686) (lf 135254830145686)) (node (lf 3195149) (lf 9127378952) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138823) (lf 3260743) (lf 8560145022098342395936) (lf 1138823)) (node (lf 10625756950164884619280) (lf 1138794) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13624713411) (lf 15301640250) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 1103472079396962336) (lf 15369789603) (lf 15369789603))) (node (node (lf 11610988677) (lf 3441023) (lf 130854635290686) (lf 11610988677)) (node (lf 15503515811) (lf 1035911485635477528) (lf 15503515811) (lf 15503515811)) (node (lf 127556839309448) (lf 136352864600136) (lf 127556839309448) (lf 127556839309448)) (node (lf 827469) (lf 1130507971483648042) (lf 827469) (lf 827469))) (node (node (lf 12013756563) (lf 100064618299446) (lf 12013756563) (lf 12013756563)) (node (lf 7449468967) (lf 864790091615698996) (lf 7449468967) (lf 7449468967)) (node (lf 1008921229322191048) (lf 136354475212896) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 25233924200) (lf 1130531063375659082) (lf 25233924200) (lf 25233924200))) (node (node (lf 88520954912905) (lf 109960223506504) (lf 88520954912905) (lf 88520954912905)) (node (lf 1581237) (lf 8265123229802647207990) (lf 1581237) (lf 1581237)) (node (lf 14832853205) (lf 16442818572) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 8560054939110678544396) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1409392645) (lf 3490133) (lf 11006427172) (lf 1409392645)) (node (lf 8265006124671624741008) (lf 8486313005409049673752) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 125907840311491) (lf 112163071557696) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108474179749) (lf 1130525562998865952) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1302673) (lf 819738704393715736) (lf 15972810822) (lf 1302673)) (node (lf 1908901) (lf 94565114003500) (lf 1908901) (lf 1908901)) (node (lf 981897982156300426) (lf 119860995244116) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 131407076245678) (lf 134701986136112) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 14295408787) (lf 100064887128118) (lf 14295408787) (lf 14295408787)) (node (lf 11215908654132681342992) (lf 125356405981236) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14295916739) (lf 1032298) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 1103512766159634536) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805797013) (lf 1117009264881107028) (lf 10805797013) (lf 10805797013)) (node (lf 12685058221) (lf 12214681654) (lf 12685058221) (lf 12685058221)) (node (lf 52232909938767) (lf 1103478675661520916) (lf 52232909938767) (lf 52232909938767)) (node (lf 3227941) (lf 855765297758978068) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3440993) (lf 999890383050162214) (lf 1105927)) (node (lf 8338730055520019054755) (lf 8043645190834743672856) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8412670172896167501956) (lf 1008911878103760960) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 131407277777063) (lf 1130514568150859812) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 3288473613) (lf 1116976279532273688) (lf 3288473613) (lf 3288473613)) (node (lf 783720904639398026) (lf 8486466138791496826924) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 1008923971389489238) (lf 1695823) (lf 1695823)) (node (lf 2056403) (lf 1130517868430622782) (lf 2056403) (lf 2056403))) (node (node (lf 30238650343447) (lf 126453166161978) (lf 30238650343447) (lf 30238650343447)) (node (lf 3959840787) (lf 100062672142390) (lf 3959840787) (lf 3959840787)) (node (lf 1098999269653364884) (lf 1130507969201946632) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3293443) (lf 90169080578056) (lf 3293443) (lf 3293443))) (node (node (lf 990895282450497676) (lf 1035947770391609434) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 96114251527134608856825886) (lf 1116998268757737530) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1008928926708973774) (lf 1130494776001740822) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3260721) (lf 91269531746326) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 548871) (lf 3309887) (lf 104463939911706) (lf 548871)) (node (lf 12819095703) (lf 126453166194790) (lf 12819095703) (lf 12819095703)) (node (lf 12953559217) (lf 14362001466) (lf 12953559217) (lf 12953559217)) (node (lf 1153045214564941984) (lf 1130496975293464602) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 614411) (lf 3408249) (lf 130853695766576) (lf 614411)) (node (lf 125905692565637) (lf 8486484142194890063896) (lf 125905692565637) (lf 125905692565637)) (node (lf 57729259970569) (lf 8412697192288196706376) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712016101) (lf 1130514568285077542) (lf 16712016101) (lf 16712016101))) (node (node (lf 5570207763) (lf 963869285632622644) (lf 5570207763) (lf 5570207763)) (node (lf 846773498580123788) (lf 100067638165556) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53331750395977) (lf 1035947769519194202) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986667575) (lf 2007110) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143619768341) (lf 105562176995392) (lf 18143619768341) (lf 18143619768341)) (node (lf 12282388631) (lf 9150485880549023481910) (lf 12282388631) (lf 12282388631)) (node (lf 52232909840411) (lf 1103473177566429196) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 114358336749576) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1204363) (lf 3457353) (lf 114359947362336) (lf 1204363)) (node (lf 15100813471) (lf 9329164394) (lf 15100813471) (lf 15100813471)) (node (lf 15235375299) (lf 15435874362) (lf 15235375299) (lf 15235375299)) (node (lf 1876069) (lf 1103478676466827296) (lf 1876069) (lf 1876069))) (node (node (lf 139271) (lf 94567060045835) (lf 1044942872669372484) (lf 139271)) (node (lf 8486322024707295297670) (lf 10201579544) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 58829979623499) (lf 117661435084876) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826438324327) (lf 1103496269324222506) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 29138736029715) (lf 864791193341919286) (lf 29138736029715) (lf 29138736029715)) (node (lf 12819243183) (lf 109963242962996) (lf 12819243183) (lf 12819243183)) (node (lf 1008921229322158224) (lf 1035953267077333092) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1153058410315284712) (lf 1130525566220091472) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 720660063086346376) (lf 13690830855) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 2040001) (lf 981884782781349942) (lf 2040001) (lf 2040001)) (node (lf 15101305037) (lf 1130531059214909452) (lf 15101305037) (lf 15101305037)) (node (lf 3162395) (lf 9395814412) (lf 3162395) (lf 3162395)))) (node (node (node (lf 78582687194285503361908741) (lf 3424599) (lf 765703200816054310) (lf 78582687194285503361908741)) (node (lf 2886000675) (lf 7084369463003828371480) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 116561118134336) (lf 125908377215173) (lf 125908377215173)) (node (lf 1099004218327990436) (lf 1103473179177041956) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 1433739) (lf 900803497418096664) (lf 127556905664586) (lf 1433739)) (node (lf 15637815433) (lf 8486367059599694495788) (lf 15637815433) (lf 15637815433)) (node (lf 44535388921925) (lf 1026937271729553492) (lf 44535388921925) (lf 44535388921925)) (node (lf 679987) (lf 1130517867491098672) (lf 679987) (lf 679987))) (node (node (lf 14295441557) (lf 100064887291958) (lf 14295441557) (lf 14295441557)) (node (lf 1369129474381414416) (lf 98964503085108) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14430134419) (lf 1130484879457419272) (lf 14430134419) (lf 14430134419)) (node (lf 17249018081) (lf 81372987424776) (lf 17249018081) (lf 17249018081))) (node (node (lf 12684845205) (lf 1008923970718318603) (lf 12684845205) (lf 12684845205)) (node (lf 35738356244535) (lf 12214845494) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364418639) (lf 134700107087892) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227943) (lf 111060607123476) (lf 3227943) (lf 3227943)))) (node (node (node (lf 581639) (lf 3391845) (lf 8781587019075087368230) (lf 581639)) (node (lf 10773132750418740527108) (lf 864774698452910104) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 56630687899719) (lf 1026926276613275712) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108013067185963174) (lf 16845668388) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 5435957257) (lf 918828891043889196) (lf 5435957257) (lf 5435957257)) (node (lf 95668988559498) (lf 119858310889516) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449747535) (lf 9150611998930776129622) (lf 7449747535) (lf 7449747535)) (node (lf 1728691) (lf 1130525565012131902) (lf 1728691) (lf 1728691))) (node (node (lf 84022336846697872777953286) (lf 9329000506) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282388627) (lf 7379562420672666271798) (lf 12282388627) (lf 12282388627)) (node (lf 1761367) (lf 1130514566271811592) (lf 1761367) (lf 1761367)) (node (lf 3449251) (lf 91268592222216) (lf 3449251) (lf 3449251))) (node (node (lf 2214846487) (lf 1117012563415990362) (lf 2214846487) (lf 2214846487)) (node (lf 105565935550638) (lf 109958276907066) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926440472734) (lf 1130507970141470742) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3424565) (lf 855766397270605846) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 90170691190816) (lf 548883)) (node (lf 1318945) (lf 15436177510) (lf 1318945) (lf 1318945)) (node (lf 17248559281) (lf 1035947767908483130) (lf 17248559281) (lf 17248559281)) (node (lf 6913040483) (lf 1130511268944838682) (lf 6913040483) (lf 6913040483))) (node (node (lf 1663115) (lf 3506553) (lf 999903577189695550) (lf 1663115)) (node (lf 56628540137507) (lf 123155503644696) (lf 56628540137507) (lf 56628540137507)) (node (lf 12101532530700077023240) (lf 123158724870216) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 7449960523) (lf 16845684774) (lf 7449960523) (lf 7449960523))) (node (node (lf 5570256915) (lf 1026919677798285323) (lf 5570256915) (lf 5570256915)) (node (lf 3288719403) (lf 12080070708) (lf 3288719403) (lf 3288719403)) (node (lf 12396644407632502292496) (lf 14630764634) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16577781975) (lf 138004279394374) (lf 16577781975) (lf 16577781975))) (node (node (lf 1261021641035644936) (lf 963880280480464968) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 105015642742935) (lf 112162400469046) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066907) (lf 1103478675124649996) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293455) (lf 127552476479496) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597587) (lf 3260747) (lf 6272640672762163413028) (lf 1597587)) (node (lf 12953329817) (lf 1032199) (lf 12953329817) (lf 12953329817)) (node (lf 46734412161093) (lf 8456585274) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778806309) (lf 1103489671583268896) (lf 6778806309) (lf 6778806309))) (node (node (lf 385035) (lf 117656804573195) (lf 127556503011396) (lf 385035)) (node (lf 1450151) (lf 8043600165833586163756) (lf 1450151) (lf 1450151)) (node (lf 99739700883462732043010058) (lf 1026932873683042380) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438291535) (lf 1130525563669954602) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 46730922074117) (lf 963870385144250422) (lf 46730922074117) (lf 46730922074117)) (node (lf 16040452267) (lf 112162266251316) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 136354743648356) (lf 6107603027) (lf 6107603027)) (node (lf 2056381) (lf 1130534362313244752) (lf 2056381) (lf 2056381))) (node (node (lf 50031738707987) (lf 1117004866834595916) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638576050203) (lf 8486529194683838267446) (lf 34638576050203) (lf 34638576050203)) (node (lf 1810637) (lf 1130488178797658132) (lf 1810637) (lf 1810637)) (node (lf 3293467) (lf 127552744914956) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13221568645) (lf 3440987) (lf 855775193363628070) (lf 13221568645)) (node (lf 11476967587) (lf 819738703521300504) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289221) (lf 117660629778496) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029942616103) (lf 1103478676735262756) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1695879) (lf 981868287690473479) (lf 130855843250256) (lf 1695879)) (node (lf 32438747504683) (lf 109962706092076) (lf 32438747504683) (lf 32438747504683)) (node (lf 114912724082829) (lf 136353669906516) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007267) (lf 1103509463866605616) (lf 2007267) (lf 2007267))) (node (node (lf 12147925125) (lf 105562444922938) (lf 12147925125) (lf 12147925125)) (node (lf 11879686289) (lf 900819985864540214) (lf 11879686289) (lf 11879686289)) (node (lf 186922681647172) (lf 1130491476527284232) (lf 186922681647172) (lf 186922681647172)) (node (lf 3162371) (lf 7010438362724686807048) (lf 3162371) (lf 3162371))) (node (node (lf 14832378005) (lf 1035945571368353878) (lf 14832378005) (lf 14832378005)) (node (lf 35738356211759) (lf 954868679756480570) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424395685918) (lf 1130517865612050452) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3162411) (lf 130851816718356) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1122313) (lf 3309929) (lf 8560289140584953397286) (lf 1122313)) (node (lf 15369281699) (lf 900803496814116888) (lf 15369281699) (lf 15369281699)) (node (lf 98531217821732469624815622) (lf 12885770304) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1103512761596231716) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9731940489) (lf 94567328989228) (lf 9731940489) (lf 9731940489)) (node (lf 3288703019) (lf 9150611975841031946284) (lf 3288703019) (lf 3288703019)) (node (lf 6375989319) (lf 1035945570495938646) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 1130534361105285182) (lf 2007253) (lf 2007253))) (node (node (lf 100615582834835) (lf 136348770959418) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856916) (lf 8043645207327418089526) (lf 169328347856916) (lf 169328347856916)) (node (lf 65426780905495) (lf 16845438984) (lf 65426780905495) (lf 65426780905495)) (node (lf 3383707) (lf 96766150443016) (lf 3383707) (lf 3383707))) (node (node (lf 4228112411) (lf 1035951068658057312) (lf 4228112411) (lf 4228112411)) (node (lf 105015575691422) (lf 1026932871938015290) (lf 105015575691422) (lf 105015575691422)) (node (lf 193520556818512) (lf 1130514567211335702) (lf 193520556818512) (lf 193520556818512)) (node (lf 3359031) (lf 107762206408726) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1138821) (lf 3227973) (lf 7674638256163890004000) (lf 1138821)) (node (lf 35736342700049) (lf 126453166358630) (lf 35736342700049) (lf 35736342700049)) (node (lf 1597507) (lf 123152416636986) (lf 1597507) (lf 1597507)) (node (lf 6913024035) (lf 16845586458) (lf 6913024035) (lf 6913024035))) (node (node (lf 81000834017446539126980612) (lf 3416479) (lf 114361960628286) (lf 81000834017446539126980612)) (node (lf 10847144912192639614982) (lf 125354526933016) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035209) (lf 9150611991234194735176) (lf 128107132035209) (lf 128107132035209)) (node (lf 61030076604459) (lf 1103512761730449446) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161191059) (lf 12080021515) (lf 14161191059) (lf 14161191059)) (node (lf 3154468903) (lf 8043645206227906461748) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556937) (lf 9150612004428334268512) (lf 123709085556937) (lf 123709085556937)) (node (lf 2039929) (lf 16443326538) (lf 2039929) (lf 2039929))) (node (node (lf 10268893333) (lf 13422878792) (lf 10268893333) (lf 10268893333)) (node (lf 12953510041) (lf 8043744286519220420662) (lf 12953510041) (lf 12953510041)) (node (lf 9224371956933029609626) (lf 1130511268005314572) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3277077) (lf 7010501415318493364236) (lf 3277077) (lf 3277077)))) (node (node (node (lf 872488965) (lf 3342673) (lf 7010555471708161441828) (lf 872488965)) (node (lf 15101075617) (lf 8043555118842196099096) (lf 15101075617) (lf 15101075617)) (node (lf 97926681115943860034904130) (lf 900825485704495168) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 57731139018789) (lf 1103496268653133856) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 647215) (lf 774702708119928856) (lf 13959299142) (lf 647215)) (node (lf 1450149) (lf 864785690750566444) (lf 1450149) (lf 1450149)) (node (lf 120410416455883) (lf 1117004865827848268) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040902862) (lf 1130534359763107882) (lf 16040902862) (lf 16040902862))) (node (node (lf 10268876947) (lf 1026920779659116598) (lf 10268876947) (lf 10268876947)) (node (lf 8781505959783715651750) (lf 981883681927544884) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5839151171) (lf 136354877866086) (lf 5839151171) (lf 5839151171)) (node (lf 2007261) (lf 16443621486) (lf 2007261) (lf 2007261))) (node (node (lf 85232590957989897410068490) (lf 1035944471588290644) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1414164371814563866) (lf 1026920779055136822) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 69825498701915) (lf 1130493676355878932) (lf 69825498701915) (lf 69825498701915)) (node (lf 3244321) (lf 87970862596116) (lf 3244321) (lf 3244321)))) (node (node (node (lf 11074183301) (lf 3318163) (lf 8781505954281794551846) (lf 11074183301)) (node (lf 12013854883) (lf 83571339903000) (lf 12013854883) (lf 12013854883)) (node (lf 7822338331541218279556) (lf 119859653066816) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 61029808136231) (lf 1103489671851704356) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 7600842271574581133446) (lf 1026904286984699928) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 90067113590792198824411146) (lf 918828889097732140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 990906280989769924) (lf 119861129461846) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2023651) (lf 1130511271360757822) (lf 2023651) (lf 2023651))) (node (node (lf 7822230218758660702340) (lf 117657073008698) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 981884780365168694) (lf 3691421747) (lf 3691421747)) (node (lf 186922681532436) (lf 1130496974085505032) (lf 186922681532436) (lf 186922681532436)) (node (lf 3227907) (lf 6493974564656153624584) (lf 3227907) (lf 3227907))) (node (node (lf 846764701211852940) (lf 117657073336406) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705591) (lf 1026926274868150330) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025162959) (lf 1130534358286712852) (lf 123710025162959) (lf 123710025162959)) (node (lf 3309867) (lf 720658408449245206) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9740205138888510980100) (lf 3309935) (lf 11409080362) (lf 9740205138888510980100)) (node (lf 12148121765) (lf 8043735262827291246616) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453701) (lf 12885934144) (lf 44535120453701) (lf 44535120453701)) (node (lf 1621353597059760200) (lf 1103478676869480486) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 10805715081) (lf 1116987274916986924) (lf 10805715081) (lf 10805715081)) (node (lf 3288703013) (lf 11543593004) (lf 3288703013) (lf 3288703013)) (node (lf 14966989007) (lf 8412724223781565628506) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 16443277380) (lf 8121147495) (lf 8121147495))) (node (node (lf 118209782145171) (lf 963875882702389312) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148056213) (lf 864791191127326774) (lf 12148056213) (lf 12148056213)) (node (lf 135254830145746) (lf 1130534357481406472) (lf 135254830145746) (lf 135254830145746)) (node (lf 3260681) (lf 7674728314962298044424) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1035953265466703879) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 112158642372666) (lf 175926223028256) (lf 175926223028256)) (node (lf 123710025212113) (lf 16845553686) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 114359276273686) (lf 3522871) (lf 3522871)))))) (node (node (node (node (node (lf 286725) (lf 3211583) (lf 8560289131788860375062) (lf 286725)) (node (lf 10671579287) (lf 15301959780) (lf 10671579287) (lf 10671579287)) (node (lf 12953575585) (lf 981902372551442490) (lf 12953575585) (lf 12953575585)) (node (lf 141302345375905) (lf 1130491477735243802) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 106507) (lf 3506547) (lf 114361021104176) (lf 106507)) (node (lf 15369281669) (lf 963853891597418520) (lf 15369281669) (lf 15369281669)) (node (lf 57729259986953) (lf 9150539933640156676168) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712016103) (lf 134701315047462) (lf 16712016103) (lf 16712016103))) (node (node (lf 1204243) (lf 900818890580885556) (lf 1204243) (lf 1204243)) (node (lf 95119232770189) (lf 819754092120686644) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071978771065200842) (lf 1026940570264436826) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 8523800631) (lf 138002265882694) (lf 8523800631) (lf 8523800631))) (node (node (lf 7896026205551489900678) (lf 105562445267008) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 11437512784544503578662) (lf 8043681236124437119030) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1108007568553951382) (lf 1130491476795719692) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 1044909887320539144) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1204359) (lf 3293511) (lf 107762877497376) (lf 1204359)) (node (lf 10625756967207516225552) (lf 136348770959466) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 1117018059967332410) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 1130493677161185312) (lf 15504007363) (lf 15504007363))) (node (node (lf 112711552835717) (lf 3506559) (lf 8781695118660283990078) (lf 112711552835717)) (node (lf 12282355879) (lf 10201415704) (lf 12282355879) (lf 12282355879)) (node (lf 127557309112456) (lf 13422805064) (lf 127557309112456) (lf 127557309112456)) (node (lf 827437) (lf 1130511270018580522) (lf 827437) (lf 827437))) (node (node (lf 14161240211) (lf 100064886734902) (lf 14161240211) (lf 14161240211)) (node (lf 7449600047) (lf 105565196386356) (lf 7449600047) (lf 7449600047)) (node (lf 8265082710607389065360) (lf 15033417824) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17249018103) (lf 1130534361910591562) (lf 17249018103) (lf 17249018103))) (node (node (lf 10805780629) (lf 963882479503720524) (lf 10805780629) (lf 10805780629)) (node (lf 1482905) (lf 8486484158687564480566) (lf 1482905) (lf 1482905)) (node (lf 14832853197) (lf 16845471756) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7010555458514021908492) (lf 3293463) (lf 3293463)))) (node (node (node (lf 2483134469) (lf 3539285) (lf 114360215797796) (lf 2483134469)) (node (lf 1335331) (lf 810731502924365848) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 918839885556187200) (lf 125908377182403) (lf 125908377182403)) (node (lf 1099005867797004484) (lf 1103509462792863776) (lf 1099005867797004484) (lf 1099005867797004484))) (node (node (lf 1433745) (lf 83571943882776) (lf 1044957166320730182) (lf 1433745)) (node (lf 15637717129) (lf 11543199788) (lf 15637717129) (lf 15637717129)) (node (lf 981896882577490058) (lf 123159530176596) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 138000521019440) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117110136283283) (lf 12214919222) (lf 117110136283283) (lf 117110136283283)) (node (lf 1369129474381430828) (lf 1026919679543509044) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 14295916691) (lf 136347898544234) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 1130534363923857512) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10805797005) (lf 116557293273172) (lf 10805797005) (lf 10805797005)) (node (lf 1548469) (lf 1116992771199942710) (lf 1548469) (lf 1548469)) (node (lf 69825364451415) (lf 1130500273425743892) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260709) (lf 104463537258516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 73735) (lf 3490145) (lf 8560199068592405823526) (lf 73735)) (node (lf 1351717) (lf 8265006119719660945432) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 1026926275271098432) (lf 56629748359235) (lf 56629748359235)) (node (lf 1108016365787996386) (lf 1103496268921569316) (lf 1108016365787996386) (lf 1108016365787996386))) (node (node (lf 5435957261) (lf 83571944439832) (lf 5435957261) (lf 5435957261)) (node (lf 783720904639398026) (lf 117659287601196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436465227) (lf 123159664394326) (lf 5436465227) (lf 5436465227)) (node (lf 2056371) (lf 16443228222) (lf 2056371) (lf 2056371))) (node (node (lf 47832447000599) (lf 7114014727) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148170915) (lf 12214288438) (lf 12148170915) (lf 12148170915)) (node (lf 1098995421161226388) (lf 1103489669972656136) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3318163) (lf 6272640657369000624136) (lf 3318163) (lf 3318163))) (node (node (lf 990895282853150860) (lf 119856096428122) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 96114251527134608588390430) (lf 105561572507706) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8265145767599913156766) (lf 1130496975025029142) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3309873) (lf 93468555034646) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 10335338522) (lf 155659)) (node (lf 14966579351) (lf 15435874311) (lf 14966579351) (lf 14966579351)) (node (lf 12953559201) (lf 117656200593466) (lf 12953559201) (lf 12953559201)) (node (lf 9445746397716005126304) (lf 1130500273828397082) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 1155211) (lf 3424633) (lf 107764890763326) (lf 1155211)) (node (lf 125906229436549) (lf 981868288764755992) (lf 125906229436549) (lf 125906229436549)) (node (lf 57729796874249) (lf 119860189937736) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638241481) (lf 1103496269055787046) (lf 15638241481) (lf 15638241481))) (node (node (lf 1812127763) (lf 981883684142137396) (lf 1812127763) (lf 1812127763)) (node (lf 846771849111306380) (lf 819754096684089396) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 53331750363153) (lf 14630600794) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130791) (lf 2056262) (lf 16712130791) (lf 16712130791))) (node (node (lf 13745439023113) (lf 105561572507659) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819292327) (lf 900819989488533558) (lf 12819292327) (lf 12819292327)) (node (lf 1558297154224275530) (lf 1130494775330652172) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 8560226073697495678984) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335435) (lf 3490121) (lf 122056528871456) (lf 1335435)) (node (lf 106113677910169) (lf 16643981319) (lf 106113677910169) (lf 106113677910169)) (node (lf 1017928978064244931) (lf 126452293746746) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 7047258211) (lf 1130500274231050272) (lf 7047258211) (lf 7047258211))) (node (node (lf 253969) (lf 100064618266635) (lf 114362363281476) (lf 253969)) (node (lf 11879637157) (lf 7527082324569524437036) (lf 11879637157) (lf 11879637157)) (node (lf 58829174300739) (lf 119860458373196) (lf 58829174300739) (lf 58829174300739)) (node (lf 61030076833871) (lf 1130517867088445482) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 46730922074131) (lf 900819990092513334) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040468655) (lf 900818889976905780) (lf 16040468655) (lf 16040468655)) (node (lf 1008921229187940496) (lf 15301689444) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2056411) (lf 1103509466014089296) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 13691314252) (lf 1269787) (lf 1269787)) (node (lf 2039961) (lf 1008906379203444790) (lf 2039961) (lf 2039961)) (node (lf 1843421) (lf 1130534357749841932) (lf 1843421) (lf 1843421)) (node (lf 3195163) (lf 111060070252556) (lf 3195163) (lf 3195163)))) (node (node (node (lf 9463472261) (lf 3490135) (lf 8191120071929467584550) (lf 9463472261)) (node (lf 3422871587) (lf 8264961083723387158552) (lf 3422871587) (lf 3422871587)) (node (lf 117111478853765) (lf 954868682575216704) (lf 117111478853765) (lf 117111478853765)) (node (lf 1099005867796758692) (lf 1130494776941264932) (lf 1099005867796758692) (lf 1099005867796758692))) (node (node (lf 1695883) (lf 954846692946640920) (lf 8781695125257353756746) (lf 1695883)) (node (lf 1908873) (lf 864785693569187884) (lf 1908873) (lf 1908873)) (node (lf 5436448843) (lf 126458065109076) (lf 5436448843) (lf 5436448843)) (node (lf 1666396739890462770) (lf 16443113520) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 99516071190661) (lf 105557411708935) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702701) (lf 136351522422836) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 1103464381204840456) (lf 14698569923) (lf 14698569923)) (node (lf 17249018049) (lf 6051207670890045292552) (lf 17249018049) (lf 17249018049))) (node (node (lf 14832328845) (lf 1026938371845161046) (lf 14832328845) (lf 14832328845)) (node (lf 35738356244527) (lf 1116992771602710582) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364418591) (lf 137998641971220) (lf 69825364418591) (lf 69825364418591)) (node (lf 3260711) (lf 114359142055956) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1122439) (lf 3457383) (lf 122056931524646) (lf 1122439)) (node (lf 10773348923200854310916) (lf 105563317338136) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 56630687883331) (lf 1035933474525855808) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108016365787996326) (lf 1130525563267301412) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 3288604689) (lf 963864887317676076) (lf 3288604689) (lf 3288604689)) (node (lf 1417261) (lf 981879285223211052) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1026938371241181270) (lf 5302214727) (lf 5302214727)) (node (lf 9224480056518695862450) (lf 1103509464806129726) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 84023517438318590189256710) (lf 475143) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 819754100241744018) (lf 7527136373262611120182) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 52232641470487) (lf 1103496267042521096) (lf 52232641470487) (lf 52232641470487)) (node (lf 3457285) (lf 8781397851398063046664) (lf 3457285) (lf 3457285))) (node (node (lf 4228128799) (lf 119855223881735) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550622) (lf 13422362682) (lf 105565935550622) (lf 105565935550622)) (node (lf 1004422578034032798) (lf 1130511268676403222) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3473717) (lf 104463671476246) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 548899) (lf 3506497) (lf 7010510433512864399392) (lf 548899)) (node (lf 35736342749209) (lf 1117019160485757030) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559265) (lf 119853881704506) (lf 17248559265) (lf 17248559265)) (node (lf 7181475939) (lf 137999044624410) (lf 7181475939) (lf 7181475939))) (node (node (lf 1155085) (lf 3539321) (lf 1044939574134489150) (lf 1155085)) (node (lf 56628540203047) (lf 1008889887871205400) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107132035269) (lf 8486529204579442917448) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449960491) (lf 1130525563401519142) (lf 7449960491) (lf 7449960491))) (node (node (lf 10134659219) (lf 1035926879402246196) (lf 10134659219) (lf 10134659219)) (node (lf 3288719399) (lf 98964502691892) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632502259728) (lf 1117012562812010586) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 134706147213382) (lf 16577781943) (lf 16577781943))) (node (node (lf 1261025489527685128) (lf 981894678989979720) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653868811560468630) (lf 918834387998048310) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 1130500272888872972) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326223) (lf 130851011411976) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1597603) (lf 3293515) (lf 91270471270436) (lf 1597603)) (node (lf 15100813465) (lf 1106046) (lf 15100813465) (lf 15100813465)) (node (lf 55530505183301) (lf 1032250) (lf 55530505183301) (lf 55530505183301)) (node (lf 55531981545509) (lf 1130511269347491872) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 253959) (lf 123154362793995) (lf 13556596806) (lf 253959)) (node (lf 15637815463) (lf 8412535047308448284716) (lf 15637815463) (lf 15637815463)) (node (lf 99740291179273090748661770) (lf 1035940071595622476) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438291503) (lf 1103509463463952426) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 46732801155093) (lf 981884783385329718) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819226791) (lf 116560312827956) (lf 12819226791) (lf 12819226791)) (node (lf 5704933443) (lf 15301853284) (lf 5704933443) (lf 5704933443)) (node (lf 2105589) (lf 16846143582) (lf 2105589) (lf 2105589))) (node (node (lf 10404224882845061103626) (lf 112159246762060) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 32439015923739) (lf 1026920777712959542) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 1103469879568367636) (lf 1826911) (lf 1826911)) (node (lf 3326235) (lf 6493929535256949604372) (lf 3326235) (lf 3326235)))) (node (node (node (lf 10000375941) (lf 3211615) (lf 104464745218086) (lf 10000375941)) (node (lf 12013838499) (lf 864774695634288664) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 963875881829974080) (lf 125907840311429) (lf 125907840311429)) (node (lf 57731273252903) (lf 1130500274499485732) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1433759) (lf 981868290710913048) (lf 127558247841886) (lf 1433759)) (node (lf 58827026571307) (lf 900814491930394668) (lf 58827026571307) (lf 58827026571307)) (node (lf 112713566560397) (lf 14228111444) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007251) (lf 1130531061630828592) (lf 2007251) (lf 2007251))) (node (node (lf 14295408773) (lf 109960223064122) (lf 14295408773) (lf 14295408773)) (node (lf 106114751766673) (lf 918834384642457654) (lf 106114751766673) (lf 106114751766673)) (node (lf 186922681647124) (lf 1103472077786349576) (lf 186922681647124) (lf 186922681647124)) (node (lf 3187075) (lf 7231799291609604079624) (lf 3187075) (lf 3187075))) (node (node (lf 12684894349) (lf 14362402902) (lf 12684894349) (lf 12684894349)) (node (lf 69823350956087) (lf 963875879145439290) (lf 69823350956087) (lf 69823350956087)) (node (lf 105785658223678075989245982) (lf 1130525562193559572) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3195179) (lf 84672461881366) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133852209157) (lf 3342697) (lf 8781650069469870669862) (lf 40133852209157)) (node (lf 99517413499043) (lf 7896125281440327368728) (lf 99517413499043) (lf 99517413499043)) (node (lf 98531217821735768226848774) (lf 1116998268758081600) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1130534359360454692) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 10805715085) (lf 11543830572) (lf 10805715085) (lf 10805715085)) (node (lf 24741897609229) (lf 1035922479409578028) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449731143) (lf 14362165334) (lf 7449731143) (lf 7449731143)) (node (lf 2007221) (lf 134703328313412) (lf 2007221) (lf 2007221))) (node (node (lf 118207768879251) (lf 9060728890) (lf 118207768879251) (lf 118207768879251)) (node (lf 1387137825643986964) (lf 8265006136212335362102) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 12618104422856248672326) (lf 1130525561388253192) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 104462731952136) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 15033491552) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 1035940071326974010) (lf 1581121) (lf 1581121)) (node (lf 193520556818464) (lf 1103496267982045206) (lf 193520556818464) (lf 193520556818464)) (node (lf 3408183) (lf 10066903062) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204357) (lf 3162439) (lf 96767761055776) (lf 1204357)) (node (lf 53330676293657) (lf 868359) (lf 53330676293657) (lf 53330676293657)) (node (lf 4765294659) (lf 15033172026) (lf 4765294659) (lf 4765294659)) (node (lf 7181459523) (lf 1130525562596212762) (lf 7181459523) (lf 7181459523))) (node (node (lf 9887797121270329483274) (lf 3359103) (lf 8781587032269226901566) (lf 9887797121270329483274)) (node (lf 10847144912193109417990) (lf 1026904286380720152) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 127557309112516) (lf 1026930674659786824) (lf 127557309112516) (lf 127557309112516)) (node (lf 876645) (lf 1130534359494672422) (lf 876645) (lf 876645))) (node (node (lf 10403111059) (lf 1116991672695062580) (lf 10403111059) (lf 10403111059)) (node (lf 4228243499) (lf 8265006135112823734324) (lf 4228243499) (lf 4228243499)) (node (lf 114912724066449) (lf 1026943868799320160) (lf 114912724066449) (lf 114912724066449)) (node (lf 206716307161192) (lf 16845979722) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 88520954929289) (lf 13422362635) (lf 88520954929289) (lf 88520954929289)) (node (lf 16711688375) (lf 8486466144289054965814) (lf 16711688375) (lf 16711688375)) (node (lf 9224362949183415074970) (lf 137998105100300) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3162391) (lf 90169349013516) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1409359877) (lf 3375445) (lf 96768029491236) (lf 1409359877)) (node (lf 123705863905425) (lf 8486276976612030644248) (lf 123705863905425) (lf 123705863905425)) (node (lf 117111478853827) (lf 109964048269376) (lf 117111478853827) (lf 117111478853827)) (node (lf 6778560549) (lf 1130517866417356832) (lf 6778560549) (lf 6778560549))) (node (node (lf 81605370723245044590002182) (lf 810731504870522904) (lf 1044949469739221062) (lf 81605370723245044590002182)) (node (lf 11879620745) (lf 918828887084318764) (lf 11879620745) (lf 11879620745)) (node (lf 120410282221763) (lf 136353133035596) (lf 120410282221763) (lf 120410282221763)) (node (lf 16040902830) (lf 1130507971886301232) (lf 16040902830) (lf 16040902830))) (node (node (lf 99516071190675) (lf 1035927978913873974) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 119858847760436) (lf 1450033) (lf 1450033)) (node (lf 6107586627) (lf 15436071014) (lf 6107586627) (lf 6107586627)) (node (lf 2007229) (lf 16846274670) (lf 2007229) (lf 2007229))) (node (node (lf 14698143899) (lf 14227767303) (lf 14698143899) (lf 14698143899)) (node (lf 1414162721943142426) (lf 1035927976967716918) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825498701911) (lf 1103473178103300116) (lf 69825498701911) (lf 69825498701911)) (node (lf 3277089) (lf 7010510426915794632724) (lf 3277089) (lf 3277089)))) (node (node (node (lf 13221666949) (lf 3342687) (lf 107763280150566) (lf 13221666949)) (node (lf 15235080355) (lf 7379562404179991855128) (lf 15235080355) (lf 15235080355)) (node (lf 8412634141899923931268) (lf 981890280339488832) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 65427854647335) (lf 1130511269615927332) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1187857) (lf 1035911486239457304) (lf 1187857) (lf 1187857)) (node (lf 90068884478223274941366282) (lf 112161729380396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 990906280989769868) (lf 9150566962934502342742) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2023635) (lf 138001460543550) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 119855827861562) (lf 1237015) (lf 1237015)) (node (lf 3959857203) (lf 1008906378532044854) (lf 3959857203) (lf 3959857203)) (node (lf 117112149942421) (lf 1103478674856214536) (lf 117112149942421) (lf 117112149942421)) (node (lf 3252619) (lf 7010483398720960593928) (lf 3252619) (lf 3252619))) (node (node (lf 990879889287708812) (lf 1008926169741606919) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705583) (lf 1035933474257109050) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025162911) (lf 1130488178931875862) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178801) (lf 87970996813846) (lf 3178801) (lf 3178801)))) (node (node (node (lf 9740205143287027277830) (lf 3482023) (lf 1071950177185087530) (lf 9740205143287027277830)) (node (lf 11611185285) (lf 116558433779736) (lf 11611185285) (lf 11611185285)) (node (lf 57729259987013) (lf 1116998269160849472) (lf 57729259987013) (lf 57729259987013)) (node (lf 1621361843598311496) (lf 1130500274633703462) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 14026940553) (lf 819754097288069172) (lf 14026940553) (lf 14026940553)) (node (lf 3288702989) (lf 1116987273641803820) (lf 3288702989) (lf 3288702989)) (node (lf 16040730831) (lf 123159932829786) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 16845930564) (lf 8121147479) (lf 8121147479))) (node (node (lf 118209782210711) (lf 981890277923356679) (lf 118209782210711) (lf 118209782210711)) (node (lf 9002857884217955877012) (lf 105565330604086) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122060220809366) (lf 1130484879725854732) (lf 122060220809366) (lf 122060220809366)) (node (lf 3293449) (lf 107761266884616) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 1035953267681312868) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 1026937269984591930) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 141302345490641) (lf 1130525562327777302) (lf 141302345490641) (lf 141302345490641)) (node (lf 3359035) (lf 8781587010278994346006) (lf 3359035) (lf 3359035)))))))
set_option maxRecDepth 524288 in
private def p39920 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15cc23c52318cba11ca917c03305d948b60358299231a091c751833305d948ae0e38e2ea45313dc763518b8122462a006c337001a07a4913c3f107360fd2910caf9244e2bf28eecaa3155a1ab4553400d9e7e4774006833723664882913c6ad1609489605f92238f1a1d5c3ef8348a4430c84045833705620e3c15c83ed07ea0fdc108820d244248949118d871b06362c8f28d4aa44b38bc72b8d6123ca37aa911c08b05e603948fa522189f2487e27b8f10a3bb00348e09193066e3cfc1c791dd07e948763d1816ca4371cbc27684f91d5e43f475a5219820e043c8d68e0ca42f043c8ff521580f200140b6521381e613b48c4521181320d14907c785241b226c3f0520b89f60372006c2b10019482690180bea3ff47fc05f520791121e8a902cc7d18ea1ab463852038f4648064448790a3ff1e4c8fed11b02d947ee3b387e6a3f307cc0fb8dfea3ef002423951f586364624034806d1be547ce34e8df4a3e302240458e0ca3df03cc0758d70a3db0e3c1fa51e9a3d247ac1788e0f03e637aa8f5ce0d03e6379a8f4cde303e638228f3c8990f3d46c603491b0a3cb01a402080e90322478e03c91e1817e461e8c38776801b0cdc00680730dc61b6c1c782ad0576199a8efc57302e547761018209041a08440f48ea31c1a379c75a8e2b0636022403484f901de02fc3c687570fbe0c6c1c791d987da46be1fb834a95d721ec3d9400d806646b401b80210e6a0cdc04791d706123cfc39782a307da45f41fa83f7015603640f48211041a080c26584c9057200348d78deb1bc6377c6fa8dff05e21a742c68aeaa35f01a48ec869d15fa1a74279872f235e0bc47048e6f23b7163468751af9c5e383c6b08ed3032203a48d7400d801a379a72fce5f1ab2120473151d98642022c7648e651c763c8417880ef09f24622006ce2b1d46383475a8eab01de0c6c044810f09f2163400651d784b60bb28eac65108f1474e8dd87b8a3a310141c783eca39f0e041fb9122a39b15f40c151cb862e01ac05f91890f220fdc3af83ed0f9a0e0414c51c9a31a0fdc1c083eca34346843e451918e5e46148c48f3522fe46428e3c1f302d9448e1a291230531471644c87c8a387226c3d751c18e6a0c341888093066646f28dfc311237b0954176510d89961cbc26b84d51e323c1479a806d09d2107c23e91b91e8614042f585ef0be215b488651bb9132207a8dcc4e900da07dc05f878d0f221d5c3af8839104614442dc8470906b1ebc3b1c89b0f1d00360dc87af0f661d6c3b1878f106a02fc00684b48817080c196840b07e146be087806901161cbc8d780bf05aa0b5c61a81b7182e1eb42de8757236f1ee411251af821e01a48d751b58eae1ddc03c51b38406101c1f851b1821e02fc8d7c78d0f1e1e443ab875b0ebe1ee43d787a3044a06e42dc816ea35b08248a551ab822e06028d4c299234f1e9443d87cea34b05b403c91a38f3e468644c8776a33f226c3cd51938126464a8cec4d50989445e04a9116a337071c6d751998f4e093414c91978ece1f428cac7d1017e1d9c3ca518b8e5e462a8c9c33305d1464687e8f42a31f0e4420383ec816f02e405b918d849a0a628c5c11f038546261a280bf0fbe461e44c878ca30b03cc1a287df0eae1e3405f84e91e31460e2f591818be2089a8bfc4f51e3145f6062917b818e0fd28bcd0ed0e3d452e39790f18122070a1f7c6fb21e10fb61f780d707d91ff637a84490b62158a3b9c7730ff9097e8a587fe84bb097412f86eea2ef1bc4342872ca2eb155c8b9c8450e461dc63b88894a2e3455c3bac775113d45be422835f0ee21fc41ba516d8df61d2a8a2d1450ffd45ae1ba9169911a459e44e87eaa2cb2234391476d911e1db440a83fa8eeb1dd44458722a2c71c242368576a2c31b341ba515f8df61c8a8aec2570071456e3ba881090cb17dc29988651086155a8acc8670ee2205c1fe51578e0e1d2a8aac21f07f9454e3ba881107f9454640887f591421fd28a7c6f50a8216cc0a685648fdb1fb41fe876d1029453644f914b91421fa28a4c35d06e9451e0b38388910b221436748439122210a3d5c7710f5521464508850a28b228444551438eda1fe41c451418aee44fe41f88499142212289ec8910fd944ee38681670af144e61e1874285cb0ccc172513786620b9a89ac5f50a5f223c44888648a4b1494064852ea2671bcc32351318e0e0f5c1c3512f8a661552896c01f006a1172895ccbf0cea32e2894cf8d09063e12893c00700020c5c14d91258692448e3e4912191321f7a88fc3c10e85069603780fd034a021288ec825223721ec3d25119840a17aa12cc0cf01aa00e212bc25704b21bba88bc501099144562c490fd21fd444e2d684e2a22313f4296510f82020d62886c4710a22442e40f9109913220e2883c32f0d8916162c286df0afd441639887330c25440e30386050e8544062ff85fd0e8543fe6b6858d1aed17a637b82850c9d130604a8425098117962f480d90bc943f6102860109fa17aa87dc06f01fe126404244c189a613ec26050f9851e09ec01c50f78b6a0f243a150f58b6a1d0a436c89d10d943ce28d852301b943c639090ef8e9243b644590eb9142227a874c6ff0e45439e3808722a1cb15142a38038a1c7438c35182851695438e1408285156543861b083cd0771437e12d8331055943762dc853b0b1d) (ReplayFast.packedGroup 6 0x3cfc768831b001a47c48ec91db24be0d1c746924f1d1213dc91a86af0d5a492a907d20f013949ae44d8784a4971cbc68a8c3705b206cc91246af801a3b4491a8f3f1d12194c3578e9aa46b03cc0728aef9d2234246c746af9e7e00343978e8909ee493c768831b0d5e0d243ef87572496343a357c2f1058a393a1a3cf3f001a08348c5824323b6497c8ec91f11e7e1974126806b1da20c6c7839235068e3cfc32e8ed10e5e1abc356926d1a1247046cf8aef15920394935526d9da21cbc7858d15186e03cc935c1b3239548d679f865d0caa3c54768831b05e20bcc7318d9f058e342478591ef09da48d435682d9186d48d6126806b0e5e343c618923503661d5c05f87df0f220d2c3af83f70f9a0fb4930c3812319497e70592018cba385a8edc20d2316387479f91d90d3a13cc106918b23e2090c768831b001a48048ed8e97249e3a2432984231d360bd492883490fbe1d5c418924b0975494639780ef01e638a487e8e90a3b71cbc8ed524b8f1a1f5416f82e1049606cc72780bf058e03ac6ad52019e7e4764106918b23e23b4417a9200a46b1e343ea80bf03660b8a900c24d00d61a7418d834785be1f543eb87570eb61f7c3e5918d07020fb41fb8346a3b3090c79f800d1cf6197475451258702476288ac08b00d6093491f910585be1f2c44d87d695f748043e64ae580d648fa121ced124c20bd41214767a46a34ea121c24324c2022c006924f0db61b8c338820d23163cfc768831b0ece382c126923f0f921f2c3ab875b0fbe1f5c16f869d1c32342470d80f324a51d9e9308ae50486022c3b3800d249e1b6c37186711e7e3b4457d924b222a023c106918b06361cbc69d8d0b185a34fc051923d01521ac48f784c501b6441288ac08b0e5e3c6c91d8e8d01e609348e58d0b036630b257dd26104861d9c006924f0db61b8c338820d23163cfc768831b01f63424925923d15d33a346b6923f01d64492572c00d0db61b8c3388af884874984006924f0db61b8c338820d23163cfc768831b2382090c57291150116363c6c28d87247e03bc0f5919495cb13dc88a8d9e84871d9c1068ed11e7e1cbc572824309da13e427b8f0b21fa3c42572c0710e5e1b9436d80df01e603ac0728da31a9643f40cf8085003e4732121d1c124c2022c006924f0db61b8c338820d23163cfc768831b0e5e2b9406380c907e249ac12182f30bd6497a572d1c124c21d9c00686db0dc619c4106918b1da23cfc572925115f20bcc6cf8da3090a48f46a54ae5a49e08348c5831b0e5e1b9436d90fd24be0bcc5748afb0afa2b942e38f36a4bf022c6c78d851b52497c91f526b86361cbc5749105158549a60f580bf0136499e3c688990f054986106924d1d65495e07282fb069148f603887350e6639b4042819f03360782736c7350e66013c02881e48ecf1d9c8e091931cda3aca8cec03d24c601f414d8777002e1d5c40f84729cdb1d9c0068f3f1da239b492b511585e62be2736c0eb01ca48f46a5476788f6003436d86e30ce208348c58ed11e7e39b492c91f124c21d9c8f792508ecf1d9c684c4fb23391d9e18d872f24761d9c07780eb1aaa354c6b691150d3a342291dc4f309ee3c1a3b3d24f0e5e1d9c7448e171e0e48fc34e87cd185634243af81b324b51d9e933923f0fa2498c3b38d6d104e48ea933c72f1c163a3434e84231856342423981b324cb20a43b4c0bf0ed21e5a931c7c90fa21d5c3b38777104e3cea930c00d24b2023c92786db0dc619c4106918b1e7e3b4418d8e7b1d52357427b80eb23ee03ec93080db233a3aac2118473103e209c3ab87670eee1f4403e800705354986106918b1c1a47c403883f501ba0e0427e829f1d6a497e3e681f724bb1d7c92dc791017d4966106924d8666490e1c883f4a3ef47bc18d872f23e238347548d5d09ee342c61681b3231f02fc3c687910eae1d7c3bb88231e7747dc03e4e6d801a1b6c37186711e7e3b44041924324ae39b479d5105841a462c1f883f507ee0e041a587df0eae1e343e480bf053e493279dc20d00e21cbc37286db0722463c1fa8187220a036c2f5857c9cdb127424c86d30dc6191c0478d2b1d663cec77f833305d218f41838e6ca4af493c36d86e30ce20c6c92987df0eae3a543e4923ea4ab1f4442e8826a4a3493c36d86e30ce20c6c9249251247e1f243ab87df24a734ec61682d906914946045831b1d22382c74b84ed03ee488e69d8c2d017e0b64911524f80d601b4744524981160c6c397924909da34ec6858c2d05b20d243ef87570f1a1f2405f923f249b06cc70552498e5e3a44785923f09ee493a921c0f5011e11ec00686db0dc619c41068f3f1da20c6c39780ad016603bc0799243249249347488f0b247e493e3e88767104e11cc23b84230ada3c6c28085eea49b1cbc27e90fd233a38ec925c69d1a75492610680710e5e492427e90fd01ba0ccc7155249841a01c47578e911e160ccc1fa80dd0702140414f8f1b0fa2108c3b3882708e5491e14d9245848e0bb2921c083041a01c437286db0afa0e440c35241a31e391291ec0ef015a0c6c91e923f231e38a291fc24d053548f607980ef016602b43e88767104e48f48c78e38a47b11ec239841f1e56126477f523b884611ca91cc4fd245201ac397919d1d9248de2f7856d1d8e19742118478a33b023c397919ca46b0b6461652338846)) (q (ReplayFast.packedGroup 6 0x1d5c19987df23660d240778e3a90f30bbc17891931d551d6e16786af0ed63cfc768831b001a1b8c36d86710eb639947318d5915ee13dc32e88791cd21214650868f0d3e34aa43ccd591cc601ac3978d090982362c72f919c8eb71dac78f8f3f1da2090c3b5875b001a1b6c371867124fa1abc43c865d0d5a35a439a8aad032238e48d9833306123aa4178922090f33b4457b8249001a1b6c371867100d63cfc18d829b10f23c3a57bc0eb01ca47bc6848d4a90f33cfc27b87c90eae1f7c76888791e7e3b4418d834924a60bbc8c98d5c90f31f243ab87830eee0254397804124c601e42428481032221e471f8efb2366109406d84c890f302543978d0909f613046ce84c5010e0bec265809c8eb701ac18d872f1bea378c6a88df3049203ac27b865d0536498c24284811bf213046f746af8ed6090c79f8ed10636003493d88790d5e379493882c51be6378c32e82f122291abe0068ed104861dac93d887905a6022c36d83ed07023cfc39a872f0dc601a494280950ce21d6c93f91c9058a46cc1848e4f01b60bc42648af7006a1abc892d1ad1c151d6e00686db0dc63cfc768876b24f60fb41c0824310f201a433882d301160c6c126918d0f961d6c3eb82df05e20bcc93691c9059e0b146c58e631ab2071c27b80eb23d24492936d26d25063c52942c08b06361b8c36d8e8d049a46343e5875b0fae0b7c1788e65058a19a49368f2490f33cfc94288791d563a34049833305d20bb48d983f105de091c71d81e9042208240778f211c3213e404491ca90f301a41f683811e7e0c6c37186db0ce24a1c1998e7b1d5213dc32e829f0f9a1d7c43c86b8a50f1cbc04a86e50db60fc406c82110992161c01b82ed250e39ea942c72f1bea379c04a833305da0fc401b80d9099149ee3b582430e5e49ec9428df51bce02549465285a4f61dac1218ed1001a3cfc39786e30db64a1404a8671251239ec946c33305da00dc264839b251703641fa52898e5e0254034831b24fa0e6c203928901b60ccc2648ea91c5600d420e84f70cba03bc0f691ad177e2a840b38479104647c492e52898e5e025437286db07ea036410884c90b0e00dc17692879d523ad432e857319e14a167558e8d01260ccc17482ed23660bbc01982471c7646b41cd80ef03da38641fa80890422472c27c8f20a507197469d527b8116090c768800d1e7e1b8c36d8407239219a493f927124da49ec0f680ef224a13dc78a44d58e5e02542628d9f09aa3c2a93fce9b1d12194c69d51c98116090c79f8ed1063600348e48de51c52492c939c4f71d11472676882cf23820b1404582431e7e0c6c00691c905e2378c93f81ed1cc613dc89251c181de03ac6aa476b9da2003479f876b23821a7493980ef01d64a0c203927b059e3552941c76b2382093479f869d00d60234768831b07da0e048c687cb0eb61f5c940c2f505bd49ce79f91c10d3a49cc3b584f3011a3b4418d800d224a07b40f991c905e20bcc93f9281058a38240e38d8aa5031b8c36d86691a7619546d681c71c4149fe93d82c51c4d4726126806b05be1f543eb87570eb61f7c3e591c9068949f61d583a107d949ee37186db0cd249b4724512580d60c6c05f878d0f221d5c3af87df0f9a44948c651eba2d21c828e0d2730ed601ac79f84f3011a3b4418d91c1232649ec8f58e2b03da02fc3c8875f0f9a49dc6ae82cf05863ae4729865504920a6a93bc06b03da02fc3c8875f0f9a1e343ab877723ca06447298079058a001c75c8655053547ae79f8ed104860234279876b24e6470493d927723264864035831b001a1b8c36d82032366101c06d83ed07020e848f581c7038a364c6e182fb1ca60b1416186691d72357432a818f154547ae046872f23d6383405f878f0f221d6c3af87af0f4606e40b9858d0ada17bc75a527ba326037c07780f301d603947158eaf1aba364c101840700de06ac0278085011e02ac28e8244a4ef464c93d81ed23d649dc715527b80d649e618d9224a4ef464c104914b0232370c18d81c71b2648360228099241a1e128e0d2730ed601ac79f84f3011a090c768831b0e6a0bbc8e0927706120b0c6ae80eb244a07b48f581c71c5549de8e0808f05de49cc3b58f3f09e60234768800d0e5e1b8c36d833305da46cc0198247235a49d48e580ef01d6355416786691c9219546858d3b095a02a465c527583da07cc70352738ed63cfc279808d04863b4400692731bce024c19982e905da46cc1778033048e37848d680ef1bbe07ac8e55273811a0c6c34e824d24e20b3c1628d511bc603ac17882df0fae48369068348a4e31b8c36d86691c0649b632a8d3aa3b70bc46c541a580a20692520c03f00f11dae79f800d1da2090c8ed8e7b0d3a379439a83cb24da38a420383ed07420e8c1cc876b0ce60b3c1628d5b0612393c1788b0115fe2b145208ab10df6063c1af926fa2d61c823b5c6e30db61b4c3348e9b1a7630c46a18b4b240a19d41af83fd1a5e204c324876b04ce1fac1b9526d9e7e0034768824323b639ec34e8de500d213cc046831b01de07b405f878d0eae1f7c912834b05e20fdc72783ed05860e846ad924d83222a9a925c1ed059e0b146ad91e51c9d476e6f2806909e6023418d809306660ba417682ef006646b470581f3236638a48ecc0ef2449090e106924d04850d1e746865d1e0d090e121820d2316) (q (ReplayFast.packedGroup 6 0x2c2e07c918b1bda024439781c3038e009c01a8e3303da479427280dd09920cbc77084f31de90ece04883b2827302441778e5b06e60b0c15e8d651d7e04e46cd82f31d4a0954175413981d64aa48c58ded0396372c084818f14824a5c09c4837a54a1d5e10483f4877b0d841c0805906ca1ffc45087e905de384c8c992a507da0fd4706820d0406377c703927d074a10143cc8e0f1aa60bc40c88373148d0166585805887670bac174803301ae452a02cc3650ffe228444587e90eae01641e9883680b301641e582ef145a0ef48c58e0d0766091c17548378da61b8c41b839b07460e6463c8c77164a1bec39083730ce6099c32492aa906f1b4c3718bc916fa4a841d68373178e099c13586fb0e422edc33986488eaf01641e583630ead0d961b283cb00b20efc1b183610eaf0d7c1d9918b077a0f4c9508b2507322df21d9c2ef0e5e383404982eb05d2008401b825504b6031c06d831306520cd42648e091c16383c7118e1905f601ac14c808d09e636143e880ab10ba132c3ca8837096e108470a84db1c3603cc05f83e11a89016616a83b300b235141e992af0f320ac415e8d531c16383c03380eb231a1d5c3e452af9c120bc470792ad8da61b8c165864925562df45db826b25414aae1cd8399164a09ac633405987660f2c17787350da61b8c398838107ba0f345168a2918f24aac15882c5057a0e941d58e0b1c1e106c5a68aa9070a0bcc6ef8d850402060407b805903a200cc0558db5052204dc323845319a54aae36986e31c120e941788b4d1c1e09ac69982cb0c910ece1d98b0b87ba35123cdc267075a0e946a38b4d06e61fcc40d889721cd0ece8c583b307961b9c36d83bd07a61e6c13382b1072e2df495083ad178e0dcc37d92a68f371e6c1cc83a516f91e6e8c583bd0e6a1b4c37187310f362c2c5be83ad178e1bec95582f104d60bdc5db86490596106c0e38d96a5570dcc953c7f31036225c391479b8da61b9c37186db072e0e6c15d86490d4e319a1dec6d30dce1b8c36d8bc9072e0ac415d86490d4e34ca1b2c3bb077a0d941b0835f05aa0ace3cd82b3253e354c3ccc2c90586383c1788e088567384c6b2918b1bda4a9c6cd81cb038e372c719818d231637b40e38e3303da072c6e5806902da1e7c3d2889910f61e643e78139231a012474182b31cb54a9e17b82f31cb60afc75f479b8e5e4a9c7098091231637b49558e3303fe070c0e381191b36372c070818f0f354aae8c58ded01d206443cd518b840e462a3cdd2a900ce01e43bb87791132226c3e4879b231a3a0c09c8d9b05ee0bcc72d82af1d7d04e60e581391b954aa601e803f1b36072c6e552a780ce022c952929f25420fc406c81e9041a08441018ddf1c3e381c074819102da1e7c3d2889910f61ddc3c980bf09ea13c4275927b1c314a861cd83a516154a7e9528209253e4a841f852a586764a8e1968242a5431014768529f84120cfc121833b244d4a761b083dd077535fe0c8818f1b72071c6bf529b86764a6627f86c2913f228444f916ca52f1e6c44d8778a52b0d7c1dd87ff1142222c39052939c1a1a7470c50ffa1fe354a2e5c4e50a0613fc28285cb231203cc7968f1b0b1a386a2e5c1b30b96387a948c5050d854a3e18a83171cf50b1e9278e7b1d520a7c14c865704923ae41638e52a433194435f51df80d23ad4754921903f6477a946c42300314a2627a8e88a48708349215287823246b26decdbd031a378a941d2830676489c942c0d90d8549fe038820d24fd4a0e19f8242a4ff0e440c05275a4ea377c0f58de0a3fb07a471581eb03da38348c58de6a3b747f403587930f9e02fc35a82a0a39347248ed8d92a4f713546f9803d24ef064403c51cb81260ccc17482ed05de091c8e552718e5e131426a84cb007a026a936c24d0cba0a82929c0bf24972bec8c6523591121f32911cde71b863574910c18f02d947a607580e51a95472617d82f31ca544963de8af791121dea520c06b14812ba634e8e8c8ed70644111475f80d202fc90181728eb7041c08791248d5f1cbc57b4243801a3cfc39786e30db63b4418d82430ed61d6c7468de5246a025403486711d1213dc8e48e7b01161abc1f6838115d238a410191b301b6132401a91ad1c1607cc08780bf0f221d7c3d1817315ef15b42b985ef1d2d2ba604584f700d20c6c0f6924b1d36194c91146af8eb600343b58e8d1e7e3b4412191c91cf6022c74484f70db61b8c33892351bca1abc18d83f7080e38a40f6924b23ea3a6c16c8653185921e605f878d0eaf1d5c3ef834a8ecf03cc05f475b80d61abc3b582431e7e3b4418d800d0dc61b6c93e875b058a0b0c33488791bea35b479286551546064471d91b306663aac3b38ae890f30b0c162826700d60c6c39783cb15ee39cc43c8af904fa34fc5098d0b185a2d24358922506be06cc1b9825f07753c5645087fe90f339cc8e48af7063621e2739c6550cba3c5243cd27d00d634fc5098aa30ece1ac46ae8ea91bce3ae493b818f090e38ac6e1919d03a2364a3adc76b1da2003479f87350dc61b6c3ad866910f2399473991c90caa0c24729876715f121e637186d30c920b4439a887923920c2404a922105e20bec7548d931d72197407a804f1a5602ac31e84d71d4d472604a872f06660bb401b84c901b2489a43cc24900d60c6c39a834710f20a6c57c87c90612) (ReplayFast.packedGroup 6 0x462c6f64841909e21a445347e1913a21021e8c18d06e90a9e1af837480b31cbc02c8a51252e23d41e8918b054e3afc6f680690fc238cc07781ed12d2035c06c820b1dda261475282ed23ae00dc74184c9062e3b8404684f1244926164c28a298d863bd24c2c4f9145525a68c582a71bda1f8471981ed00d23afc47a87350e661cbc0e18033006a04640f389851d4a25a45148ef51456139427984c91dc128ae18a808b23b128a67198ded0e661b6c39886e50d8613fc2828ee51dda183c76f85870be615cc67249699d7e3a9418a88f50e5e036c2648ee112d20ce474182b3222925a675f8ea5062a022c07789691de926168c58ded03da03bc034872f07660bb405480db06260cd42628ef51dc202344b4c4f324491f8647a82a71d7e1cbc0ff81c3038e00cc08c8d9b1b96021c072804501321e143c1889b11321f843ea896905da0c4c1a449699b36021c75f8ea5062a0b7c126824b1d060ac472d479b9d7e1cd4397873107ee106c0ff81c3038e00cc08c8d9b1b96021c072804501321e1444d87e1068a0c4c18a85cb85da3a92153d18b11ea1cd439786e30db61cc42e582a712d225ac20d83ad074a07fc0e181c7006608f4186831105da0ac4162828101b60cd433485eb130a28a45a68bc906be1e6a514c98507ba2f124c2c72f186a305c6198c1d184630ac2de86751e810a9e47a87350dce1b6c1cb82a723ae0ac41cd83091281172e47a87350dce1b6c1fb894112860e5c1538c7687a34a5c70985cb07a2250e1fb8bc7148e30d21e8c059252e384c2e5896914a2383c18c873507a238348f88a290612382c161824d1aa60b7c07587d522420d121e8c7310e6a294494b8e130b9625ac20d83ab074a0f4406b80d31c1e016439986d30dca0cc419a8e0b1c4601ac6188943169a2aa45e483851bbe060408b8a2b1b69250e18c872f07ba0f843a289431c3e484c87e8e1a8b970f445288e0f252e384c18c805907020a9c705806b07360e641d085cb05a60cd47118a2d1c0e07bc1fc80ef130a462427b8e16945b388c70783190e5e30c45168c7907c21d1470f90fd1c3626149094a2d8e661b4c37283d3169a2aa41af83bf0ffe22843f48375025628ae09b856519a525065628b0107a62b3a2e5c06b1c1a47c4126910523190f4694b8e1314a2016439a87311456382c1e885cb08360e6c4a04a2b9c2623d48eb8a2914562b1458083d307362b3a515c735176d28a67098735176e25a24b5cbc717c125a68ad8ac48b97016452888f5252e1cd4398829307a20fdc20d839b075a0eac2e548f58e6a024c047830d11e925063978201040a08cc6ef8e1f070a2f245d485bd175d172e0358a511c1e4a5c709831900b21cbc4b4896b12822f244a18ba9255e1f2444c87df068a037c07980dd1c36172c87e8e230e8a387a4b5c96914a2383c94b8e130632016439a83dd070a2c045148d471bbe060401982ed1c1a0c2488a82c50502388433a8d3292d3294470792971c260c6402c8735158a25a45b28c33070a377c0c0803305da38341849115058a0a04710867518450f46705806b14a2383c94b8e130632016439a872f255a381c1e88c35182e2b144b6896b17c20f5c5b292af0fa21f341cc83a110ba22245898a590eca1f641708e0d05da00dc1238255062207440548db5098e2fe4099812d1c3212ac00c43d1a55a381c94f9297255601c47058a511c1e384c02c8bc707420f4406f80eb01e603941228d531c36361491e808f21e50f465e3838100d60c6495883d307a228b495787d110ba1e549598a2b017d4ace27280dd0d86040c71184ed1c354abe03592aea56301ac4c383450fc622243e692afa31a0a649228e0ca55b4a5c705806b14a2383c709831900b207bc1fc80ef17c2261463c834523120f743f184e511121f3414f86c30d6a388a94fd29725564a7c1008e06a557382c70986e70db6377c1cb838525432f1c5b2529f83d2382c0358a511c1e4a5c709831900b21cbc37386db07f203bc5f0898518b631e45e39189072e17241078e1ea52f294494f92831c1d31de8eb8bb785620c22528c059176e4a9463b820914a20fc2926c40507d931de02c8a5100b22edc2058e07254a0fc41068ddf24fa0b249268d52976f30c45db8e1318ee0f4c6a24bb798621b9c36d918b056a0e5c5db8bc706a6456e58083dd15712f1e5e383cd07ba31e25e3cbc907a62df25dbc6e30da60af4165864923161b9c36d82b5072e396c7788c77178e18ec5db4bc798620cfc1b08bc7077531de5288c74978f0fec8ad87fe94a30d4c57e4a4787ae2d9241bd16906e5016602c8c308f3308f420d436585c61f6444487cd05ab48fc159c6510d7904e638285bf0e95016602c92a505de464c09c83650ffe22843f4872f244e49f48d9924303d208241088e071bbe38348f88e1f05aa1e646a981911552294454783990b92291c8f283bc80b304e402c83650ffe228440882b31d7e0af472d83fb25590ace09c80591c26462c6f682ef07663a9416a83650ffe22843f482f105e6366c0e58dcb02120acc1dec35f06e504e602c83650ffe22843f482ef07020d841de883707663a9416a81391d062c2e15882b51cb60bc475f4139870220dc17783b31d4a022c8c58ded02720bc417b8ebf1b360b246b28b0b01b207a410581ff1dda38cc8f284f109ea13ac592c4d51dc1)))) (q (q (ReplayFast.packedGroup 6 0x397c93bc4f90d8645fa72fcf3b03fe08240338e5f103e22643bb92dd00824ba493b8e32a5d34b740208e5f103e22643bb92131e7607fc03392e91c5649de0749276a5d70c9c75e52e99cbe208c444879103fe07a4033807501160c7c05f80e923824b9e15a8e2ea5cb1a7496d52dd9cbe208c444879103fe08240f480670562394c72d8e2701160c7c07480bea59f0fe41a54e5f9e764b3c96e82b101b2032c03380750e5e39942648e63083a10942b98e5f08e1394e90982b11ca54b7679d806704120e0496791d524260364065872f25ca3aac75482bb099215cc75c841d25b9475606c80d701a2032c3978ee109923b7c01b841d0ae6475415652e581164b3c79d81ff03d2036406580670e5e0c7c8f28e3b057613247248e39083a15cc96ec48708e14b3e9098f3b035e01640ff820903d20234967869d1d4a38ac19382b123ca394a967c3811e76019c96792dd0ca248cc1588e62a5c70ac473b52dd81b2035c06882ad0d8e094c73b52cf811a484c79d81ff041207a406c80d725ba1b1c046921300ce19449198edf1c724b3c75452dd9dea392c75e92cf863e479279dc0b5035e01640ff820b0412462c0f480671bca37846f68dff242603a49648de701160c7c05f878d0f222264444877710464b3c1c092dd1bea1a7479d8e04a5bb036406b80d10196019c39784c91be600dc20e8425055a37bc32892d9890211ca967d18b041637fc96482091bda02d46f292131bce0c7c0ff8de101d207a4033808b017e1e4c43d880b0f222224411878d11321ddc79d8e050e8a0f9c1fc82b51bd53cee06c80d700ce1b1c49586511be6380c2438f3a986717cc28b492b81b2035c33286c6816b07fc1058209231607a406b8067016a30cc6f08ded1bfe03a419192c912564b3c05f879111121f34554c0d70196463414c92451bcd24ae8c58209186637b419181ff1bc203a405a86e70db60a4c1cb81af00b2019c39a8731083637ac1fc892b155130ce0ff807525ba30cc07491c11c5d30ce05a81ff0416462c0f480d90196019c96c8323234a2f1c0c88db91c8a072c6c3808725c21f4442e8c32a5c3035c065918d0532491471551a580ce485442e87d10532004c00391a4a5bb02d40ff820b03d2035c065806725b20c8c97092dd1c8a064490a885d0fa2463414c92451d694856033877f0f4e4852970d2d9064602d40ff81e901ae019c07480e11b0e072c95a8db91c56063c084918d234e05b296ed2d9064602d40f480d901ae019c96e887b0f261f3c14c829f0022194405f86c725bf13e48bf52dda5b202d48c582090dce1b6c149839725ba4b5496f8bcc95f72bec14f52df83fe036406b874525b54b763df92d9016a462c10486e70db60a4c1cb81ff01b2035c3978bad25ae1d143b592db8d86392a96cc0b52316082437386db05260e5c0ff820b03d2019c39792a91c663bb4074819100f21ddc3bd877d1132222443d879f0f7a4b540b88bad0b7e089296bc72f175a0f4c5ae52d58f7e1e940f48067032205c42dc8224a5a302fc1f389538f2621ec405476b83d21daa05ac0b5035e01640ff82092316019c39a87311bc237b4074832325a2106c96383f91552254c1ee898e9553462c0ff8de1041237b41fc820b1bfe4b240f480d723120bbc1d98de705b22aa45f352d1a316082c6ff92c9041237b419181ff1bc203a40d7805903d2036406b80cb00ce1cbc96780bf0f1a22643c192d11b0600f404d809909960bbc26283b31bea379c34e92d38d8638128dad1b50f194b468c5820b1bfe4b241048ded064607fc6f080e903d2019c06b92cf017e1e3444c8777039636cc01f819300f14b3e04580871bce4b3695a8d82a59313d46f940b583fe082406b8067070a4aa471980e9032201e43bb87791132226c3c6879f0f0a4b2405a8317063a3afc75283b3256a0bbc04c8d9aa59308240ff8e330322082c77681e900ce4b246e5810902de15cc76f52cb89e202fa964c20903fe38cc074820b1dda07a406c80cb00ce072c6cd8087017e13c427584f524e23b82963cebf070a37aa962d2070f614b0e4a18be08ec7006405f87630eb14b063ca82dd0fbb21743ee51bd9cae3a8c04991bca57f0e4492652bda57a388a180c25506014af61da8ebca5771324764481d9112207295cc25506194ade1948e7a9053203c41452b5811e0c1417452b3865e1b0a933d267017d4ac63c780bea55b0ed441ac0bf106a06da955c0bf0a2e44243c6529f81d2038471481c71b1d4a5e08581091c16462c6f2523d9d460ed475f521381262c4a8ebcb4d08010c06049830105d52f1e0c78bc6a24b4494111518797820f7469f515b8dc61b6c336515395ee1e1a890c10f02d944161da82dc9b6b14ec2dc85909a8f16e468f4ce584120cb41f84cd381160b7263cc3d307f531de19482ec98671e543c580bf09d613c427a92711c75200644e8800983b019c07481ed044605b490387bc97931cd4399914b0232079c04b918b1afe36cc5e3c1931bc12ede3ee8baf90ba1e2a5d4c40b1c1d2d3644788148ed31da441e4b1384b60cc41764b018fba0064567c85d0ec92aa68c580d904161b0c528cdff0e8a3812523c0bf230e01ea516c87b0f2528ae6fe8e43032235d23b8c771108914be29785f6930b1bec3904853913a214a3ffd1530ffd223e448888e92d31e5405f48f59c26) (q (ReplayFast.packedGroup 6 0x381a978c205042238ca514c0d702d21dec97883f7045e03649798a290b96043c03392f705361f4442e882725f23b842c692f4a5f30364065872f09923b7c20e857309ea11e297bc0d901ae19443638ef50cba3b7a97ac08903d21ed40dc4883913a220c3674a29864a28a2979c22f02d2036406b91b307da0e043e7832525b51f3e033815f03d201d43e752f19dda4ba68d98e448ef708bc0b4815f016a1b9c36d83cb072e1dec5ba8a2b1e6d11d60f480d901ae4ba414f87d110ba1e5405f86b108e94ba606c80d70ca21ab43638f42a5cf022419180d70196019c1da8eb505da0ba495a824705de36a414c80e1007a2ebe04c8baf0fa128ae1c2832302be07a40338075040a1f3e51587cf22414b5e12683b505de0b723e7c7a510f61f3c9704b759c3e0814703477b870a0f2c0af80b50b6e084c96b86db0dca1d6c1e9822d176616e42c08ba28eb716dc0af86db0dca2dac2e3858116b508be0b4815f016a036406b80cb0e5e1b9c36d86e51c1638a48d98205072e3a0c74b822f07b6163474684c91d12161c01b857305da39ec1da8b5b07ae303a1edc72f25ae0f341eb8c1a845f035c06c822f25d10a763978b7518be0f745ec422f82d238a41028e9701ae057c8d98e830dce1b6c1cb80b51c161b943a2829d1cf60ed45b58be7045e29740b38587181d0a760b48e29040a3a5c06b91b31d061d141939289016a382c04481e901b2032c033872f05da0ba401b82ef09923a342c68c5f082639fc075918882d30f6c3bd92e702d20f6c14e875b183b064460e52e98d863a7a3bdc3db01b2035c3618242853b08440c880e900ce0a7497487bd0f7e222443d877b0f461f9403c819103d2019c002816f25e23b4c2b98ec6a5e303a418b834aa5d3064407481e904450a7614e92e78702493290ec06724390f6e0b48191016a0f6c97492e71c254ba60f483db25d20644074832323494ba61ed80b502d2064470592e7821e307294fc3b507c50f6e10a815f016a084c0b4929f07b63a0a3d8caf70fc50f6e9738d8f016a382c0b4819101d207a406b80cb00ce088c3d887bf07b60ed443d8e7b0fca0ba495a82ef068a39fa973c0b51c1602240b4819101d207a406b80cb00ce088c3d887bf076a21ec73d878905d24b561778f3a8f63043c04487b1036d4a7e10a80b5032203a40f480d700ce1cd43998731070a384c044810f03c64a7c111841b0f7a1efc95a888910f63a943bd87a30f260c740b780bf25aa01ec2348edea5ab010415e8e5a82d30fdc0b4929f1d29172e06b80cb048e09342e5529f87020fb41c28ee8a52f064407487bb80ce01fa3d8c72f0f621ebc444889b0f461eec0b7822524ef15b42f885e4a43b010403c4f3b807a026272fc19101d20c5c8d24bc78ca21b1a1e7cebd060239da16bc6c71db505a60b4829d8e6a1ccc10a80b503c6019c0c881e905ae44843cf88990eee1e9443d87cf032203a40f480d901ae019c8d28079062e0c741928007008246f414e92b50ca21b1c75e42d7832203a405a81e901ae469418b831d1c1e4ad470641698e6a1ccc10a80b503c60644074815f03d2036406580670e5e382c044810f22421e7c3d287a3113221ec44487770f261ec40db81b902d23a342628d0909ae3a247488e85090a010c03d4169811207a437386db0b1a3a5c10883971d06250c1e784b1017d02d60f480d901ae032c39786e70db6462c104820b03fe02d479d816905ae0e5c94f8e831d2e38a496e92e91cf60ecc17682ef006e1324746808d178e0fe496b8e7f25aa4ad443d8d8f0f1202625e3c19125ba4a7c1118c1d0f7e4a5c43d8dc10f12072c3b5c0991b1d0b5e79d81ff0416462c06c80d724261dac4e6927705ad273639986db0e621b940458087011a38ac6c98eab1d5234242b985870c1e3abc2f989cc85af484c0b48f3b03fe08240f4806705ae3a9471580e90322397c05f8791178e2224002921c9cbf484c06c80d7064e1b0c75e4bc79e7607fc9098e2b032203a48da42d79e7607fc104918b03d2019c72f82d7178e064471992e5063e00f405f878d11321e0c04c82f325cd0b5e72f81691e7608240f4806705ae0014954816d063e482272fc0e11cbd4bbe03391e2a5db0c7c18a8ebe85af08240f480d901ae019c16b8e5f236a02fc18f8321145146d603391b4a5cb361c0e58db89cbf06bc02c81ff01b2035c07480ed1c7e361c68492e51c750b5e0d7805903d2019c0708e5f05ae478a72fc0e10ed605a479d820903d2019c04c87870f0a222444d87a30f1e05c405f8573063e3b7a3b5d2131e7607fc105820903d2019c7768e451d6a03a4045831f1cbe02fc3c688990f721dac1fc82b51da5397e10580d901ae3c4427b84758d863d0a0b4cf3b016a07fc105820903d2036406b80d10196019c39783811cbe3a5c7768e45242603a40c88eb501160c7c1588e6f0082092c8f280790eee226440f875525da3c842648f11006e107421282ad00323c043288169090211d2976c4ef1e21397e79d80b503fe08240f480d901ae032c033872f1cbe4a7c7418e2903224a2496e92e91cf60ecc17682ef006e1324746808d25da226c3c280991b1e4ad473f83f906324622976c78f0f7602fc1ea8222a5d302d496e92891e7607fc714819104123a0c94f81e900ce022c18f91e2a5bb00f401f8d8f0396370272fc0d901ae) (ReplayFast.packedGroup 6 0x31745f18c7505b23af47068ea50e8a06d41ee8eb5041e30746f34b0ba4260fe45858ea4964b05a490980d901ae1b0c0068b750e621cd410a841b016a07a4033873324022c9404b81e2a40347c48c48c7d17c631d435892bd1de92c9606c83f91dea480427684f309ee2c92900c0b502d2484c8f881e9237b019c912519183224482701d23b1e3213bc7934def8f1a02fa688cd091dc12af61fc83b515792dd697683191d4905a606c80d70d8605a2554d1f11c1a263e12684748b97035c0658247049a4bd21f3c3b51821084e27a8ede82d305a41068213046708cc19283271d0508ce74f83231de9084e79f823302d2083410980b507ce3a5c7768e1f0b963ad41da921f0b963ad412680b51c3e02240f480d90196019c39780bf0f1e1e4444d88890fae208c171869d1e421324788841d084a19743bdd2d91e01172e05a8e1f011207a406c80d70196019c39782ed006e091c2648f2109e611d432e8f1087cf08cc0b48201041a07a403387350e5e1cc427c8aa908360f9c4c78089017e1e4444488230ef6172c7148e831d1a39fc3a28d108b972dd43988735041a080420d80d701961cbc12382490b960bb48de87451c563aac688c3f90b1a317a5bac4f903d2019c04480bf0f2222243e6878d11321f7c3988735041a080420d8299070237bc3a28b751a2238ec2c683da9bdf035c0658ea51d7e0ba4177834896eb1d1468883f916ea0f6a688c08909f21cbc62f92f716eb1634764498f8e621cd40b4820d0402106c27c80b503d2382c7098e071c1e1d141fc898f25ed0f9e0b4820d04022aa427c80b503d2022c1f38e0b1c26381c70783f925ed2aa627c8233016a07a406c80cb00ce1cbc55480591c162dd48f89293017e13243c8925f1c2e107421288891c2a208c96c4b75816a07a406b80cb00ce0bb495a82471b0a021c900847495530f9c0b482011d6602d406b87350e664ad40f14a2b8e5e3a9475587450b1a34323bdc0d901ae032c033872f099200dc20e842505da3a9c73d87cf1d510f9e27c823303d2019c04480bf0f2222243e6878f113620cc3eb878d11321e0c0b4820d01b2032c39786e30db60f9c26284c90ce2132c3bd84250a1234245548a2b24e12aa60448e851b1e010c04d4a2b80ce202632e923e8f9f197496c477b819603643978169041a080427c81e900ce022405f878f11361f5c41983e7099210743c8888910461dec7148e3f1c721214918477b842605a410087310e66183c065872f01b2083427c81e900ce022405f878f11361f5c41983e7098a132c3c6889910721e0c3bd8745076a30bc61085f324e21974748477b9dca3b7c2f984850a210f9e04484f90eb63a0c2e58ee10b1a1a741f3475b8e8a0ed434b8c34845f1cbc1178e3287c71a7460b423382d208041068213016a035c39780e901d603840768e071c6639147258e2f1b0e38fc95a8d091c5608be71d83b50d3a163460b4169842605a405a81e901ae019c6ef8de51bfe022411792c907c6379c9798e05064a08cc23a80eb01c24b346f54475a32a0a6a1f1c16901b2035c96981691bca0c741098dff259208bc05a8ddf011207a406b80670e5e0f8c6fa858d0d3a34443a28ded2366378407480bf0f1e226c3eb883307cf0b7c35484b887c708bc05a8ddf011207a406c80cb00ce1cbc2648df3083a109432e8def0086120423988211046226c44487590f22006405f810b01d203846d98de103a2360a109c169041e37941088ded040a378437386db072e036406b821312860f6c96983f91bd608bc05a8ddf01120c8c07481e901b2019c1f187d110ba1e543bf80bf096213b427b927b1be90f8e191829b0caa0b2c701421382d2083c6f2822f042237b419180d901ae019c109829b0ca21b1c70282338cba37ca117c0d70196091c12682ed1bcd084e0338169041e08446f680b51bbe37941028de101d2084c19187c911321f7c117834b258d08be1078169040a378407480b51bbe02246f282111bda0c8c0f480670fa221743ca80bf0f9a222440487d90f16036406b822f1bce09341da83e505c61ac4969422f816a083c6ef8089040a378407480d701960ba495a82ef1e76360a109c089064607a406c80d701961cbc55487d10f9a21744448795101202fc1f183b51bce0bb401b84c91bea13cc96941698dce1b6c0af8169045e1dec96d83cb070a0e5c5ba847514560e141e5815f016a084c3e7810f070a0c8c06c80d70196019c3ad83b504660a7c14c8651048e1b1c1768ebd0e8a08ac5c1423383d21cbc3e887cd10ba22243d3880902e60f9c2df85c7053a08cc5d24b6b89ee38e23e7c3cb016a084c769841325ce2d4a23ac169045e1dec96d838502be1b9c36d83cb072e2dd403380eb25e61f3c51584751e8528ae1c28a2b16e911d6044832323223ad41da8b6b08ea2d928c8c1e901b2035c065872f05da0ba401b82ef099246242798f208f9f019c191838501d64bcc5ba8089016a07a406b80cb0f9e1d6c8c8874509f24b424a9c953017d46468c892bd05de0ba25bac323016a07a406c80d701962dd495787cd111220241f387450d86388a3adc72f0eb62d7296dd2db1dd14bde192806701d621e2979c0d901ae1b0a96dc0d702d202d48d98e0725e6036406b840514524b6a97ac2ed1c5528a635582428ef705a405a80d70ef64bc45148e132366))) (q (ReplayFast.packedGroup 6 0x1b0a92cd25925923a94971c33b2485496675592591dc149a62c683b524d23aa478392c981260cd417680370e5e140c26452af8ca211d2934c3b50b1a06cc04480b100ce1cbc27a81e9055e142408184ff23723aac2558095098a038401e80dd0996026c1899266855f13d42c6808901621ccc3978169012a140c26284c9099600dc20e842509c60abc07b842101ba0cd4757416980ce3aac78d809316260cd4076816883d313d42c6808900ce1cbc0f4850909fe46e47558e2b0956025426280e9007a132c934921b86261b0a8dcc4ff1ca70cd436141e989ea163404480b10e661cbc0f480950a06131426484cb006e107421284e3012e0abc21084ab066a0bb2210c08907c703b424291b8855f0c4c18c80dd05da03e475141e980ce38ec7558f1b01d2024c589833502d30bb42428e8d04aa0c8c73280b5817e010495740b181ae036405a81e901c203b40588d851c363424361921a816307a407680e101b2035c39784210406081405884d5055e1b0c0b48e531dda3c847a183b507c5394e0b482af03d2038407680d90162135421082030e5e394c60b8c1b25c61d1496452e381ae03643618f3e9ca705a42108203076a3ba20b4c16919b7484c75942af83d2038407680d90162135478f8421040a163479b40b188420814101820103d203b4070816924261cbc36d86e50b0e4bcc05892d919b60ed460b8c0718363bd434e8745055e394c6ff4ef59e8615cc7024cdb8dca1b6c2c3872f1dda37b477a8ee51b3615cc68492c919b54b6637286db0b0e1cbc7528de71d6a3af42b9874519c102c697986e50842081436d82010b0e080c0f480ed01c203ac0b4921309564b6468883b51ca60abc2c680b11da5394e5808e5325b736a46848f2c960336bc6848f34855f3c9c7908745243d02c60b4921303d203840768421040a12ac1018d11076a080496c810f25e602c405a91f1084616347a1869d16020abc7374d119dda3b946cd858d1a214b669668d831a1237e2255ceb51b263abc2c68d091d5510860f480eb01d205a471791d103d203a40708d8701da38fc6848e3b02d2484c71592f31c961a743978e3325b20ed42108c171c6e12ac26d8bf8a5b307a407480e11b0e03b471f8d091c7605a49098e2b25e6392c34e80eb1c5e02c405a91f11c6608bc1da8e45041e37840878b01055e389a580c0670082092c58082e2a5a7381477a810f076a06f2968c3b5096f1a748bf84b6a59b37fc2c68df494a3475452852c98d3a3b82528cea506423bd22ebd1f10e5e175c60d81bd021e29422ebd2bd076a379c75a87450ae6175a95dc0bf255f1e3444c877700f94aae26584c4a50312140c7807aa4f7132c288523b831e05ba918c067032205ba0f4c169056a07a201dc067007601f290fc6e50b6e1b6c2c3872f1836303c2c685731be9486e0b49213016a480602c92931c4547d634e84baa3ab0c7c975518f8f1a22643bb8067223b010c240807c92571cd439981e287cb132475542d78be64aaa0f4c169016a07a406c80d700ce0f9470782d71d7e080c1068211001a38bc6f58ed30d8e24ac0c8810f0ca23b5c763848709ea15cc0b7911d08ed0b5e1f280d901ae0b5c91486c31db50b5e1f282d71d8d12de17086a9096d45fe18f83b5002a005c0de84b305c50b5e05a8169242647c41f28ea3063e07a403380bf0f22222441180d901961cbc8bf8ed7090e0b5c239841d08464aea16bc0d901ae194432982d6a2ff0aec0b44e538ae61d1460743e581b2035c36183e49617121c3bdc067231d0f9658580b502d2484c8f881e900ce00345ba91d5240205a4909800d16ea2c2c05a91f103d2019c39a873122fe48c405f83e50f22381c715841b11120ed45f38be110461a743bd43e5840a2c2c0b4800d24262dd4900917f016a47c40f48067017e1e3444c87df07ca1d1475a82b1243639ba1f2c0b502d2484c8f8800d16ea07a403380bf0f2621ec405820124020f947298de7076a377a729c0b502d2484c8f8800d16ea07a403380bf0f2621ec405920107ca1e3444c87df0eee0804585917f23ea394c1588041068a01e48e4818f03a2370a8fac0b502d2484c8f881e9076a016416c91f4a2ff02d40b4921323e207a40338e4b1d7a08147a1917f017e1e3444c87df25c6486e1788344a40305a4909800d16ea2c2c05a91f103d2036406580670e5e480490d8e231c964af410082051c0a3d0c087917f017e1e3c3c8889b11121ebc41181bd0b1a3c9c2648f19083a10942b9847109023c1290dc067016a05a4585800d24262dd4900921f0d2e486a3bdd23101b2032c033872f0e8a1ab43bd82051c76132471c841d084a11cc2408e368ef7036406580670e5e3c842648f11083a10943bd523196d613e4918521ba3e207a436d86e51c56383490d8201040a02fc6f38eb50f22043c3a288890f463aa42b9858702e60f34607521fa3e207a402c89430702487c715921b040208146f38eb5021e1d7c2b98ea8a43f07a41da8c350e8a487c3eb889b0f1e02fc5b5923189ee0814788521f85ea0b82900d21323e207a48ead2f11c66384c77a8ea51dda08041098ded017e043c3c7889b0fae20cc8ea869d0b1a12ec00b9280a3ab07a410980bf0f22222441191d507023b7c592c5730ebd2c2e3988735042a05a406c80d70d86003420d9213016a1cbc5928b0b18fa) (q (ReplayFast.packedGroup 6 0x4bec04a872f01b6131426484cb083a109421092e8a31f1e8c05883f50702477c9218de6813f4bec04a802525be07dc04480670e5e463c06d83130992109404f921306563aa47538ea30086120407592ba813f4bec04a872f231e036c264803706264bf419482eb013e4be607580ed24e34bd46848ecc813f0bbc012872f25f602542648425098a4b7c0fb808900ce02fc3c688990eee44743a293090a1234240448067017e1e3444c8783012a1cbc26284cb013e49c46c7865d25f14c2639992ff8152138a88ec0671e32447478252fda5f60254397918f01b6132420e84c509960c4c0128ea91d7a108497f80e10955463e97d802525be07dc04480670e5e4c1497e92131d52475405f93090982463c7535309a4263abc24292df011207dc03391d5017e1e3444c88391d7a1d146a286a10a254c1604a80b101be03ac07080ed09560bb401480dd09f63b3495a8da2a5fb00941e582330e5e4bec04a92df03ee022403380bf0f1a22643c192fd25fe0ba417680370992131c27d9304a60f00f404e530589960bbc981c067017e1e3444c8783013e02a46d18d8f1b3e1214980c65d0ef54bfe3a2802525be02240fb83cb0466019c05f879510ba21f47548e7b0d77197435d52fd812a0224058872f1d7a0ba417682ef006e09542638e7709964434020809d1b5d4bee2c68f1ea5f302fc3ca885d10fa1aea3adc75b1e4d20d63a28c3686cb3c9c37186db0ce20d1c61741e9906a0b720d8c0672319009604480670e5e00940f481b1012a140c96484c91e223ad42128f01008612041b28f2d1a1236a407092f106260cbc19c8ed31d2e0bcc12682dd00fa4bae57b87d886cb022403380ed09d21b0c189833b1dda07d495d41b183d2009404480671e4206c427f92eb06260cbc19c833b066a3b4c74b8eed1d6a03ac12681f525f212c41b252f989fe4bde0338c08a5d74a640d8525981d613bc58541b183d23c8404480671e5a03b427381b101b60c4c19c833b066a3a5c7768eb5049a07d460441b183621b0a8c8c4e700ce108c8c8525380ce46462428472836307a47908f2d019e3c44211848524b23bb40d88eb52322490c8fc521fa31a4864931519181620fd424281e91e42108c2738067243e0e0479084e701da02240338823104a222443d87910f4a02fc18a831d1da63a5c20583951c8a464496641b181620fd41c083f11e5a03b4044806716260bb474b824704aa39bc020807d0eee22643aa80190362494a92cc1e91e22121421180cf09ce03b4044806703ea0b6c75a831f017e1e444448823243f486423942db80ce2c4c1768e9704aa0c8c05a8e6e83d307a428482db066a0ce4197831301b603342c681f7004a02243979259098a342426984c9083a4ba497a80670d7a1944975921f1d114bae03384f524ba4baa97ac0eb01c2365a975c06710461f342398481247e3a12974c1f70112019c2558ea91d4e038401e84f525d1496619a8339065e0c4c06d80671d563b2474680eb243f093435e865108ea172461b41e985b60cec18980db019a163439781e91dbe3b8477284c50992132c20e842083d30b6c19c832f0626036c066858d03ee022439781e9243e131426484cb083a10941599258a5d3120495d52e39072144a92cc1f7011249647668f0b1df603ac27a926989021dea92cc1f70112019c07684eb0842263c744521f80ce3c6c74680ed09d60934604c2b308e920d635182e285b74a64361802505b620d42c681f7011202c439986db0e621b9427285031e0e3b849758f1b07ea161c966921f01da0e0408785730b7a1d7c60483150c1e102c76448358b1a07dc36180890162033c27285031dc23c6c75583f101da2c4c1748e8d23960d4c76442dba5324bc40f4831f24b216340fb80250112019c9668f1b021e03b4275883483d316340fb80890e5e0b6c0f480950a0600ac2645259a532496255ecda1061a0bcc55e525980e200940f4831f25e202242c68f1b01da07dc03384eb017e1e4444488230f1e226c3d7878d11321ddc03880b11e0e12140db8107002a00141f1c47100f60abe2b6818b030507a62c681f701120b6c9648ea9055e07a216dcf1b09d605a47834025836606d416d802507c60cec92c8eec87c737fc05892591dda0fd41f8838107ee3074974402583660224033802507c614249348313065e0cec19a8d111d4a084c75f80e1007a0bcc946d26701310f9601580dc87c7009404487330e5e0f9404a8503098a1324265841d084a138c04b926906260cec68883e31dbd49a697883e5804a163416d81b501624b34770833b07ea0fc41c083f7183a46cc71d40258b1a1cbc1da92690052009401580d301aa0bb41f242db836a06cc16d925925c63bb2929cf2d0112139c9468eb5063a494a946cf2d09ce022404982e923960d4c769525981120ed475a809316260cd496482ed1d2e3c841238255064639bc020925925323cb292cc06701da139c05f878f11361d649468f1085b701c493482db1dbe0cec97a42db80e249a42c681b503660224033872f09ea496497b850909fe4a6c6888ee101c200f404a84c50992132c20e809b0f0e1e14444889b0eba1e3c00c82db017d4bde2c6807124d21ccc39792eb012a140c26284c90996107421284e3012e4bd4189833b0842344297ac58d25d64bc628186c2a5d74b8c77052e78676) (ReplayFast.packedGroup 6 0x2fc3c88889104602c4397865d08f215b42f780db05da091c23a476b8126022403380bf06520c0493d82e905da0bbc123876b0f1a22643c180891cc6367c02080988ed7022403380bf0f1a22643c18f3b00821dac98ec06725b53cee3c688990f06022479d8d8aa6370c9c04481f500ce02fc3c8888910463aac73d8ea9263302c4033872f0846197423c91910ada3abc27e85eea62f00949898f3e879f1e4444487cd0f1a22643bb8ebd01262c4c74f83cb046602c403383cf0652092490e82ed0532062c014803307020e140c08e04a62b0ce436153138a0a394c75952a3870a4692923d2411e0e3aa427391b91e15490627784e91d5646e478d4f0186320c8c73f4aef80ce3a247548093066a491a3bdceab237205a2129c5052565027e08783850ebd0096012809f04a63c445778f010ef63bb495191f903d64902951cf4325460c8427b808900ce093496dc65d08e91dee780808903ea0ed43bd4f0181c203b496d477b9e860c847808f1109ee1dec988cc37261f1ab461853058996144a97dc18b030d2bbe012809f1e86094c78884f7012a022475a8b131d2e0c9432e930515de3bb40fa92faa60b027c75a825301d64c141948ed2a5f73c043bd8f109e031cbc7888481090a3c042608f2c84a7009404f8f431e42094c07480eb01c239147698da908163bb493d8eb525f31a741da8c30a5d3194c61552d59d2e3d0c37186db1e224b4633892b58cba30aa93dc3292569094e04f8f2104a649ec77652a39d2e4744006527b804a090c934c0b11a230cb49814aef811202c4033809316260ccc8c98e9705da0fd41f882ef064a091c1c083f705321f443e4885d11321e543ef80bf068a07ac769840b1c89094e012809f1e8613cc044806703ea0c9c05f878f11361ebc3eb883304a6484c9688eb484a7009404f8f4309e602240fa8067064e02fc3c7889b0fae3a5c1298eb50d3a0ed412682e284a7027c0128f4309e602240fa8067064e02fc1298ed30d77024c193922505de0bac12a82fd1cdd094e049878d11321e0c04f808906524ad417492d51b51027e01280b125f6027c35d825315de03a407080ed1a220cdc404800c95df027c01292fb0d76094c79f8321012a4b7c0fb808900ce1cbc05f878d0f22226444487831072208c934800d1d7e3b7c2108ee515de34423e7c2f30f9d49a601292df013e4bec35d825324d23cfa210c09500ce10828efc485012a019c39791dea4d302c419583e5011207dc190926923a23b92934c32b00ce02fc3c688990f7202c49348067106b02fc3c6889910721e444448823012a108639784850a2e144c2dc84cb08e21074263425383ee02241da825306564be4129832b0841094e03980950162094c06f80eb01c203b406e8b0109f61d14766883501da02c404a807301be037427d8f0b01d63b34938c65324870adc79848358dc61b6c61782b70ccd094e18f8253084320d421051dfa4a611dc20e85b91dbb49ec2634421a5be0c7c03380bf0f222224411878d113220e43c18f191db63b742108c369dbb02543978b011e6a2bbe17984fb0f9f4aac9834253906a02c41f292df00ce02fc3c9887b10161e4444488230f1a226441c877700e63c6479a8421090a0fa41c087cf0ca20ab41298e77008201f23e7c4850ef51aee04f92fb004a1aec57787cf01d603840768d11065a49c23e7c02525f6027c35d8aef012a1cbc06d84c9084a107418992df03ee022403380bf0f22222441192a3004a3cfc0338edf1d061f3c76e4aef812a1cbc06d84c9084a107418986db0dc619c416992df03ee022403383cb076a0cf48ef80bf01c203b426a8b010e8a30bc32e8aeea3bf20d43c8888910461b6c371867125be019c74f8f191e0a477c24085c708e11aee97d80b124861aec07480eb01c203b4688927110130f942058e3e8d77027c01292430d764ba496f808903ee3cfc1908067017e1e4444487cd1012090c74152e984863b7a35dc02525be02240fb809f24863cfc1908067017e1e4444487cd10461e3444c883925f602c41f292e9261e02240fb832100ce02fc35d930aa61f02c4210930da6063b7a974d2e91e151aee3c688990f7202c435d92699dbe49a420585f31c714c2e05893099d064c0e20283f08d771e5442e887d06421aea97ec38107e90f9604a872f07c94ba619080b100ce3a44772824d0cba0fd41c082a0a4d33b7c1f8840b07ee089c71c5243804a4bec04f81f701120ed441a9242a4bb109407c84e2a487490c07080ed1601490e74f824d063e1b6c39786e30ce2025496f8067017e1e343c787911132226c444877710721f5c41182dd24863b6c88e82f3084a36bc26b84c6a4871cbc78c809525be02c48ef84211e6a0f9627d810507ca1322210c067090a10828efcc2f231f195c1658f468843025439785c70b7a11c4288841d0996131a04fc0250162027c21092131d4a0cdc1fa83f1001a0e041ca83f70816379c715810f18391086012809f1e7e4bec04a92df03ee02243978421231e036c18983330652132476f8e831d7e109432e80eb24d23b728c7c421004a3cfc97d80b1260a463c119831b064a0fc42028e7ea31f1cbc04a82ed006e131c26584c909f60ba417792df03ee02249814421813e4bec01292df03ee02240338ebd1cf63a941928421260a49748c74421804a3af473d83251d52))))) (q (q (q (ReplayFast.packedGroup 6 0x141479f876b0d3a30c20dac83b004a140406d803b016206d46c38ee107ea0fc42058381072a0fdc71d8c1d1be9361e2728089004a141479f876b0642019c0d980bf0f222224411878d113220e4242898f8e5e108c238856d131e179241dc03b004a1dac28080db016220ec6c393031dc1361e01285050db61b8c338803b1e7e036c058869d18561974984483b807600942828f3f0ed60c8428084e501b602240588067036602fc3c8888910461f34985824d0cba464415092fd1dc11dae012850500761dac41d9213001a3a9241dc0250a0a13f43b584851e7e140427280db019e06bc37186db0ce220ec17482ef1b0e06cc9888c2c9b0f2fdc04480671e7648947644bf786360c9473f483b80ce01d47518e7b0cba47da3b5c03b0ed6484c8e88ea48ed700ec01285051e7e140427e84e50112019c37186db0ce220ec9388bf70ed649ec7528e7b08160c9498c91fd24c91dae01d8d9b0ed6102c0f58d8697ef1ccc04b84d109be2fda938c34718592fde5fc8bfd0d5a2fda41dc03b004a139406d8089016206cc41d80b30ed649ec9818ea48ed700942828f3f09ca364c3b58d8e907700942828f3f0a0213947558e8d0ed70c943b540b3807a108c268809b0f0e1e14444889b104620ec782403b804a1cbc01d80e901da02cc78590fd1c71490e1c28beb8d3a2d92580c4fd1e1502ce012803b01d203840769271011e03ac8868e85076a037c05880750e5e1b8c36d80b325a24acc9218b010ce234242628e9109ae197477f84a117d54b46039832b01b902ce0128501016549c63978da321fa361a921c72f0dc61b6c959867103d243f471d8e4b1c521a7495a41e99e363cd434e81e8a21b1cbc71790fd1d993a163978e6321fa38ac93d8d869cc7368c93d8eae9b5f3af493d8dae816700ec07680e101d602cc012806709fa141488e8f1b1d9a368c211927b1d5e0ed434e81e905c2226c4108e6324e211ca731c0eb01da3b34243924285c31ebc3eb883305c107a637186db25a23a4201dc02501621cd43978e6305a60c7c1da803b0a0217ac992910d03d2444c76387d509aa4c54991809705e63c64358830d15911f5627693151e3107a604a872f004a140426484251df202240d787350e663a24742824d0086019c245807d0eee22643ea81e8a64f1a8c16e4e8589aa3c2c04b8e84a21b4c94012803b0a02398c18f84f709d2443498a8efb812a1cbc28084c9084a107401a802b1df6342487e87350e6606bc0f14efb863e022405880671d223bec1268043090201f43bb88990eaa1f2400c918d0216043c1c08dd51bf206740c0510d812a1cbc01285010162131404481af0e6a1ccc8868e851e69444e04a872f0992109401584c506560f9406e80f922254c9601d80950e5e009428084c9084a02c420e85ef0ada398c18f808903ea019c05f87911112208c787806708e23bfe2408efe80773c7c0128e6300764c6c1da84e70962139499192b31c054c8e1e587350e5e1cc47858ec721fa38e420d932187f22f8298dc4ef1e3d00ee731831f03ea022403380bf0f1e226c3d787d710664c6c01d8025263e3cfc98a8025263e398c18f808903ea3a5412692f71e314abe03392ae813f07d4044809ea63f141478c403b9cc60c7c04481f500ce02fc3c7889b10661f5c3d7803b26370b8478f52fb80ce002403e498f8be2145a25bc347131d0b861da831f03ea022425b403b804a0b8401d8f2724ef141498a403b80760ce479f42e185c2398c18f808903ea019c05f879111121f343c7889b0fae0ed493b8e8d1d92093416e923f05e2195c73282c51e4949de731831f011207d403380bf0f222224411878f11361f5c3d7878d113220e41da82d307960094058872f22fe4bec88e92770bde0cf42b682b308f10b86012931b065600ec9488f268077398c18f808903ea019c05f87911112208c3c7889b0fae1ebc3c6889910721ddc1da802501621cbc8bf9277090a3c1423884cb095a13442b6803b12da0b842f782ef019214140558daea637009498d82531e4d4c6e731831f011207d403380bf0f222224411878f11361f5c3d7878d113220e41da802522fe4bec93b832f1e7d4bee05880670e5e12147828471095a15b417185ef049a141474f52778162019c397911d0bde15b423c8651241f1b1c79f511d89fa141479a4f0580ce1cbc242847124ee1442731c1f5004a022439792fb012a140426284c9099600dc2128e63262e4b2417682eb06520bbc7828f191d8e3be4276804309aa483c9904f0589ee13a47828b01223a010c8a9809ca62f1cbc0d787350e663aa42748eaf26273424742d0fd03c5398e39780b10a0217bc2b680950992109420e802b006e0f2c0338eb316264b241768233065202fc3c68791113222243bb8823223a3a147318e889d0b019c23884790902197474252fb804a4c4c7018cdb262e0c9c0fa802526361dac97d81f501123a541938067017e4c7c0698e6381261e4444487cd0f1a22643ef8777064e02c40338ec726420bbc1758033048e095414c8e6307020e1490e8df303160602990c32706914c7e04982e905de1e3444c87df064e0d2476352fb81260c9c04481f500ce02fc3c888890f9a208c3c688990eee02c479d8e8d068e0a6c14f8247002e001c1c0838505da11e403c8df501a615b497d4f3b81123a54211809300ce) (ReplayFast.packedGroup 6 0xed460c4be9837a001403e43e79dbe3aa41f38f0695f707d40fb8eec8eb748642eb4015856a00522ebc7911112208c3c7889b0f5e4644929803b1dc100569348014879f2bec05f41b3863a463200ac1b3004a00549598edf1e7e3a0c39786e30db60f3a00ac01503663b9474180250e5e1b8c36d84ff1dbe19c4266c4cd1e7d06ce00a8025036613942eb92b30eb61dae39781af0e6a1ccc70193131e151d6e39784e5016217ac01281af09ee380c79a8095098a0f94260851d06523bfc95e8be88baf175c96f8f4309ee367a2ebc4e5256506ce0d980150bae07d40448067256608cc05f87911112208c79f876b1e1d175e012872f0dc61b6c27e8505223a2c0474883cf8ce213320d9c015004a02c439781b325660f3c74b8e911d3e1d140828c1b13e227cc06e83b5256d0f3e0fa808900ce06cc9598233017e08cc012872f0dc61b6c3388d9f079e133632e8d0a879f1e3c44d87d7004a022439783cf076a09349938c16836700540d982331dba1b8c36d86711d2a07d40448067017e1e4444487cd01b6033c012872f099a197460a8d0d076a0f743a28eb5248a0a82266c1f50112019c05f80250e5e3d0c79a83cf09f61d6c1f3c3b50d36305a0d9c01509fe3caa00acee9002a139427484ed25663c6200ac1b3002a4acc11983e68973024c19480dc87cf1cbc05885ef0ada4acc04481f500ce02fc3c8888910460abc78742db812a1312157c067090a0b6a00ac1f50366009404480670a0a140411980bf0f1a1e3c3c888991136222441c8833104600547448e8d1d3e108c6888f04802b02240fa8067017e1e3c44d88330fae1e3444c87830a02036c0678025002a121498f8f0707ce12e425a869d0012133200ac08903ea019c05f878f113620cc3eb878d11321ddc36d85050dc619c428080d5004a005478383e725f612d200ac08903ea019c05f87911112208c3c7889b0f5e1e3444c8777004a02c439785d7076a06f460a8107002a0014087865d08e201ec1578e048baf02240fa8067017e4c041e741b38366175c76f51d189d63c422ebc5d7036600949598d9ea2ff019c05f878d11321ddc03e800708e9175e0d98edf0366009403385d71db93be61da81ba9dbb00946cfc72f1e223c64619c7451a29175e0fa84e501b6033c04485031e0e3a2419180bf0f1a1e3c44c889b0f061ebc3eb883307ce12d4004917f099b3aa493d82e91b3e0bbc04e43e7864603240678089099613342688ef91b3e49ec02d8ea925ae02aa0d9c0250112019c39786e30db613a424281b3256608cc33883e71dda3a0c79f81f70cba02fc686878d0f22226444488391046145c2df82da87cf06cc9598233090a13a40128089035e02c4033872f03ea02fc3c787910f26226c444887b0f5e208c42c82db0ada0f9c0808c33012a1324015803501ba0ca42eb81a1030530ce3c8888910461e3c44d88330db61b8c33884e9004a022461992531e7e0d1c32e84b51a2347d42688e7b24f6363a619c72f084611bc7908f2714531d1468643e7a5661e4444488230f1e226c3d7878d113220e40fa83e7090a13a451492530cba3a5c6198e2887cf142439887330c1e00943978f431c960f3c2f983e69453009404491d085b711c423b841d0846263c1a38f268367121427480250112019c39786e30db606cc7768e8303ee0b6c79f82330ce2197405f8d0d0f1a1e4444c88891072208c28b85bf08ed0b6e06d84e9004a022403385031dc2108c16d8821a432464216dc8211046226c44488330f2212d405f84d1063a366c93d8ea4836712142748509011202c403381f5145208cc28380bf0f1a1e3c3c88899113622243bb88390f5e208c8fe856d05b606cc688818b033201ec004803f24a6377432e8dc09a230354067872f0306344401a85f11db906ce06a8025035e02c439a87330366060c0ce81e085b702240fa8067017e1e4c43d88590f1e226c3d780db019e00940d785d71dea0b6c1768573048e4c746f251fd8f222224411878f11361ebc0fa848509d20094044806708e2474600a81b8945307d4274808900ce28a405f83231d2934460648413048928a628180db09d21e3c3c8889b11121ebc411803b2432494a0d9c1f50112041c0dc403b83ea00940448015084606f41da877a804b02c4012803b036603a407580ed2216344488641b3836647f4514926923f906ce0d991d11e7d49c679f833b0162489a924c0bf240605ba8fec03b1dd1442e397910aa3ef4c4c77051d180764b9c774510b9dca43f47194f3b890a13a403386c306260cec19a8ea51d06093479d8471083a108c4c78ee09e77209c42e87d105660a6a6c3c39507e906d632881b490130cb4404476b8ed610742118f1f131f1cbc41dc09509911dae27b872f016217bc2b6806708f2197474a41b588ee442c28b41b38076009428281b31dbe090c05880db00764c340d9c03b004a141427e81b31dca090c05880db0076009427e81b326063b920d9c03b004a141479f850109ca022403384850ed60c840da883b001a3b8434e8c31036602fc3c688991072133c289483b804a141427e81b51e7e1dac19084850a02139404481af00ce1b8c36d8671131e1a7441d80bf036630c24c7c0b100ce3b241a3924890771e4444488230f1a226441c848500ce263a0dac03b004a140441d81b523a23b820dac1b5004a)) (q (ReplayFast.packedGroup 6 0x2c4c8c982ed1d220bbc1238317224500ee96b807f002a00940448067056600ec9098b75017e1e3c44d87af099a02d476f82b307cd02d626680b500fe0acc044806725ae005401d921316ea02fc3c7889b10661e3444c8783004a1cbc26a8ee51e7e3c3c77080951a1213ec3e78d9a89ab133403f82b30112019c96b80150076484c5ba877a899b336c01d40b580fe0acc044806725ae005401d921316ea02fc3c7889b0f5e0ce405a84cd1dca13fc36386510cca3b7c5858ef0899b00941f3c0891df102d619c92131d5e13fc36386510cca3aa45858eb8807701fc15992d70112019c01d8233017e1e343c787911132226c44487770fbe1ebc3eb87cd016a0f9c76f802500fe0b4c58082330566022439783b5182e06f400982dd05e6135426685d795d23a7a266c07f0566022401283b5037a0014083872f12be306c0588067231a48fc03c8381099a062c0c092d287cf3ba474a807f05660224033803b046602fc3c688990fbe4b5c012872f07ce0f3c79f8d15099b1cbc35685d7182d0f9e05a8ea8879f024c05f878d11321f7c1e784750702091c1ed82eb05de0d1205ace9500761b6c3718671004a1cbc266403b80fe0acc00a8089007647f41f392ed13d602d474149eb8112019c3bdc0bf0f1e226c3d780251df10f9e03f82b3007647f47298ea8856707d40f5910b15f500ee01d82b3002a4bb4012808900ce02fc3c7889b0f5e0f9c77c8e8287cf1e4444487cd09fe019c16a42b3802a4bb496b807f0112019c7488ee5049a07d44f5847505e2195c73482c51e6100ee012808900ce1cbc1f384ff2372486c75281f5017e0acc3c7847b0902226c75387af1066130401d86c30ef6031c25a84cb0a510f9e96b807f1d223abc772832301260cd417682e903ea091c17789ea80ff01fc27284e909da3c6497383e695df0ed41c28b5c87cf13a42768f1909ca1b0c19a8ea9004a1cbc6888ede80ff00541f3824300fd175e1e9834a80ff01fc2eb8edf242601fc6cf45d787ce01fc01285d693d7022403380bf0f2222243e6802523120a641c083da8eb71cbc61945d78dc61b6c0da8f1887cf01fc05883e706760fd41c780151d8e4b9c058833b07ea0e0404480670a0a3a24788831703ee472c05f924b1d510f9e03f80250e5e175c90993150a060f9a2ebc07f1dba01fc2eb875b011227ac7418e53062e02d475249eb80fe175c18c80250e5e344403f875b0d7a19440448067017e1e4444487cd15dd1d6e044806701b6141457d8e891dbe0c8c05f879111121f3490c8e8900ce48fc57745d7802a3b1a05ac24d25ed01fe00a80250dc61b6c03f80b5001a393a0dac67117ed02d603f80b5090a009405880670e5e175c57d8f3f0bde17ac5fb856d0be206d22ebc07f0bae484c5288025016a121404480670e5e02fc3c6878f1132226c41c88330eb63cfc7528f0f13d6144c9558ee08eb701fc2eb921314a2022403380bf0f1e226c3d7878d113220e43bb8025016a1214058875b076a2fa23adc72f1d7a345428b87450be217ac75a45d780fe009437186db1c9d05a63a2865d1a1901fe05a92e7016a4c54058872f00fe07d457d85ef0ada3cea03fc0b5090a005404480b100ce05a497680bf0f1a1e3c3c88899113622243bb87af10461f345f483b51d0645fc8c6807d00fe19441c0800903161b1c23880d30ada059c0c38dec82d300540b485d71e020c5c74145d7816a12140448067017e0acc9648335178e175a159c0891cf60acc8bf4169802a3afc75192c902d102d600a80250e5e02d4909875b001a361c0fa8afb1e7e3a9428091f99dc21a746874d87804a005405a92130eb60034528808900ce1cbc05f87911112208c6c38f3f0d2e343a5f4c0250112019c5f44d878e5e3a9475e8d151a1e1d143568eb523221404755475b816a036c05885050eb62bec6c391f88eb702d406d80b123da1d6a90fced30ae637aa3adc50301b60054044806725fa140c05a921301b6005404480671d4a3a8c18c875a816b009437186db016a393e3388f3f17ef1cbc68a8d0f0d5a342a410cebf256e3b6a25dcbf71e7d02d606d8485002a02c40338505016a02e40fb8afb1d2e3b4c1f883f507ee0e0425d921f1d6912ee06d80cf05da0ba412382ef224502d600a84bb05a602d40d8d28f063a39fa05ac4bb0162036c05a83f50702140c0448067017e1e4444487cd104206c474648218112019c05f87911112208c41044bb81b602d428180cf090a0054044806709760bb412a922d25ae0c5c7468e4f008201f43bb8899103e208296bc0151da148b606d80cf090a02c41f883f709760ba41778067017e1e4444487cd231202c406d83f50702033c9168e7e89773a8c73d831725ad02d628180db019e121400a808900ce4c0497d82ed04aa05a47418ebf1cb60c5c05a41698a120054012808900ce3c040b480bf08461e3c44d883309761a8425a53018a06036c00a808900ce4bf6976875b8eb602fa97dc0db002a02247518ea51cf60c6496bd21922fd444e3978f2d1e36444c2f551d189ca1cbc27484e723a217ac8898f0693e71cbc75e8ea51d5e1d1408289f301b92c065808ea9248a3b7c78892b78e5e0ed43a28c1aa48b3c648fec4ff1e1547d628284ff1e593cae34e8f069e1f108c8fa4f058e5e306c60885bf180d3b760fa8ede9b3f00943978ea91a23) (q (ReplayFast.packedGroup 6 0x16437386db072e0adc28085d7183707e47028df5106b1a746f345d7a3aa03b4272801500b2019c41a89f3011602fc3c888890f46175c033865d1c0a3774603c385244120d636d86e30ce203b427280db019e019c0128f271d1a0acc6fa8dd1049a022c41a42b7a3161b9c36d839701b6033c39780b1038600cc17691d50232041c01a848501da1424272801500ce01fc28384c7099628a415b92d901162fa605f878d11324b8a592d19b1c9528a600a807f0db61b8c33891d500ce3d0c75a8e971bfe375c045865d049a20d61c2818f23b62f0a15bd1d501da019c15b89f3011620d24f9cebd0cba39ea15bc6db0dc619c48ea80ed00ce257c04582b692bf3af473d8de70e8a0e145e1476b802a0164711876b24261a5c706476b802a388c193848501da139402c872f0dc61b6c3388e0b0cba1dac94985011c3e0f7c514476b802a019c93d919d1b090f7e00a8e231c16197436d86e30ce20c9c076850909ca019c03f85071c3e1d1450d82b7817e1e343c88899111220e441191de80f7005405887350e661cbc19784cd10660adc7098ee50122070c013811912be005447a8e130e5e024405881c30232372c0c792a900ce139428185051dc23bb476f842300f50ade19786c3056e1334419801501621cbc36d86e5019e1394281850500fe27cc3b58e1b23ea3c6c8c581c3011a37e42c381070ae6338460383df164927ce00a850500fe139406784cd10660cbc03383db01160c7c05f878d11321ddc4f94b2587ba1d7a3b5c2b50ed520862b9923a8ed70054282807f0a06139406784cd10660cbc058872f10423a341598e191e420c8c045876a90430054282807f09ca033c19780b10e5e20840e1803305da2c9418f8bc7864639ea592c4cd10660cbc01d4821802a141403f84e5099a20cc1978e0b064600ea15bc4cd10660cbc00a80b10e6a1ccc39782b71c263b9404881c3004e04644af801511ea384c39780910162070c08c8dcb031e4aa402c806709ca140c2828ee11dda208476f4b018122070c013811912bf257c06e42b7865e133441982b70d8520ce00a80e901c203b471f8da3038e386a15bc0150a0a01fc28184e5019e0adc18f808b099a0cbc05880670e5e02fc3c68791113222243bb87a313e620cc70d91f52316070c6fc810702322ba62b9923b1ba927ce00a80b100ce1cbc70b918b038637cc08c8dcf13d700fc0c780789067005405880670e5e00ec70c8f212316070c6fa8107023215cc91d8dd08ed7462c0e18df5020e0e1459242b7899a0cbc00a80b10e6a1ccc397876b056e484c7578e0d23a202440e1811910664b444afc0f90202079a419c0151c1a462c6f3872f012202c40e181191b86063c01f805900ce140c28282b31d6a0f6c410c4b300f712142b9807b0f9f11c43ccd1bb0eed133627f92b2836b0054058872f1c263a9404881b4856f4acc3b5832f002a033c2818505056e0f6c159807f064613323b5c0e101da398a266c08d09ca0cbc00a8067017e1e4444488230076386c8fa9219231648cc6fc43db802a02c43978e17036a3aa215bc01501621cbc70581b51cf50ace00a80b10e5e386475581b5a45e070a03fc1f903fa37fc8c58e1e80774864012c067011a49948c84015802a03a40758025007638bc121833b236500ee9348025802a03b407580e9004a00ec0da807f221a2084769407f856a06d40588025002a03ac07080ed007601fc39782b31b363cfc68491f885671cbc01281b5076a00ec60d8c170dc61b6c3388c150d5a3a7c8c78f18836b00540758ed10162009400a80eb01c203b401d807f01d21b8c36d8daf1d0a06d4039921306563ad41f289f316020adc75c86670ca628aa0dac01501c200ec6d7802500761b8c36d81b480ff1cbc37186db1d9a3b9479a8e63076a4adc60b8c1b1e5a1a743568f1b182a1404889867080770054075803b09fe4acc768403b802a03b407080eb004a3b347728e63076a0ad4197872f0dc61b6c90c8c15059619b200ac01500fe090c03f803b09ca4b9a03fc03b002a009439a872f0e620acc1ed92df072a133403f83b5182e306c3588f4321fa106c72583e787f22f6203fc03b07b64b7c03f8f3f07ce3bb21edc03b07b60ce427286c287b71f3c76f87cf0ed60f6c1598015004a1cd43978731076a1e6487e841b17b20fe471c47999e6e0acc1da80250e5e306c01d85c118224a2400a87350e6220cc3cc829c9067009405d80bd0112019c1c0918d0fa221743da81ba8f9f1dac1ed82b3007606bc39a87330e5e13bc27a87cf23ee3bb23e7c03b09ea13bc03f8015004a0ed43e78efb26351f3e16987350e5e3c84684830d1b521dee1798ac08ed70acc03f8ee51e1600ec272931500fe13bc27a8f1b1df63cb21edc03b09ca4c5400a8ebf05661dac763429d87b60a723b5c03b00fe005427784f51d923bec76942b3807601fc15992df1e7e13dc3b58f1089ab0fe414e44cd80764b7c03f8f351e5a0f9e27b876a872b48a476d42b3807602d475484f524824c5c75a40b589ca394a01dc0150076090c01d833b00fe02c41fa92d7016a0c541599299070202247488395262a37e48fe91f5021e07cc59242b3a5ae02d418a80b100760cec1fa838100fe0224033918d0fa221743ca80bf03ee47d436140b5a5ae01fc01d833b253602c41fa838107e20fdc0338eaf0126) (ReplayFast.packedGroup 6 0x23400a8e0f01d6019c23a8b0b049238841628e088657024c00a806701b60bb41238475053601fc93184851b3d00ee01d9315007633848c5832b0f4b07e46fe432b804a00ec6708091231602c41ed872f038604643618335020e3c040338b010bde15b46848e7b1bca3704746808b031e05bc3cf87a5113221ec3bb8793065602fa684c03b0d7a00ec39780b1160217bc2b6802519c202448c583db038604643618335020e3c0403386511a1248fc045824d0fa24abc42e877f0f4e0cac6fa838502e50cae37386db072e009400a80590e6a1cbc39884e709620cac14e90fd08352c06012803b19c202448c580b107b61cbc0e181190d860cd47808067160239ec96e8de51b823a5c045818f2512478a580c02500763384048918b01620f6c39781c302321b0c19a8f011a121af4580824d0116019c32892af247e13c43e88dff1bae21741c2818f2429291e6f98a471b9d34266e18a471bcd338600a8e19002a394c706869b00b12dd67468b019bea3744523c385031e4692419c01501621cbc36d86e500fe1dae2c185ee87b703a4075922b25e90c8621184ef011a3c0439780910162070c08c81072316019c05f878d0f1e1e4444c889b11121ddc3ac87a30f9a0c841ed86af9bca3704357923a87b71cbc04880b103860464083918b00ce093400c803f1b660e148c643218e5e024405881c30232462c6e18de7064239ea03dc0151c3900ee01280150162019c39780cf01b6139427f8505106601fc03d918b038600cc08c82ed07ca00ec7838df31b9e023401f818f23c500ee01280db019e1cbc058807b038600cc17683e50232462c00a850500fe13fc01d86bf0ca219941ed43e5a5da2dd475143db8ed63cc47578f1b1d9a022c92c42b39066019c6e18de71d5e00fc940403b81b6033c39780b1004a01ec0e1803305da0464083918b002a141403f84ff106613940338f010566022c05f878d11321ddc195803b1d1a37d41908dd0865720cc7488df91baa0c860c78a40807713940128f01002a141403f84ff1066036c01d407b802a141403f84ff1066139406d8e0f1c32386c70b83190075009600a80590162019c397807b004a384c47a8f3f0122070c95480350232372c0c7832b01160c8434e8ee109923b7c27284fb0a0220cc7728eed090a07ec523432b804a06d41948ea4804b01ec05887330e5e0f6c012921306562c041f28daf0a12025426284c924ba4b42012c3db002a02c4397802519c202542648e17006a070a670c02500f608cc1ed801500b202c43978ce10122462c0e18b01020e04641948a291a121a7478f4d09a3163aac6f381f9143528a60338e051d7a3a7c0fc83852332343250dc72f012202c40e18119020e462c00a805900ce0234279869d1cf6370c6f3818f070a05b43d2887b0f2602fc07480e11c56071c6c942af802a01fc39780910162070c08c81072316019c75e8f431a1a022c96f87a510f61e4c51480be804b01ec11983db002a02c4033872f004a17bc2b682af012a132401b8035083a452c7118e0b24be13dc23c882710ba1f4463b801500ce48fc70642af87b61cbc05880250bde15b403d82330db61b94157918b0b050abe701801500ce388c7058e191b5e1974211830108f23824413824910ba1f4414d40258db601ec371867104660f6c00a80b100ce1cbc03f8025012a132401a841d084a452c70a8e231c3e497c24084f70e8a11cc50d882311121e4405f80e1106634246c240258db601ec371867104660f6c00a805901621b9c3728e03004a0abc8c58b01072e161c194895f011637b434e83471e4237d43a28d869bdb1cbc04880b10386041c8c5801500fe381477a8e9f070a1d7c514c0e901c22c92157c6db0dc619c400a80b11c36388c7058e1f1b5e04143a2865d01260ca450c80dc804b01ec701801500fe08cc1ed80590162019c39786e70db603b401280912316070c5808397020e0464194895f1452022c05f87911112208c3d182af1a1a15cc8f9402581da380c00a8e231c16386432e802496031cd4399872f160136be00a920087b70ad41ed45d79bce307471543e5802a01640588e1b1c460f9494943db802a0f6c6cf80db019e0164058872f0bae491470b81c300660bb4754869d1e0e0f947854d9f81b6033c00a805901621cbc27e911d0a02386c78d81c30d3a00cc1768eae8baf1b6c03d86e30ce20f6c06d801501621b942eb83e51e6a386c7488f2d0cba462c3a28df90b0e361e2b98cf48baf005403f807b0466036c067805901621cbc37386db0bae462c0e183970066041c08c82ed1a2203a4070895f164a1a7471d81c71b41257e36d86e30ce23ad44f9895e8baf139406d80cf002a01647118e0b1c324a4c046927b05da361412380e126390f6e15a80150bae0f6c03f807b0466361a1edc0db019e005402c931f0a023cac1ed4d8781da139406d80cf0162019c3978ce12316070c019810702320bb47548e891be6373c0458385031e47fa688c4e5002a016403382b3011602fc3c888890f46343434e8e8d1bea301c6e84d0d80ce38146ee8c071d3d0ace27280db019e019c03a82b31cf6379c0468385017e480c9114ce1802a385a3b5c48501da139406d80cf00ce00941598df51ba2022c01f818f148d175e03d876b056a0ade06d80cf0e5e02c40e1803305da0464083918b002a)))) (q (q (ReplayFast.packedGroup 6 0xcec1fa8381016e1f4436186bf10ba13fc32888271c36464470b403b816200ec008807b036201d203dc011016203a407680b310120f6a03ac03b012a02c4397802500ea070c01a84c901b6139428184bb00f501d601d8025002200547058e0f062e01d4121403b802200ec0dac0b103630cdc8f6403b802200ec05983db0177101467240b381d603a400880151752381a01dc01101621cbc01d831307e20fd41fb8381016602448c581c3236600cc083840505da06c42eb40b3802202c418983f1002a382c18b84051c1d00ee0128011048600ec27292e7002100ee008803b254a01ee39780910162070c08380332316004403383f107ea46cc17683f707022f242eb808b017e1e343c8889911121ee43d1822302da378201dc025002200547078e191c1600ec27992708077005470c808d002202c403380bf23961e446d78e0d11120cec3e6926107e900969348011802a02c4033872f004a004470988f50122462c0e183db006600d4083811900763b8426484c71dbe036c272850309f6140426581b505da2944776808b03f60acc05f403b802a004447a8e130e5e024405881c30232372c0c7802507b64aa402c808d00763a0c9098ea507ca1a7479f807b25de07ec93b8eec80f713bc76f403b811a005400888f51c261cbc04880b1038604646e5818f004a0f6c9548a410ef2226c3c2803b03f607b47768e332216071c6cd84d1013500ee01280111d7e005447a8e130e5e024405881c30232372c0c783db14821ddc44c879f0f1a0c5c046810700ce02fc0b784e509e215b42f78eec8023009400a80b100ce1cbc01d8095002201cc90983e500f602cc05780bb03de01fc28085ef0bd6263c26288330ada107421284cb2316385c7038eff0c0211c470d881f22120aba059c72f012a005405880670db61b940598f191d8e385c75480eb2316070c04580350992131c27284fb0a02132c05f8f0b1e22161c3c6875b0e8a226467c88390b721452059c72f012a02c403382330166070c1ed8035020e046426484c709ca13ec28084cb056602fc04580871bce3ad46c981c713990ace033878d0f22226444488390f460abc6fc8ae91e590abe24285128167005405880670e5e383c6ef91f11c4603ac27b80bf0f1a1e4444c88891072208c059898f083a109470a848108e215b42b985ef1c3d08ce00a80b100ce462c70791f11c4603ac27b80bf0f1a1e4444c88890eee20e441180b3131e00d420e84251c2a010c24083e28167005471184f71c1e03ac27d85011c36387c210875a80f7140c98a40118e5e00ec00a80b100ce004405780bb00fe14042f7898f106615b420e84252316385470b8eff00861f3c03e4011804a3c04397803b012a005405880111d8e385c74480eb2316070c08c8a468023009401d8f0100ea1cbc04a80b10dce1b6c37280112316070c1cb803509920adc27d85011bf23a4479a8f2d0b0e0e143a28573174500467808075002a019c7118e0f1c16497c27b80eb155201ec4c784251c2a12048bf926300220a6a03dc0151c4613dc92f8e0b0e5e1b6c371867109f614041958e1b07be278a03ac0150162019c28192c9131e00d4212914b1c2a383c70b8e0b1c1a010c24080eb00fa1ddc44c87c905a900ee00a8059007601ec9098daf2316306c01d807b242636bc39780910162070c08c802507b6462c00a805906424754059806700ea1cd439882331e3237d46e88eab007e063c04591b5017e13943ea92df0d623c6c79090fd08362dac1fc81ad14e108ce01d807b242636bc39780910162070c08c802507b6462c00a80590642475403380750e6a1cc404684b7046602fc27884f30962139c6ee8f431e6a063c87e841b1c9606b41fc8a648467005402c9213096e019c3c688990eee08cc34e89eb1b8508ce3c688990eee019c4f58ddc80f701ec8c587a5004a00ec119807b0e5e024405881c302320f6c8c58b75007608cc012807b055e0acc2798f3e85670ecc046872f012202c40e18119020e0f6c8c58067017e1e4444487a3056602344af42b380ce37ac6e38c071cfd0abe39780910162070c08c81072316286c51440b38076009400a8059055e484c6d7918b07b60c8460d8daf23aa380c1f08f1f0e5e02c48c586db0dca1dac8ea8067011a02fc3c688990f721ddc00a8059231612dc39780910162070c08c84fd1b3e0acc059869d1afe2c941fc822287c336bc39780910162070c08c81072316380c00a805900ce0f8404680bf0f2222243d184b70d5e1a7477a923b1bb91abe0338dc310423ad225bc8351c090f860338eab1bea3744790808b031e15cc92443219d923a8c34e8eda855f00ec012801504660f848c582af00fe20cc15b8d9e855f009401d823307c21cbc04880b10386046408380330db6462c1ed86e516021dac01d8233004a0f84048918b07b61cbc05881c30066041c08c8b011c06019c25b80bf0f2222243d186af0076009411983e1231612dc39780910162070c08386e70db60e5c1ed8e03055e0c841d9895f85de46f225bc6e50db6161c3718671011a3c9c6fa8f21068e15cc4e943219d924b1c6f5921f011a1d7a157c3e10122462c1ed872f0162070c019810702322c0470180670642257c157808b096d2c0606d82ed1a210f8636d86e30ce2380c00a8e231c32382c32e8b01185a0f8469f4b018cba) (q (ReplayFast.packedGroup 6 0x3bc4a78be117b212c42c680bf1d2e1e342f588990be21ee411342b38e621cd403d841b00a613fc78081f501121cbc04b85ef12563acc1da824d058e0b341598e4300d613fc1fc80ef17c212c460442cd802235d2163c07b1da10ace027806f011e1b9c37186db0dca0a741cb817d02f643ec21782c3056502be3c980be812f01ac398873500f6106c78081f5011202dc4958097076a0b1c0dd858d1c8a0fe40778be1096202fc3c7889b0f5e1f5c05782f1058639ba0ddc04f0e621cd420d86d30e5e1b9c37186db053a2f641cb83f9034643ec16182cf0c9a38dc71381bb1c910b1e02786d30e5e1b9c37186db1da6163414e8397034643ec16182cf1d86193472b8ed7037718f46094097812e1cc439a841b0a123c040fa80891d4638ac75a84ab01de135427880bf07021e4444487cd058d02de008872f1aba35846aa90ff076a0f9a029c07b0e6a1cbc05b80531cf60ed40dd82cd0a0a17ac1f0819f833e10721f0ce7f1cf63a4439a8733061a137c6c784d105e62afa166ce7b076a0f9474b41bb80a639ec1da807b1cfe1cd4399872f0e62106c71483f917b216341668e9680a701ec05b872f03760f7c28285eb00a60f8420e442189ce1d9a20ec04f011e03f403787330dc61b6c055823709ba021424d83e38cda1af21f0c735033f0b0c18440538a0a1cbc2f7856d0bd617c478087350e660c3426f8eb3076a014c7668da305e62b1456084ad157d014e6d384e7076a03f4035806f03ea022407384d1017e027c55f878d05e60bdc44c8deb1cae20e40cf80530a2211ec04243df80d63c040fa83df07c20ed41f28f2d09ce0f8a1f2c7330db61cc4372858d0afa182478243e381123b4c07980bf0f1e226c3d781d105aa375a1f0c04f011e03f40378f0103ea022439a8ea31d6a3abc07984f1017e1e340d582c311320214184883908f64c1405543df8e6a1ccc397830d09be0f7c1da83db07c23b3479682f30b1a2b021edc735061a1cbc6cb8da90b1a0f6c56043e18e5e134455f8bf305e6163476943df8e6a0c343978ea31b263ad4757858d09a22b641edc2c3239106ee03d80b71e021cd4399872f0e62106c166819b80d607d40448347076a0d943c7889b0f5e066c0dd81b7021e4b321b2c3651d9a38fc79680ef25950d9627380bf01e603c4717419b80de1cd439986db0dca078408b819b23990d1e39887330c1e1cbc7518e2b1d6a3abc195c3f90b1a17cc62c40b79e0207d404480111ab635c46ae8d6100d603cc27383b5049a02fc3c7889b0f5e1f5c16e82f31a9602dc0e88d4d05ab042c0db40b7876a1ccc3978731016e0b3628286130bd501ee03d8e1c8567099401c42af8b1a4adc15940b78e621ccc30780110e5e43fc6bb8d711aaa17cc608407f8e5e2d945ae84ad16ad01ee01286db00f6036495986e30ce21b9c03f8e8d1e4e0d1c1ed80d925663c9c39a87330402083c790874506ca0ed41578eaa80ff01ec06c92b30db61cd439986e707be0e5c03f820507c20abc36d86e30ce202dc16a82cd06563a2473d8e9b076a1a7497443e18db61b8c33880110e6a1ccc6be8e9f1c0a3c6416683851e8e195c5b192bd055f49ec0f1407f8dce1b6c1ef839700f6036495980d701960abc0b480b1059a01fc17443df80f60364959820f07c50f6e1cb8df5070a2f02195c38506560ed46f342d585aa0c4e1da8bea816f00446ae83b5062502c605b8eb480f701ec00880b080f701ec01242b78d5a2f3203dc08903ea01ea03fc07f07b60f8203fc6db0dc619c4397807f1d3e3a2474b8e9b0b1a194c5d3407f8dca1b6c2c3872f00fe2e9c5ce8e731dea3c6203fc58d1e8639cc15b407b80fe380c927807b01260ca4176802905d20bbc93d830107ca0f7c08284fd01b90f9603f83e3859205a636d86e30ce200443978d5b1afa35a487f81691aed01fe00880b100220054044807f099a01ec049832905d20bbc93d830105a6493c92383df85920f7a1f0c35305390f7e0088d6d0022356c6b88d591a960c8c02384d101ce094e933809c80ff0f7c709825300fd0f7e1298afa87b7163496683851d2d0cde39786db0dca1daa195c3851be6381425b92b4862700446ad8d51248635f2157c2af01710b5675e86e30db63aa433889f3056f1a545df40b98dce1b6c1cb80110e5e356c6a88d6521fe2bba03dc0b900f60adc90042b39e861ccc39882b2855f0ed4157869d186a1d1496a42af8db61b8c3388f191e86163416682ae8567183c1598f34856f0b2411941e983d23c2a159c72f076a4adc60885f31c950abe39783b5256e305474f86571e8d08ce00886e30db6356c6b28d6d1afa0ed434e8671256a35a20dac7d70022356c6b2824d076a1a6c17141b1802235540788d70817300441648d5c816f3af437186db1d5219c44f98a2a816702cc18f831d1d0502ce5e38ea481630b246a940af85ba004c12681bd1d1a163474b407b865e0b2c01dd15b0d7d0096008801585923592008c015036a004200ac025002a0044121801106764bc200ac015004a004401d824280eb21ec3ce403b802202c419d83f107ea46cc1fb838125221cbc04880b10386041c8c5803b00ea30740fd8e4480eb37840f88dfe802b009401d80af0172004400a80b100ce382c70780750126464c19982ed05de0fc41fa8247239d01d600a8e19007600440588daf1c1a) (ReplayFast.packedGroup 6 0x66e2c68bf6816f00443978d7d1d3e3d0c0d5858d07362eac1c28e05040200446be806f0db61b942be8186816301ec01d8ed1016e014c01d807b0e5e02c411980b9876a1a741ef81b5182d02de00887350e5e35f475e92bd1e860b0c2c683091cee025e1788ac080a73c7c02980d701961cc439a807b083600ec37386db012e083c1cb829d016e0ba405a819b1c52392c6f08385055e250c25680b883370bbc37386db072e0a7478081f50112066c1fc80ef12d612c434a819f9d3e01ac8c4419b8dce1b6c1cb8e7f1db64b1c15789430d4202e65b383d301522e5a05bc6e70db60e5c398873508363c0405b80b91c5238ac7258de1070a0c4a05cc29d03ea02241fc80ef12d612c425b8069017e1e4c43d880b0d2a07d474f8ebd070a4a7a05bc321247a4b0a04bc7310e6a01ec20d803b002202dc0cf8d611cfe38bc1ca8edb1da601ac04b40b78e621cd403d841b007602e405b83b50346066c725822f1c89066e1fc819a83471cbc5ec8be10b1a1a747a1419b86420e5476d8ed312ce025a029cf1f0e621cd403d841b00763c040fa80890e5e014c0cd819f125607a47148e4b056617ac2f787310e6600446aa804f0c26392c71486d30dc61b6c37286711c72160c32e81a321f60b3c16186471c6e3924713863d1a550ace0358b6b0126036c27e82e91c7e0bbc0799224855f1a544b541e99e020fe40f48e9f0dc61b6c338920483d303bc1fc81f501121cbc03581e909e602fc3c688990f72460c035809301b60ba4177918883d301ac07783f903ea022439781bd0bd646043df887b0f2602fc2778f18837b01ac04980db223a0ba41779184833f1cc439a807b083600ec397819f03d20fe40de8e9f24e63a5c2c6897f012d07a63978e4b1c8a163461941bd8e621cd420d81bd01de01ac27987310e6a106c04b84f300d607d404486ba837b03bc0358f0103ea02247a192df0b1a02fc26a8791070222243e682c30532092473b419f80221cbc6be8d5521fe35dc1fc874518bd066e398873508363c040fa808900221ccc3978d611cfe38bc1ca8edb00d6025c769819b033e17ac30981bd1d8e197491c9255037506f6049824704920bac1838e56837701ac14d419f80d638bc04980db09fa0bb47668ec7048e03c496d419b80d607d4044872f1b2e038c05f87911112208c05a80db246d02d60498735237e0ba204bcf0103ea022439786e70db616343a2829d18be0e5c0d18a93043e08742e980bf145a2162029c7310e6a01ec20d803b1e0207d404486e30db60cf40298097016a01bc495808f01ea037427284fd249e19c40cd83b503d210843c7889b0fae067c12682e11d3d067e171869d1c960fe45f1419b9d7a38ac1fc9204816b00446be8d5d1aaa1a741da9320812f01ec01d87310e6a106c02980b9016e24ac1da80b5012e067a05ac0b71e02066c1578e9680a73c041908e7f1d4648f41ca8edb12ce30d45f083d705c2226c3e5926d1d8d00ee01d8053066a4a1201dc73500f6014c049833505d20bb412a8311037603dc0148f0103ea022405a80dd09fe1414927803b037a0b3c19a80111ab643fc8f79219079d06f600882cf1ac106ee029833501260ba4177807b1e0207d404481bb1d1a3b2471d806b07f203bc05a9188837701ec0298335250a1cd4049833505d20bb412a8311048e00a41778f0103ea022400880b50376141406e80f5037a35820ddc7310e6a106c78081f501121ccc39781bb037a03d406e84ff0c1e493c1598e911c520cac74b42b3811207d478083650f2222243e69219053506f60088d5b1aaa470403583f9231106ee00887330e5e1cc46b08e2f1da603d42c680dd09fe183c76685f318b230441e98d0280a74bcc029419f9d2e16340dd40b98e621cd403d841b1cf6025c1a3405380f63c040fa808900221cd439780531ada3a34755806b049a0ed405c81bd056614142f590fd033d0ace0088d6d009e0ed4746806b1d923c040fa80891e420b1c44d878f05ba3c6c0d584ff01fa01bc159808485bb03cc27580be858f02243d781d105aa37420deceab1d921cd4397830d1b420bcc0728ac105ba2b243eb889b0f1e02fc2e48f2121fa3c6c2748f0681733aac1da8e8d049a00446b6806f1d923c040fa80890e6a1ccc3978731083638ec1fc80ef17c202e407a804f037a14142f585f10c260acc042818b04521efc43d87db264d0ace37186db07c106f63978bd917ce1ccc3988f210b7a18345ed40b99d563b2439a8abc80a701ec39786e30db6014c27f82b321fa040c1638ed107b602e4037804f03560f8a0dac58d0e5e43f479b40b982061cbc87e807b1e0202240088d5b017243fc035824d036a068444d87cb100e06f4930829c837b01c404783b503ea022400886d30dc60fdc94f8381030200cc00f8107037a1ecc43d87db05ba0bbc17880ab1ab2136c16283a50c8e0a421edc3b500f63c040fa80890e6a1cbc18683e507b60bcc0728ac111d62b142c684b11d2e02fc12692c087cb004439790ff0ef6352a163c1030e5e43f427f8f0103ea004437186db1aba3a8c73d8eb500de01ac278858d03560b1c02783e3810a0f8624e83e2858f00446ae80891b26039405f878d0f1e226444d87830f5e039404481b9058600148e480988567014c27f807b1e0207d404487350e5e1cc420d82b31cf639fc71483b507f2))) (q (ReplayFast.packedGroup 6 0x368404380e505f6011c04c407f8076005403d80111ada0ae474682c31cca09247708f01231637d4034838505321f2444c87df0dce1b6c1cb8ec9035e016439a8731083638ec07783f916a60d1416c82ef07663aaa03dc1af00b2462c04887350da61b9c36d808d02d20ae416782c3072e02e403d81ff038e06ac18881c507660dfc059807f016e472405f83f7047a1e6c046872f03f2041c8c484e509e212c42f58e97070a2ad2083c6e30da6192407980e51b1e368c6d68d8b070a014c55b863d1b3902fe36986db0e621cb41d840b781661cd418880b90dce1b6c1cb808d0e5e39fc6e38d971cae3a8c963804905ee092414c8ab50fa212b442e878b014101fe6f58d831b664724072920c80f7462c05c808d035e01ec47a8e831c663afc7788e5b03da0c5c077824900fe452c06b80d904163bb410984750ca21954907407f84920c5c04681af00b2041c08c8dcb009201fc23a829b095e067a03fc6571dbd01ee39887350836462c05c86e70db60e5c04681af00b23c0414e84b1096612b40ba81f90336035c03d8e2f1c52389c1c285cb25c21f4442e87950eca02fc07292e5021201fa03dc1f91e02462c05c807b039602da03dc07b016a06c41fc91c9231106c66cb8e571d460bdc02382528337462c05c8f0102ea024439781c3020e04640cd8e291c4e36e41c2824900920a640cfc019159e1f420cdc72f0122070c08c81f91e02462c05c80b7816e03bc1fc80bf23121e34177889907661ee4111818d1b7a0bc46e140b7817239fc6e38e57258e09248d480b682eb462c6f08deb1bc607bc07783f923120bbc17883b31bcd05a604681af00b2462c04880110e6a1b9c36d87311aca35846a88175063201a40fc841b238235540b483f907662c4c1778397231212c426a4175811a07140e3918b00221cbc6b08d5123d2352c6a6831900d207e4022817501321e1444d878f084202fc6b884f121fa35da0bac01105de0bcc1d98d5c82d302348c580111ac247046a88d5500d207e41fc81691a9a04240c68175041635dc27880bf0f1a1e4444c88890f721e8c114816d02de0e042dc829c82eb00448c58d5100d2023439782230f7a1efc444887b0f461e4c0b780bf0ada139427885ef1aed05a60088d5d1ac21cd40e58d4b061a0bcc34d8940816f04240c6816c802b0ad400a407f8092006200ac03b2316004437386db072e02dc00a80910e5e07fc0e1803318ee071c0d780592316104c164829d00221ccc6ad8d6d1aa235741c284ad0d3a01fc6be84cd09bd02de00880150076462c37386db072e0b2405b407f80fe2dba05cc06900d6379205bc1af00b2462c04880110e5e356c6b68d551aa201ac191808d03de0e1404b8d7d09e61a746ae83b3060249ec19482ed05de35646a5803301c6011c129914b095a082c5d687451aed025e046806b00220cbc2668d710362139c05f879111121f3404b82a1048e09341768d5c812f0cbc90c403b802200ec04b82b91aa5025e01d8011016e00ec15c8175076a05a401d92130172066c15880111ac21cd43978d590612025a0cdc01124ee43fa05cc0111ada02e46be417599b600ea0b4c2b5007502de15c8d64816305d4094407b81de038c6cb403b80763872029c05521f500ee774808900f6004439781f51e0200ec02980b1040a43f405b8d6d1d1a3b247938f1b00d613b407980bf0f1a22643ef8839037a46bc76440b780f600ec02980b1040a1cbc87e80b703d205a42798f0103ea0224008819f0336356c9288e9100de03f40d582451cda17c4042847b0a2e20f44078797084225bc1e98a34833702240fa807b1e0200ec029872f016243f405b820503d213cc0b4819f0dc61b6c16682cf0cd239cc0cd419f8dc61b6c0cf82cf0cd2481203fc07f07a62e5a0f4cf0103ea022476d8e9f1e6a01ac27380f3017e1e3444c883901e600446be81bd81fa01bc0d582451cda17c4042847b0a2d02de39790fd1e0207d404486e30db60fdc05b84f302d2067c1678669037a4944748834b0fce21743ca924f084106f6167839b037a39cc69f41bd837a0f749878c2c837b2f040dac6ad1789067e0088d5b23de01ac43c416980221b4c37186db1ac239fc16182cf1cae19a43248ed70caa18ec69540b980224be46ae40b787ee1cbc87e8205002235f476d8e9f1e6a0b0c27380f31cee067c1788ebd047a06f42f540b1807600440588d6d1e4e3c843a282cf1e4e3a3437186db02d102c605b8053007601ec00881b51da202c405c8d77059e3a5c37186db0cd23d0432a9205033730b41e98d3e817313cc78081f50dce1b8c36d858d0e8a0a741cb82010342066c0448011017203dc12281d10be235342e9810b10be06e440787b681731cbc4f780b523d2031c05f82450f2617c443d88590ba502c603d803b00a602dc0da872f03d202c474b80b91d6902c603d803b00a602dc0da858d256e02c473d41e98022357487f92b71aed06d678081f50112004437386db1afa3a7c7a1806f01fa01ac96f858d053a06ac1618381072e39dc1008249048a0a642f887d110ba1ed442d81b90ba2041c2b68182816f00ec00886e30db602dc6b68e8d1e4e3c843a282cf02d319a479286551a7d02de029803b00221b8c36d80b702d2356c74b819b859e19a40cd4169816e1b8c36d8169059e0e6c334819b1e8219540d1d1871859) (q (ReplayFast.packedGroup 6 0x326a44cc89f1115224686c90710cba430a447c0710b091d5e2d785410ead222611d90e68d9f1b3c444818f200a1a747f348899f861a747ea488585e62212443c05d02b9221604c8bb719a522063a687428f23038401e86010f22149a43fc069249121f6030803885bf0c5412582f105bd21ee27b865308e521e6103811f031121de0f6920902e121d689e881490e70f748b8486f8b6a02a40f34869a1d61d1a433c5330aad210e299884290bf16fc09c885d8bee130c45348438272155c42188a490b716ac14e48598a920c1a42ac29d109f1ba4899484d8a861ff2422c54305391196054831088b7116c011846481f703ec055483d80b6135c212845c90730c8436e8364906b16f42fb48338b4a150c18948318a860a6a417c28b068d20b638c8586904f15041574823889a0aca410c35d07ae0e2240fc5410625206e22982c69033200c89e82a6901f16dc183480d8fc216fc405c8630be920262269132900f189401c48058b660a723fcc15705351fce312862300711fae2ab8555025610c40f384e30fcf085428485fa8fbf1bcc3a1423b969a0ff2116c23b045a03723edc159068d1f660a683128faf0d7c1df47d584aa0b9a3e8cdb510aa1f3e44787228eaf0564189433386661d5a3e6c423090e1f26239879900f91f1602180eb091a01f23e1c5af03cd1efe84287b98902420a2f0c5e10a920b82308c6110e72182a3dbc19d030106c61fc81ef03611ece0fc838502d91ebe2a485a30bb20b823d6c20304891e9e020807c8c5718ac37747a58b661d0a20cc32d06b10c7e045831f2559104620c84110e851e8e0ae85b303c51e7e2a0829c8f3b092490e91a105311e6e30082448f2f10343a14795841e06023c9c32f06b11e46265809a8f1f16c43a1478d87920c3a2e5c24b05be172c137478b8a821ff23c2c11703111dee1af83b88edf0e041f5476b8b620c4a3b3c37322ce204c1fd4765a34e0a823b0c16f0033446c00c475d842a06b2204c4090e851d6e01b845e8eb31df41f382248eab00cc148474589aa46da3a0c16f258a06e2396c3810ebd06ce8d081b28d9f3f340c78ffa8d771bdc37883b08d5f045c0c0469b95ee01e234ad2eb00f919c626483fc8c9f10a421386ee86770cec1f9464d8fea1fa22e5c4f30fb1039618b804781ca011c17d85ca8c97040c293464987360912323d1030a59175e92a847280ff07f403f45d383ee46c22e5c087242100ee043803a84a7021c129447580d611d22e4c7012529171603692628b4307b48f2459f811644122cec319259d027e191809e8b3707b4918459983da397a2b5c4e924a515a604393068acf0c7488a4565802243fa03ec06700f901e60338078836f02240db429980d60a6204ec0870139028604380a085bf022c16f41b9811206e2239c06d08e50266043809888f301b423c447780da11da150c06b05410a7e035829e82df01a40b7417180d205c20b6c06902d912d604684b48137021c04d40bb8de202ea2b1c8911109145e448884c8a2322443fc43df91120f7a282c88910e513ce44487c489ab22646f743cf91320f3a268c8991061132640d8818898f206c40244c590361fca261c86910cd12ee434884e896f21a442244b390d220ba026c87f009912c643f886e895f21fc41643e191420f82255c80f10ed11c6407885e8843203c41e441d90ba21f2202c85d10e90fa643d885887cf21ec3df43db91360f6a1f2c89b0f850f8e44386ce87c32204367404d8ede013200cc76100310f7e3ae801887b71d6400c43cf8eaa00620d8c0e900ce06c20d9c06b03650ede0878069238d05d60f5817487674a9491343958e1e45da1bfc093226d0b9604982e48157023c05543658de619221a3c6f706fd0cf604a84c28657025426342ad80e60ab2176c09305d90b9e04982e685d7024c17543218de21cb2189c6f50ac90c1e397859a85d31cbc2ce42e38e5e167a170c72f0b3106060388180830f01c40c3418980e20622042c06f010906160388184830701c40c142dd8de6193a16ac6f30c950b1e379864c85671bd42b542af8dea159a14ec6f50ac50a6e37a8568848f1cbc2d0407b895201ea119c07321bd08be0088d76842700446b641f5802235a20f4c0111ac1077e0088d5a83bb00446a841c38022354a0dec0111af506860388201034206020d8d12500f1066e1008071033246aa0bac08905a905ce26d852882d31d4c3a1410781d62902071c1df0e82077205fc3c5061102ee388872c81730c6407783f9068902de0fa806b070a448203fc0b70ebe05cc2e487a700fe0fa205bc5c70b8a254c1f440b38bd617b42a4859e812f040c294407f90ba203203dc01501760054926801508160cb40468405257e0fc493a821100f6025c164838100fe016403d8015065a10141f8821108160cfc1e580110e5e355487f8d5d18b6305c1db83fb102622743f5927d07322a3c1e88b3c80ff01ec00a832d080a0fc4108840b257e49d4046807f012f0c0493d919305de0b240088d531aaa43fc6ac8d4b021e011c071809903721e0c44c87ac80ff0054196840507e2032c20592bf24ea0b240088d5b1aba0c7434e80971af901ee00a92bf00220b246a8403b862e03948c682f3175d005600a803b2316004403d8d6d1dc23b246fa82b905863c040348e8d1cca0e1412482990fa221743c5807f038e) (ReplayFast.packedGroup 6 0x1b742c1416189662252088c31700ca4ac44b487dd07b6465c32f865b0222044c14c83e102c2222c38f88e4945b317c339800f0c8a28b26adc3232545356616590869a9706ec1c08c32945b317c516800f08f6230c06a80c300e614b483582c5208e010412482cb210e03ac18b8ce511ca01e43ce83ab07421ddc61991c503753396039906b062e01c47fe80d10186062c0c8902d048a07441fb80471f61317e007847b01aa030c62f852d2179317e243800f08f60354061852d21a519be8b383788cd719bc36e866a945b003c23d8bc71f9d191689a872485cb11ec5e341978ee244ba007c00f01aa03442f68d02801f14e4245819708f6003c0c5864519ca352c06880c3182e09140ea84170fbe28b41724645801e14e40cb80710c8a21de0c78ff68c8b065c7e5450b83223ee2172c02b00361912007c5390916065c286850f08f600ac00d800f11c6142c172864588c242aa285c0d500e201bc68181ad10664462172c2e5091642aa172c48f218615b4322807100de3fdc7e581ad208a00fc084921d0eee1de48f3926b02de07cc80781c701363eb20b8c6fb0e8d003e29c848b091e065c285850f08f6238c2b6802b0036069c86190ab2052003c43b8460801f01c47fb81ed00e6418c014862d0c8a4114020921d04921ddc3bc91e707ca166c0b8826f001e0e1417785a121260c74172907c90ef01cc83180711fee15b406980d118be1c6443b83ab0d930fcc8494539832e0f560378f84832f142c28788c30906121423e8a310e4a223444588950fc243ac3fa84c3032e2704897855d0aaa17dc36486cd0a7214dc6ac818d07aa238a6acc8b900e601c403780651ea228dc3a5874703de0c8c32e926508f10f560c588b903da21fc0b787a9105211e41d583a11312251c14b83d4832f14344d78d59118628c42418725112e132423e84850a16143c0cb88b900e601c403780651eb23db47bf845314060eac1d382cb058a0e844c4891b1eea3d944a3826b062e0e1491281ed07f9065e6ac88c31462120c39288950f5614344d788b908fa1214285850f08f60344061807300de238c0cb8f6d1efe114c34982cb058a19447ba8f65062e092423a81f903da3ddc7b08219880e09120cbc07300e201bc7a88f57032e114c10c869305960b143288f531e9e09243ee4d59890612140378f949aab0f4c8b64d5381a2009c8784d5181a603446a6c40307e521de0328385064622bc43b4d4b81aa0344037872f0bd608ba564cac90e4934460c685f68f931a444ce4017802e001c3e4416182ca05843b14d0d82ce4002684c1370ab9340e0378f93090a4302672c071090a3fdc0c8902899c31a44253476786ba1d9a66dc06f1f2e19747c247b18f620d22619c0d100e23ff485e83850cba427419d90d4918730cc4614c1d81aa034403885ed183a17aa669c3cb072d31de039807100de3db47f281912031317e0388c5b8a82160a461c3ad00e641bc038900118b2034c06880c3075e091481781910746230c1c283f3214131660378f92986b087c8174c3381aa034403885ed0bd61c4460ec5490b05306e013801b078e057260bc0d101860f0c1224c15982a41d4832865320ed305660a90c70caa432260ac6570cba436a434c86910c1304e361866e98230f5c8ab8c0987f6301e26488a890df0f244374bf7a2ce0dd25f9c6571fb92fae3a185b317cf16d422e4bd9878e43d25e4c8df119a11b446843d587aa0e1a5e3c0d5018614b2575c533110a44fc89d4885826e219a3eec31708e917162e281ba8f6b09243c4c3250375167e23980bd0375165602780f5010906de2ca90f080270ed4179859f036e001400988848b3f1ed457587dd0f12167c0038098910b0c544424bbf80d207ec4b44bb7885a1bba0ccc1990305178602f84a708bd12f62d384bd0bc12ebe0f9810f031a1d025d6c21f04761c925d4c6a117292e9e304888f21e52e7665d86a915f92dd63508cb896d71a846544b658792078c3e1811921e12d763508a7a96a71a84656424180e201bc12081ac967b150438c86ee94571d4488f46cb8d921b2c5154b258b5e183a589c7190af92c2e1b48147068d2c061e480a906191106220845100712bee1eb83fc95df023c049828b061d2ba6424857892bf033c0608095011e257a123c0cf0196025404886df0bda091a56cc51d0c250f8e1f184b70aa92b3e2da84de959322348b382a6958b04dc560d2a706e92afe140830a957b1c542c14ab78b56207a55ac3dd07dd2aa617b82f11f4d2a4e4469167077929967ce82f3207929463398364948f3f841c29034948314d42ab49ef812a02442d289ee946b1c348a34a2d8dea1d0a515c55714530dd450dc4c5108d1e8e047802d003a02443d180e293e7023c049830c93df150c17149eb811e024c18749e3857a0c324bfc3c512fd1f3627787cc91f7289435188fa93a70d4c18649cd940e1a7c512497f84fa0c3a4b5c70112d525be8a188a492cf259c1c4496b87121c8c4b3c773112d257e29684de92a70254048854905c5253e32683889287023c04885af046e078a4a0c05b0155098613082630ddd24ae1e480fa91eb17b4062852a91d7041429548a180d609241e744f1811a13c426a475f849209b2237c7030e910a8608781f300d24ac492d875f07b648d423782a0913f19ec650489d8d4e34da44dc6790cea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16dc447807300e21df47f24bc980e6418c0388ff7013a4214009882b05ca00442db8bc903223f2c78690290bfa440a5e4c317105603ac00981fb05ca16dc8d292a3070200447e58f0d212617f43a18ae581a603443a883f2800b13d403281fb0ae622d4075831709aa21fc3bb800500f125c60e99102915b223c4eb482b80de20ac7c245fd8e7617f23acc7510e86103c306409d80de02747a6809d1f96121c1658fd2866f35746b28fca813b004c04e83370e7616dc23d80d5018614b42fec1d30c19027604e833684530764114409d802617f420a847b01aa034c0618071059614b429482bd06b2181c26582ef0eb220ac364848709b640c4801904b013a3ed2415c0130b6e223c038806f1eb21df62b989d68eb3030c23d80d50a5201bc7c284cb00e2197c26d904520523fdc7d6809d81d20644020921d22a6027232fd0ab091a430a2fec5b708f6035406185fd1b16364c0d38d9b0c1a14b432f46c98902121c85a465f8cbe121424090ae8cbf3c242458ef68bfb361c3a143ef8b6e223c038806f1ec23e347ac85f30ae6272a19bc33f059608a40ec8da0845301bc8948f9483b3121424390d2802711ec5e48d7f066e08a4242848103b2004c23d84850902076420683ef0022034c061874307920f0c1ac449181d206440f685fe86070b2c85a41d99b3a42cc2fe90ae80270cdc1148bc91afe0fbc181801303a6184a009cbc91afe0cdc1148303090201cc03881d30026409c7fa905f0f7203a40c881ed0b320c5c95183811aa2423a01dc24d08e9004e5e48d7f066e08a418181d3090e01cc0388013206241c4801908b01d206440f68599062e4a8c1c08d512145004e5e48d7f066e08a418181d300e212447ef8fe901d20b147f18041079201c40ec8f9900e63f9418b80d301a2019401481cd05ce3f5c7f381eb0076004c1c08d4d1fdd12465e4833703a6197c248901f058a03a40c881ed1b0640fa248cbc9066e074c32f807301d6124480c8c77058a07b46c190368bff1d6403c4491866e08a44b884cb09a61b2426d82ef0bfe12440468fae8d930cdc114897117920764364877d0d4e280a3bec2291792035406980d108a6306c1e1868307421b041f5894714220e1432e90a48d9311ec06a80c3115a14a42ffc3170996134c2488f9b1f5e0b1427785a11f3d124618b80eb00ca00f404e878715ee48d403c8191058a4054124825302ca0a62181c47b090210341f78302881b364c77e430380221d0a114cbc91afe0cdc1f78229002211ec85e8f0d091642ac6ce8d8e845335fc19b90c107de0044068807300e217f43008ff720c640a478680e9032207b411490c30e860c0c84283170b324a8c1c0909308060cec33590c50caa2842181c40d057a4114020807320c6034c06180790eee1de48e283e506b20924177830304de41f433b826d863a2b92114c33700e23fdc6bf90c10c0240a40c880e90cbe09b4855804300f201c47fb8601205207b40c880e900e6418c06980d10efa0f9c11483f7059642142cc83f907021b22136c67300e23fdc6bf833721821804814819101d201cc831850908620b14248904510560104124921d22ce1de41f282cb210a16648a482fd04d90fbe1f78d031b4217fc8604da19aee0b2c8424d03890a121c45985ff1ab2434a459d0d7059642221f7c47b01aa030c039807100ca03ac1f784850902121c45988b92166434480090d7058a181c2949049205e132c26d804103da094c7d948b98ea2034c06880710c0617fc8168ffd0b320e041c283f3213922ce83785ff20d50fbe6bd83ef218241142ff82c51aed0fbe23583ef11660c5c45c85a088d701c47fb43ef8ea20fbc459846b131122ce8608603205111ae3a880d301a201c41fc846b07e60e042cc8ff688d742442ff909487df1d343a8848f1a0613b43018a37131228c481483f907dd0cde6bf8bc900de11ac7c2806f2252316419b847b1ae63e347ca847d09d23dfc6ce82c51eca363c039806f1eda09247ca80711eb2034c06880650ea2180c1658f611eea07b4078831711663ddc1f98381053248d445c925a91670c5c0f68065070a0fe414c88b32329367e44c89849b1f363c3094d9d8056006c2b08d6d8b5a11724b8c47b1ad911ae6bf897118b1094e18b824905f6094c04e846b0f0e48d40dd4d9b80de35ca4b8c06f1ae60cdc06980292202366c4b8433781aa034403883369b370f0c8804d9780de361c0f4497187920b9c47b80d301a20fc40378a2112e228dc4c482d907a63dc26c9c02b00361bd437984609b1f074c3a14d8b804e006c37b86f502b9361e06a807300de00ac4c7807b80f6084a463c8c71b0b4a9c1534d838eb248726bfc65f13ed039606880c3034e09140e883f701ca3eb26bec88d22ce45226bdc07320c535de85e848f218535d63f0855c97932f247e54d7189b6038a5e4cd5d090e3f4c6ae847b17922f1c6b2c4851f9d2f2623d8d5d090212146b28fd11f9e0354068807100de18047e48fb91f7a06b40c88bc91ae220cc2f74d718056006c34184609adb035406185289acb3f4455b85d91aca3f3a6b4d1a30b353596015801b0c023f2422e84db1aa6038a128c251049e0f826b0c71f07c2222a6aec06f1e9928b603780710eb9197e2f8800f145a197a62fc47f1ef9197e23d80d5018601bc2968f8c8cb718841b244b38dd2) (ReplayFast.packedGroup 6 0x4c01f807321ae41bc7d990cb1166021c21181070eee2284162904883af15cc02240e78026000c0c7800f01ce075c2db8573111e011446841d7801e039c0eb80030026063c2428109025601cc038806f118623940d682150bf221ac26482e5045241ac1d5898b0596421c083877723ce1ecc1fe41d793f2075c46140e788f60354061852d01cd075e2db8573111e272a073c0130006063c0078487090a1204095847b00e208a485780e70b0a16dc04e864503ae236a04ec0710b0a0354068809c83af01cc835802b003611841d583a10d0624ec61989f481cf003c0018485090242bc1148487002604ac23d80d501a200ac00d80e708da15cc2ba90d10e3e179c44a8833098611842fa868313e9039e0098003031e003c2438485025601c403789cb11a21c940d68895042a130c2fd409d906617aa022c3af13b1000e022806f002604ac0388003035a238a001c045001e004c23d806f013a08a47c6847d09d23dfc15081d705ce039c084806f00ca05b48ff87a1010e0234001919f1e923e2c26b864681cf11ec037800f013a3e3423e8f7f049a15840f98f5b0392039a0ebc06f001e02747c680130212011427481d700e63db406980d107020e141f98f76849b0344037801302120114007809d04523e34274831f1eee075c069876f001e0274114806f1f1a004c084804509d2075c17380d10186093412282a100ca47fc0fd8539074224ea150c07300de3db418b82a085cf01bc173431f80de09340398f6d00ca0c8c1c281f923fe0b9e07982a185963dd2126c08701123d240e38f5a83af01cc0378f6d00ca104c2038f751eee0c5c079838503f247fc455839d115d0276022800f08f60354061852d00de18044478f930ae608dc468404580de35cc166800f002604ac23d80d10186062c0c68f61008a3dfc23e8f8d013a091430386050c020acc4478f930ae626e421a8137134e2f64485409d882e103c11e80d5018643d4293404580de004c0c68f61031635cc166847b01a2030c015801b008a091460b841717d5011623d801300de06347b08d73059a15840228417081e1d0a022c47b0ac2003c0378013025606347b0809d1f1a0114073c00f00de35cc16687430c06223c3be8f92808b13a4039806f1eda042406980d100ca00a40eb81c907923d247ad82e7010e011407381f31ee60c74126831f05421dbc7bb409d80de35cc16684f11f162f1c2b086012206223c7c98573039202747ad4173870a24ca04dc0d5018605ca04cc1fb0ae605ba007c00f07aa182c842847b076e364c007801307aa00fc015801b08d6063c0848099013635ec0838779233e0f94162904504921dc4230862d05fa09ba323c02b00361dc422e409b80de07d423d80d50186006c3cb8d770a4e24ac881409988d604ac23d809b1aee3eb4278818f01d60354061807300ca418c85b8317020e1ddc3bc926b0f22026486044f18056006c26984c11066117204dc46b031e03ac01f847b1af6041c3bc926b07ca0b148228fad049200ac00d809b05f6132c137862d08bd02660fd84f0808f0bec1248317008e02641fb878709e648d43af829906e20e041d8409985f602621dbc00f07aa004c3ee82e50c02181403781f51e1a1d64305806f03ea11ec06980d100e601c43df8f0d1fee418c0c78109020e1ddc8f387b321262f1c88181c9201e1dbc1db460b8c8e0b2c30548ad915a122c24690be915b42a424790ac90570af41b247dda156122c85e4647859601bc0fa847b1aee191c1e487dc8c8f035406186468fbb104c06980c306b11e5e6bb84db0cbd182e23d8d931e26123477b400f801e40a22ffc1f91ab5003e038860b001e07b47fb400fa17a0f54009819301d200fc00785fe8ee3154c09d400f8be2003a3b4c107062e478234dc0d301a20faa305c0d301a201c430581ed03de3fb434d840307e11a6e30581ed00e207c47fc8df100de07d488082e48c1711ec06a80c30a5a0f54009819301d200fc305869b0f79182e2f883d50026064c0748224801f17cc00745fd911e27622d0c5b3103d1586015801b0b5635b228ad13309271ba414d41618e3e0584249446780e61c5433644158906317a206c5b701aa0344038806f0056009c37286db0e5e07744c7914b0b0e15cc2b289c887df0e142cc43378fc21562129c4150f2d08663b4851483ab092414c411185b24382072c7710e490276174858d1391004e04e85af0026027423d80d5018616d42934013813a004c23d802b00360cdc07283d5217a122c855856117cd03962d781d5045216dc447807300e20fbc242906b1ffa40b40c880051ab1027600985b7111e01cc038806f013a094c19b80e507aa13d41148f751f1a3d647b680f3062e15cc45a82c5177e3d948cb824905320e041c28f7702222b94304411181a2030c1f781a7043103960888d771af616dc03890bd210a3fdc07684eb062e07ec16290450082103407290290be622dc2d0440d80ca182c0e88fad010e0bec94641118b6e223c039807109ea0764243848520d63ff484382c503f615cc0758005208e22d40c58077049233943ee860908ce1cac0884253813a004c2db847b01aa030c0388065105600441728bc90902121c2068c1b115a3ee47f48ff5200617f407582c522063f8c2948fdf0082132c26d81f104a63e62456c013179215cc2db88ac9837)) (q (ReplayFast.packedGroup 6 0x1a8c5704aaf8d461a845574adb95b62bc435386a515b92bc657886a919612d96095850296672bfc3548cbc95b71a8434f86a315b52ac655886a916652cf619f83088d970aac33645038d96140a3eec3d70fb92bbe33a872090cb16fc4324ae58d5a11ba554c6731b3d19c633888a894cb0a04184483786ba20da52cc69f140927e627d852c8e5b0f0439649f58f221c8a4f0c67b165920ee0b3896a89c720ec27d84e2939703641f949bd8b7e33624c9c5b108aa1fe23e7c8030df61f3a360c6c11a8524ee1e6888891eb000c4d248ef8006268a46dc3d71111233e6538d3f0cee34da45cc20907e1202e429880a916f06bc3eb48b5806a008c0ae48b38a6a1fae05483c90fd61c92457c69f1a0922ae34f8d3686ef0d741bb451f8a3e0372450c21507f922063788880913f152c01c4899a3ae1c8a439c70707ae1d223f5c5b5111a22543f084c30fd521ae30c86fd1ac1097e12f877a90a30f4c4c291450ef5098e153916913090956131825506c9211e37486dd0af9140e391888d22ce1f84281483f9436155a415c1030a5920a641b87248fbb1fb48a447bf8d1a182a2fcc3530bf11ee6388857c8f6f1c3c33347a98d5a32823cec6ad1a411e5e3568cce8f2319bc44647898aaa15dc23e85f484b7153437741d983b2096a3c3d0eb03bd1afe29986be8efb45cc2ae4775826e29623b8c02901a60bb23b7c0d704891da644c87228ebf11b4330475987a6309a396c35306211b2634183648d831a7c69a46bf8dfe45d235ec69f19d51a6e6be90e6898b211c26291488cbf115c146c28d058d191e0ff80dc820f195c083464585020b1a30ec003120d182e14082dc8c0b0a041b245f985020c422f3c00313251756344866a8b8b020c0d6459d8d1e0b722cbcc750aeb1a7c63445698d3e346a2b0c69f199114e65a486ad16a1140e8b0855689eb288434f8a0289e32d1426ac69f169512462d78b6488f31c1c439447195522992235c4fd11e90b9e37f82e6853f142414f4415890e1052234c6c90cbd103e37a8b3c881b01043af42478cea227a117c0ef0b39027655b809c842716d497f41f58e22091a0ccc2010331077e1eb915683bb03842b441c38052034c176802701a2452c8f8807100de07740e1810f03ea00ac39780d51076084c2778d9700e6077c18b840d045e17bc2b681f3002a46cc8e0872d07e9049e105812687b30f1457743d58cba0d8a1e7c08901161f5a1dbc6eb0cd90e36075836286ff140c19a86c086c7005c2e2431f842217aa181c2e91a5e1a9465d42e98d421a7c65942e78a6615ea172c5ab06250a8638486ff0e0a350214fc485115907660ec912884b73e540ecc1d91aed06de64e889b192d049e09381b6849b092419182988393150c18341b18c5200e2083c6fb22f21d1a04dc25b06fd0236093859721e1011e08b838d0f6d004e35e80db0d7d003e3548512800b19743c4400380e211ec0078003049a12147fe8bc700e201cc001800f002609347f2847b00de07742428ffd09023fd4243900305963fa404d8f9901c237ec01f812b000a40043009101035a3f7c162819303623f8c1e18fef008e0e8c34d400588f601c412684811fea15842428ffd013604ac2db80050c1a1cec3e1400588f6093403884851ffa12047fa85611bf601bc0ee85b7111e01cc7f2848720060b2c7f4809b1f32038409584f11ff600fc88182c51fc60bec00283c90392011c4778fd705d21a1c236858d13c100160388073049a3f94243900309023fd41628fe3049216dc447847b090a3ff41658fe9062e026c7cc80e1025613c47fd842309de023401f80650316041c3bb84d5000a07dc4198d531fad0936038806f1eb101fe2da81e6800b01948e281bb0ca211b403f88b5079e0e9c0988004848316c414d42298a6a15520ebc7750e8d05d62c485e681cf0b2c415409983da03bc43f40878de628aa03fc9b908da26f2002c90b08da245a001c013001e04ac0398003090a063c0738005045241ac03f82410596421c0758107062e1ddc8e282c5208e1e741248d4a80ff11ec073800f000612142408005215e1584039906b0452004c0c7807f21a2021c3098d5900e641ac0c7810901d6041c18b877723ce471416287b3208e42743ce8249080e352a043c00f090a22e4681400581ce004c001818f001e120401f8109025601cc038806f00ca00140d688ab00fe021c04c88d1156e176446788e711ae14d42aa883f10a2163c2c884ef084607cc0b787a10f52470c1ed882908f21c0c30e825107c240641b181748133004c001818f001e01bc0958071000a06b44558487090201cc03284690132417c18190270f7203a40f687688133003c234846d01ce004c001818f00de04ac0388005035a22ac23d848700e6019404d80991f3640c480c80e10596407c08383170eee471426a816b053d02662f8803f0921021e23d800f0902004c09590b309e2026c043407f8b6e15cc44788d0800b039c23d800f0006004c0c7810902561804447800509e2026c03f88d10ae6021a002c0e70c02223c0098003031e003c243848100e6417c8598303000a1ee203fc0130256039c1208601111e08542f8847b001e000c0c7848702120194278809b010e07ec27a85730132075c45a897b0f5211c439285d10baa225c26483fd08020f5c1ec83d301d601fa043c00f090e) (q (ReplayFast.packedGroup 6 0x23c04a84e088d311a47bf8e771f293b4e0be84b29da305f42c1425b9cc6096a766c45322653b2631086cb8e2e1b2a763c0f501553b0e16e83650c46117275fc193031a3d4a205c40b00293af68e187788f870f0c11e87c29d7316dc3064a4b87a6292a5f2c45917c93ad62a1854721e1365e2d98d93029a365a6e3c62504f20d9212ac25505d93406063876e99d307fc8784cdf83ce078c08c888698ff017c0ae4bcf99d2337c680454b979e31fa217c54b085d33d638c8dc685430a8467a4eb3829a08dc30680e3024e0c4a757c5d910b107a694181e89d5705344194ea985e20fea753c4470a8a0a6a752c73b03cd11c623890791f460bec81c4d878182032c6c34e95812a3a52751c1e92506005274fc4fd0bd92c3e1e68b0e9d371b7c3364dd7818a375a103c20703053a5e103811f03013a5621280389d1b0cac3118425058d142e7468fbd0a163d32748c10902dd3a367468f5903263f7a746c18d031e3d82744c03700661cbc87891ad01b23a164c780148fdb1fb41b94e05818a3812741c8011106162c1dd4e7f8a0215f261cc70710412f3e61c83cd179d39ee1e983fc9cef11fc7c24e378b5215440e08e371ce714041714e378b5238dc183833d03820962737cae10c9a20820dfc1bf060d259e37d896722bd392e7258fc697031c5c73186ee96d32da45c04e6d87a62d5212dc71904b539a61b286eb0c4618941a38143007139961b3836900712f961e3844717c9398e1b5836d0071397e27e85269bbb1bec6ee41d78df6075a5f2c15916152e065f283dd1701337e2df8cde96172c2c1a38367007127ee4fd89f10b72276a72dc7190a9a0db43774e578a76171c8b14e538b66439401c814506252b3e0548ace96b70f4c1eb8b5a9c9f08dc3084e4b9c963fba52ec3cd14b9392e0c78f7697ab16e45434b7197aa0f745b84b6987ae0f4c5b4482d82fe20b2724cca70a1a3302722c5111149390e2d788808237046c08e86ee90cb04dc4324e3f819203641224e3b840a17b2101c20307e138e62da84e09c6f16a4170496392c616fc4ad4e338146078a717c5df0b0f05fc2c34cf58dfa33d2715cb0907ba2c42714c01b005601bc23184a09c4f006c015806f08c61292711c02d1c192df638a86688f2b160c3ca857c94db2df4536816718a5065624081949c431bec37f8cf89c3f1bec3808bcc9c3b19d45a44e1b8dbe0a7270cc0c7018a0fca70bc6771a79334e3828cd29b47368c38f4e158a6a14cc66e4e138b6e077a707c3d707f5383600e815d1b25382e581826b169d382660387488ce30f5c33888729c0f1d3456c4e05819217ba701c5b3062537fe57490e88a5f085429746278e2a1bbc0d8c627036136e63148db899a72124875853b0b8e15e43a5815f19a53446382816703be2106420857895d3223444588950fc221242618d108ed31bec3b4428395d2222a139c273050600e26fec717055634c6313866c95fb0d74383856295eb2bd43518d308f071a9c34f8afc89a313443c14aff8d4e1a7c57f4df981e649e260dc7011835212e21d843919010fa61ba884b0af102be05783e90ba11e763ce8d269beb0d746f9c13706e937c60d781e090bb21743a5475580ba1d526acc5b30f3d2bce6ac86a30d3e2bca434c8690bed37be0ef914d15c137b68aa8deb90ea0dd26f3c4491aa5147e010803302b9146628c851e9bcb1a4405d4a29826e28a26f1c1e103c6015c0ae4de1826e2faa6efc0c90bd9377687787228fa31bfc3e84dd781b2149a6eac1230309374608182451b9f03642954d1190ce34442bc4dcb850a0b526e3c54b0ddd370e0aa828f068d2036406912e9b83016c0f24bbf826e2efa1a0c343068202ba1bcc13706f11406280833c9b7b10d48974db9854a19b2558d1350e452abe5578ab09b67008401b845c9b5f0a1c16e4dad888a0b1a6d4ccd10d462b8a072c0e50ab1369e1ae8701070d15fe0cd857e919b000c4664da38df61c0437e8bc29b43189413a82c6901736d42dc880a855319b433382a90d85367615e841a9b3716cc1594d978182032c12287a28be7408c84e85f32141364e048808f03c9363e31282649b171c0437f8b729b0f09140f140f783c2079407b824489c7138c2704d83884a0cf25cecd450d462c1256fcb9d0d421a8c56f4d7f80d2485a576cd0f0d462bb2599cd430d462c0a56ecadd166535f63518aba9aa716cc6a94d7b8e2e0aac31086830cd135de36f8320981330243a44d6d8ce621526b2c87307ae30222c9c1af0b2521162d288449097459c4254d61884a0caa3dcc5410f713576697867b1945356669786a715f9354e0a682b2937b16f44de4d5187ae04e26a6c7170c521bba674c5c70b7a33a26a5c21f197935061ae8ac09a0714342fa4ce5825627d266cc5c719c532f629787229963109464bc05f08bd31de095914898bf189413a83648edb1db4390476787ae1d9a5dbc33f176d30ce09b8556984f01842304c1b86ba220c8b24c17826e140a5f5ca290ab9201e2df87468cc311b433c8723112612c4330478986ba1c2c1f0475f8c321ab43af445785ba0d9422b88068977130c25d84b70e0a1e225f3cae105fa0fea3c4c5330b7e1e2241fc533107e45225ecc54916252f261358837906e439a5dfca2911092ede10a840095df1bf45774af184d62b861ae8372885710ac5db4add8d42) (ReplayFast.packedGroup 6 0x27dc10f81fb07021c741d889f702d60c9c37c86df0b6e0c1c0d781fd043e07ec1ae8ac1025628b20fdc9f70b6e1be4391888d100207ec2df894b0742239a0fdc33d0e3207ec31b895a867b01c42c2893283fb05ac0fe832683f71c640fd83d312b507f637c89f70e46225c2648401112a130c2fd80f300ca0ff418c81fd09d61b7c2db888d10020f3c170800301aa00ac5f484cb06790c9e0b589210b6e27dc03885bf0b0a242a0b5c16b07420c9a044c723112a130c4458849111a214c29d87d121ba17d42bc808909ce35fa193c38d064e252c25d8768864f0e3430e89f70df21c8c44a84c3064e222c875888d0fc2000c0b586df00de077c4d287d9138e44bc2fa84310a121a24251461d8e3a0c9c2b6871a87ff0f344ac438d813a2622193c09d064e0e34494898d0ed20f744a8438d864e034c068809d02d60fcc37c8723111643ac1c683ff129612ee1e9892487ff077c1e68976871b1c8c44b84c911161fd4001818b00de1da44a5892106ba0e247bb8ac102120ff41ff8d690f750c9e06a80d10e3207ec2f684ba82d727dc04e86f901aa0344061807300de09140b588e300060e3430e871912f617b4193461d813a0e7638e83b0871b027438e83b102d6034438b88e3013a030c12286f913ee075c00180d501a215b42f6807300de0c9c4c086ad13050c9e3b481d7064e087c80d902b1ec6226427b8107071907ee38c89da800b13dc124800482d702744fb86f9131a352c473409d8df227dc04e88a70c3a07ec0b583ab073a276c4f888e70a7643a4446888b112a459c42484c30af217dc0c68916897701cc83790c1020e274438b893304461da20b5c09d0c3a229c36f816b0b4a0e744ed90e9000622344d2916712610e7606a809d01a217b40fd88a707361da44a3822380e601c48378385200105c6400863682d7035404e80d10bda07ec30e89f7114e05ac0b88717073a01cc038806f004e006c0ae906f20023e4c8608fd1031e041c46f41719382275c38e871b0ca20fdc37c87230a662234445889515d21f848758849098612ec897916d02e215dc2fa85f7083e07bc27b822282d71c741fb86f913b6271c29988b10e3623d44a5865108f62bac3918cbd111a222c44a87e11092130c89785790aee17d420f816b09d2088e078822323a611ca458c533073a37fc47343cf879e22c22abc1130212155a3d0c003132a1ff44d387a118ee0aba3d0c003132a113448f463786be0eea0fdc8ff03f618744fb88a7013a1be436f89990c6e276c001893d12c60d7c3d08973158204ac09b85a913720a6c22489a3889a269c48fc6a5139d1e861af85890df2062c3918ac1111a042474888010f42470c0dc929d073a24ca31bc8ff0ade27dc2df88a7013a266430e86f90dba1b7c00190e9127a22348b387e112ee0d7c1de82a71106099c09585a9123e271c89784310c6e0b1c50548ff8c3a27dc453809d0dbe266447f85bf000624f44d183ab12e5268e874888d0fc2459c44289c70b4a24c648b812b123f0a6c224844d136e1a945054917854e25da47fc09d114e187448b893313b626644fb86f90e4622348b3839d12e6258c153812b026e23fa48bc9db06ba25ac1ee896291ff20cc4dc461d914e27dc04e890b01aa034403885ed124216fc30e8ff9122e22fc0b3839b11fd245e039906500e23fe43b48385073a23fa30ec9f7013a242c49085bf01aa03442f688a700e641bc37c8073020e245c38b88ff050615c430e86730cd61aac0eb461d80e2401c344861c820f197408342838ed20e1414190e8914f02744fb8931123e242c46185bf12411d1e299807300e201bc837900121821d1c45188a70fc2130c25d85550bea268c4d5c4310a1212823a3c6f90e961d1c1c2865d12921c5c50b49a9890242c24ccc9f713f616fc2de89c892e7239c2df88d092630eb4498493d932a16fc4d24931813a0e6c4a483ab11ca0d744ec894902ce27dc00189a30df201cc51c89130e361a2433586ab0e8e2294288838907ba25ca489ca390b7e27621fac9330b7e252a04ec3f5013a1c4406a80d111de1e2c44789b50bd6211422689098d4a282204ec3f50e2a03540688003013a26643c5888f135617ac422844d0d4a27fa297c5b1053902761fa852f000602744ce49038006267204ec71901aa03443c5888f013a17ac0958845089a240c1ae8909135245ac57749098d4a280a481c9310d4a24f2297c0d501a2223c2f588450c3a1e2c22689090d4a244a1fac7190e22223c2db83f511fe247c490876907ba240a1fac3f50756238a1fac9f707ea223c2db86f900e201bc013801b03160574391852f0a150fd638a87190e22285c4e28eed1de2239409b83f49de301c4037823503593bb6013801b075605721fac9491472034c068807312e60fd415383dd0fd23efc7e290eb0cba11ba774c5b7111d3b9603885829dc306341fe4eaf86be0f821ffc0eb01d20ffa126c493058d067e124819f049917e61e085f886af06341ab4e39815238e2703c5ad1c0d1f662d987d89bfb1a246fe4dc3878e370a2ebc5a31d5d066608b81988ba702242e940058cba175c002435783da3a421a8c35706a2037276fc5ab0c2528a6442835f1451196e140865a80a301440424edda266317c220423b84761c826f5cdeb1cf53b6e6a186a1197d3b5e2de91569b0f02440478d869cef)))) (q (q (ReplayFast.packedGroup 6 0x2afa1dbc6e1076d1f4e25587d283eb025404886df03ea25662d182e292a3033406786c5019a00bc15680951ed6024c4a88f6f0ca628324a8cf670d3a3dba4a5c0cf019617ac1fa85ee92931ce405d493d811e024c47d83c113a51dc67c486551ed1124e2d884530926206a25cc30f06221dc425c428d88b20a3249bc62504f2206a499c3c504fa0c22498c3d31c1239ea494cd7912523cba291c6f10dea1bdc5a7852319a924a62428f12924b38745a240ed81da03ac765491fa5a219a2127c249049e0dca48bc70123d62b821a2c0f30689244e11e860c8b0f1b4436b85e30b0d237e39e873711be0372485c325062e3b62484c24911ff0c5c0dd48f589ae118a477c101062108ee380823a91cb0b3c0d648df8bba2e9a46bc6d10dae15f427e84a691a31b4436b8ee48a4704dc555423f8e7a1cdc291823f0c250efe1af82d9077d1e961e690e107f60b4c59e475b8dea0f243d2402180421d6a463c5b108a60a7212dc25b0071230e5668c6f05b22f7a45fc0ed01d24072420c70510821d2a1c6c5b30719013e0278ec691773a14212801491632adc2d588a780be0a72431d12f0a664502430c3dd06c20ee242bcc7317be0f745bd43d589ee0f52070c0e100f915ee2d882b28a2f144428b83890d9a15ea412cc0715f51f961f390672172197486743e787ce4184329906887cf195c32a90ba844f089c1f387e48ffb3dd40c88fe882df043c0b747d1956e16ac10783130a8e060a3d9c6c30cd11e8621184ef08e51d9606280d90a51048e091818889f713ec6c143bb86c20eea3a3c20f030d05ce0b98ebf1e950dbe01b803506de193a38dc0530c25081e310868106c903de07b820103c1047e08f820681fb03f412246f9830e0614062801f01091b2621285008c9313e427685f48c7f1884364461d80d201ac1c545fd833a174608b81848af304dc5fb457181d61ec403e44bb8c7620da23bc5330803306c318883687ff018414843f58e9a02ea1e7c12b05c906e62e881b92386215a1c6d0e505390cf688b857c864f018474a42838e9a0c820cbc19722bd088e3838e6e83fb1c1c4b7915683f707fc04881032415072603392ba8217042c0f581b882e7064c0c88fb682e305c4409416d8b4a07220b5c68f1411041e075807c816f1bfc6c240898d320be431a85ca80cb1c144b781388033022406a80d10bda27dc039807102d6006437d915f111643ac03285bf02723164860906f20023f4411183230ae2041c08481f9031e05b4128876480cb00640b586fb0112035406885ed121601944cc8833137202dc468813703f502de8af8897099201c403781ad042a08d44bd8e7b12b50196001807300e201bc860906f20023e4c7e881d70ed2041c27b8477021207e40c78825223605ba00cc16b0112035406885ed00e201bc00c890b13b2230c4cc883313720ebc46881371f72142c06880c300e623441228137080e0e7c7e381731f8100664fb807300e201bc03285bf0e0a230c62c90c120de40047e888bb007e15c40c7810911ca06b410a81fd138a20cc4f685f710c6218442990eb04a243746da81390846006405b41fd8ae21c142df85f710c621843f090eb04a244bc09c841f00321eca0b5c08900e201bc490816b035a08540fe83af147107f600189a513b627dc03790e9111a22543f084c30bee26644198401138d05ae4ed89f701a2030c038806f11ce142c10a8245075a28e4874888d112a1f842618885138e20cc4cc85f6811328dc09580d501a217b44fb807300e2009c00d808902ba062c0b585bf18b2230c8379001034e40bc07481ed1ab616fc3b48843138905ae013801b011205744fb812b121626e40b58503075e244a0b5c8c30a062762044c16b1332230c044890b13b21bec09581fb9b0a256a044c16b1332035406885ed0112035406885ed18b2230c0618071029a2394800816703222524324902e81131c144fb807320de01c480090c10ae20a0c62c814d03f6064407481ed11ae1c143b48323011107ee4fb8705197905ae06a80d10bda150c2d2830702d6275c62c81fb00e240043ec81c5064e22fa0fdc543108a07ec0fe4327832240ba0fec8c311de1ff42268909136907ee62c87050a86169418387d900e2400409581c5205e0644463416b93ee16fc2a18845000624f43fe89a2813b0c9c04e816b03fa03542b680d10bda230c51c89f703f61b7c0618747138a1f64472824518690c9e04e816b03f607f446180d501a6034403989d90e321c544a48a1714720fcc1eb909320ae197436290a483fb02740b581fb13ee034c06880730b6e07f42fe87130e1e1c441f983f513a2276c1eb909320ae1ca432b90a283fb05ac4fb856d122602740b581fb075e1c4c4fb85bf129615b406880c300e209144b9821f02ce3f7a0fdc9f71316230c38881fc82d702740fd816b0b6e27dc44781fd92f616fc4c641fb82d616dc4fb86f90dba1b7c1938723111a459c3f081fb03fa3ba41c685b9067a2b843d08267137208a4218863f058e273a1c6c1fb02d627dc1938003071a0f3c77481fd0df21c8c44b84c9112a130c44687e10dbe01c403789c9126e265c1ae8ac1025606b44fb806f042a0ff43ec83ff080344bc4d585fa879f235c2de88e6871b05ac0fd81fd0e3a02740c583b083fb1c644cc41fb8b5202740b583270dbe16dc18381af03fa) (q (ReplayFast.packedGroup 6 0x2d344c24a338d422cd2516cc31144b1a845fd4a1d84e209fc01c4a178a82216a50ac2151d7128368b78a4094170f5c1e98b0694132c3c58b41b196224a745844129825206c24f0c3cd07751f3e4f08b4e84db1f3c13648ab915635124ffcbb90d3e2f124fdca9d0d3e2a9a2e5c3150b9523661e9876891a7234c46c49ef813a3072407c1af101d09b61e9863682df0eec1dc816f234e09b22bbc53b0b8e15da09cc3dd027122be4578d0e82a32f3c68b41418282054401c49ed843e163a486c3231219201e38288068cb7120c32d49e781d61eea3cdc2050f35274e01989d293cb137c6cb496d8dd23a6a489c751122516b62d6896c917f03ac45f40e1807a03824eec7151a610a8638e82a09163150445849db8db61b8c336801293b316ac15949d5878e39a2276c4ed1bf1198637f866093a7007c71b49d18b5e3aca3e6c0eb0f990a8637d82a0939f1c6471748e18b5a2b623eac36b1a9907ce02e915c82df07cc0b7478d83521e3219ac3350fa9122e470848b215527262d5874d0c1117d60ab81450361163e73d8b4d22bd13762fa858f0a1212a426e49c5879a1e124dcc511070d26de88884fd018a17b24d9c44f055d26ae10f85f68f0b0d8451a412382461e1418949658d1e25922c8c535148216444d3c12b1be12696225860b8d1e182a4d1c68f12f9268640d86e9118d244e2d7891283df03bc0f7448b891642f24ccc3c106a629924cbcd3d0d5a350a4cac5a7097e11142704991a46a1f8c92b46298bc606fa2bfc62905d909162bf860c8203040412244298b06045c3ca419d82ce0e2a023c541103e0a7402f845f006a10a4212857d0b06083c0ce927f0302011c00a840e931b45441c3498b86c2220a4c1ca9322bd260675a80e283df07bc117484b9096321421b8ca892ff1d443a1497d88960b72443c37d110d227e1e683dd1881047608e889e8bbb17742c2497b8d4a1a8469949798fe60a2c16349778d4233024b9cb5b16e521a62de886892e32f3c69441b7836e25c433d86791a5525c670b8d3492df176c0df496d8da21b6c51549659dba317c3f984411b5d258e570914d10e525861e28e65068d090622a824092bb0f240f045d585561752417c3c5105d249e4938fa91f420bc47d2495b841643c2245c8e109163e1201dc31d007525562a088c682870f141b48143105d0fc695283f090131b74404495199561a9467147db878e1f6a4a7c3dd06c225360b38966929710c40cb49458c2e306a2bcc35d0af222348744939842217b249ac443055d248e140863e89af135c6b048c981de248a412c82511920f5c1ee8a56925b0f0c20d4927924e41ec17b9040924f0bec179903a848f1ce475241b7836e091c6524819862a2062487c90f145614b2491c31b24b5243e29485ad0a5921ee243887a8533041c0038298921b0e1414c42d783e20b5a480c26105d923ee2698dd685af13ac16b48f5853246843dd487d8c9e21f240cc2f1069100ee045803a89f7134c27d4227903218da0f7c3f903de089a474c3c90146079a470c8e11efe121485748e188fa12047c647598eb231aa42bc857185e0f345e148d9977a31b41e68c2891a7234c5bc83dd17b9234e1eb83d316c1232e42b83d707a62d8a464c82514ba29c2412c82514a9152e5b4854a8f8f2ddc1ee8bda837f16a40df44dd8b6a137203ac0750f8d23167a28f130cba3a62460c06108c522f602d86f30dea109447a48ad915a195432b8f16915b3a743298e86904b292c5264821843e19c23dcc3d307ae2d7a3c6c0ff00a11e1e1eb8e6c8d9f2e6c60283cd189d1a766078ba3079a315a32dc48508fa3e02326c4892179137e0ac84de8023273447d867300220a0416e844b144a1a844d940119342004433986790cb6285226fc3c70b66364a1f5c2850c7d0f9e873914521c10ed6047809312fd0e7e2d884531ced0ab6133863e83eb11343cf40c1904a077a017c095011e137a00ec7390e76361a008c011075228ca008c39f14660ebc339893d019a032c047802d003a024400880e3025605741d183eb13de252c3dc802f0182253449188e913ba25e41b083cd054e1c340b3894e81830304065802d03022324493895d12c20f5c4b140c1819600b40c080c11182236446288d3054e171c3c387e881830f4c0608901127224d436385c703223fc2060c3d30182243c4b1890c81831c1c15386c70fd206443fa8820805f2414465892d12aa26441af82a70c9a27bc38383dd12960e243dc816712f90046339893d0de2004406780cd01960304016802f048a0fd43a685af03060e8c34e83210dbe1c3c0fa82ad0bde18241da83e712e20b92363c35f1bd50f9e00e802d02ba38341e483e7117a1a8c47043e7819a033c363809501261b3c4b68945141a261c1e683e68ee319cc24388ac8d3b033406583f287cf195c84943b5819e033404980910e1e1c4436383e720ca413c82c907720160ed4329896487cf033406786c707ce28744f285c713a90f9e04a80930ee20f9c83980910ca61a74804858d13cd0e7e1cf89508ee31dc432a865320991dc64ad907e873f1dc43c6839f1465256e32b90508f1b273406680c1011e024c1ac82810f191dc64e686730ee2188430288fa8ee325441648771142925464e6895b11f51dc606680cf0d8e00bc15687710cae25424b1c1670b8e3fc24adc08f0126) (ReplayFast.packedGroup 6 0xc3134823800621f2193c003064d1fce00188de8cb7000c5c0462f80061fca1c6c00307190d46001835083f7000c0fd45e7800625922c9c00313a916460018e948a5f000c72945198006399227ac00317c913660018b0a8953000c731445780061462220c00308ad0f8e0018440845b000c1164253800643e206ec00301b9070e00190f28073000c01c40f98006439206ac69f19450346317863907c5030e2988ca30c2e262a055c2670e5902761e480a91c720794254859280e7196c3538ad480e30d4c21d406f81520c3a022c3fb05a60cfc580402b99021a9464d402981f20d62013d1590bf5006e67481e68033110c297400380060eb40224003808a006c00c8029004e000c1d2815c800701141e1800306a603440618027003600ac03780ab15de079a037c073008a000c0e185b504a500ae022823d000601cc038890301aa01bc015868f089623ac253402b808a000c0388029038600ac00d84630b6a1042039c6f309e901c6481800300de0b2c25240298b661bd402280030386094a002c41f0009000e001801987560112001c071000620c42f3859101860064468806f094a01cc16880d50a5600a422584d90139164602280c3004e006c28e859102ba2c2405587c28b2301bc252807305a200a437a844d0b56027644783fe80e301141d586731062179c4668a310006125c411809d0e42223442987e1008a03540688751047a244c49685b70796367c2c88071108a17ba038c045122608f4038806f004e006c0ae850b11cd164602289130b6e16bc11e83c3142e17644e3859113e1000e51880450786179c0e180030dea16cc4bf8bc6919b0e6c022489185160c422f3c5e710630e9402248238e021bf4344893e8bcf246c2f380450736251a2f3ca31120601bc253868f0e02179c4469167104638a437a85b31062223e02281c314560272418ca0315e21a94476482380de129c25087010bce22348b3835d008a112444783ab104620c44dd488f858a10ea418cdf311b9208e57888f68bcf01bc3908673094d000e02280030bce0eac1cd83a5119a24bc4838701026e36144ab47e7826e3612232c465068d1f6e0ac87db0dda0aba3f2c1590fb61bb418943e982ce0d741f447c98b4a20c2335c2830dbe0b922add1c50eee041a232c6ed053505ae1ae870707ae21cc45188a50ce2459c28883d10711034e13e87da808b000c02280d3133a1a2450840d382d6034c039866b01aa1b0a0b5ca11008b11941d180450f921194069865101aa1b1444883a901a603441f9865101aa1b144c48a371236251c381835d07ae263432a855a808b1f24069865101aa1b14022816b0fc9011602288e282d706440b5446588ca28c23e4c4650f9228c23f2c07300e23f947fb865720051d761ae8bbe8d7f429c82e855b8cae4262232c6fd08ca000c06a80c300de2674501868f094a129c218844d089627042958723111a1f84114912f13d2275c2ec888e895b0f3475490e088cf05646cd44658c5a13d20b5c07300de336c7b6414b83c224ac07140458742240c02289c1029a379c2d9882314061a944d74045928e01cc0378045067e052c0b583a705a21a3c48d8a0317921a9447b89af08770f24232416b874e099c48d814b106e251a0a5c3af1461027604e8071003230742c240e587ae217a022c3a7008a251c07289f7075e14cc038806f146243a444688950fc2130c4338555025610c40d687e70941039611b806f00e206b409583af0a66052c28e84a7094219cc21880e51461052e48d91490fe212dc299806f0d7e156c4da8431087605ac2524045829601141d78947131201c42c285b7182228e20a5c94713ae1c044c480d501a601cc038806f0b0a12cc2db875d0bb208dc0d6812b029624843908673094e1294233851d09821b144f787e5135e27a42568a2093df26246088a1892432234445916721d645240ef89208ebb16dc038806f13ee27bc65e814b0eb92c26039806f094e0b4428e82811c4d239e2db876911cd2c1e09588668f93000c3e4489180e62242569d0c50ae640122a8c5511fdd08e611c8e329353017c6e0429f853e3e3c4d490be8cb732643518ad2853f0a7c32d8f8695ff2fbc2868bfa8a2b114c2d8851490ab1a2c22683210e72215257ac73b03c1191e6ae8d42812302443234aef8b522bba006c00d00292bbe87880e295d70f24188464d88fe193223ed0b5218611f486948439a3a33b466588431a71096e38c858309661b94376825a95d3439414d4ad987ba2f8a12dccf504b5154685085732125153e39786ef0aa2153c01c41298dd204a2566c613040a1822549ca93187d2afe6128c691aaa34da549cca5194e2cb44288bee8217346c67585bf1a6d01e60858ebd00f11e763ce8d228f8b0c5c07591270ae11ec607587b10f8929c606280d90a59299666c8d1e8f1f1bd43c74a5da1ce43b443940e98a92160203cc03f01d2064c03c4a57932e3522139c6ed0a8a151c13987da89c702a42714a5595fe2bd20b8c1af02e126364c683fc9437286c52047ff879a1ffc4f04889879a37b23dec78717e116ee5b58cd0844b163c66b417182e20ff2045c3cd06c2439c444896b111a225c0c681f102120d5c40084c9240e43841dd83fb0f7a022c18a8baf01de02642dd8224949b05bc1c347dd8fba452410a87e90c1a43ac7094a4b87fa))) (q (ReplayFast.packedGroup 6 0xe8453941d7897604b61cd826d025a196c136812d0cea075c7108cf3079e2a8c1348ccf077630b21e7c26d025a19d4638871d036e0f3c66783a71c3a30b433a8cf31c421c742bb8d0b0a760f7c451831d1a7d15de42686aa87770eec87443cf825a09b433a85c919e50eee446888b22ce0f3a19bc3990f9d0c762e38d54825b0e6c0eb826d025a0e84542839916723884391888d1116459c1128cc3079e3032112c1370e46065e4fa8ac1111a18f43668336825b0e84155871704da1c740088399025a1f3c6fe90e91116065c1dd831d167e334c5a8419784da0e645a88197166d04b60eb826d0cf60894653899f133630fc5398bef025a163a1efd16706be0ef43188882844b37f41558011044a0c7400883bb0dfe1c5c874888d1116459c1e78c1919a630da1e7cd85079e15da112c22514de3134134c533026e1bfc874888d0fc2185a112c5c904d2089460142698b92270c4df8a7f19ae300c096c21721d2225c264888b21d622348b386ff1b0a0ef46aa83d318f215dc099812d04d217343a488c90a7a0f7a30bc61713e91726874888d0fc217222bbc3bd0c623aba0cbc639032d075e136867503ae33cc136865b04da19d4874888d22ce15dc61646ab8d4a44aa32dc3991c3918ce3538af88b9318e489741d78736075a18ec5b30dda12a422787f883af17241d0839922be222c875831d0c661aac0eb8c63100e3152319c5b305561c5c00886730cd211e637485f506250c768af889509860c745938b43167229242df89aa863b457c44687e1063a29bc62a888518990c7623c831d198d185e31e855888f311e453f89ed1805075e6ee81d707a6307c2df8c0c8ba7099c67245c984da0e647108b51186e1c8c44691670aef18ec1de447989e20c7660b89fa8513305c556426d84da1c7414481b71a560e8454e831d19921e2c181431d8dfa0c7423c4289855609b414483990ace2d1466483a1153a34dc37d831c8acf19cc4ee871900221bd42a08ab7116217d432d89db0cd112ee38c80110ce60aac6fe86cb0baa36e4769884700724a44040832f094a018416844778bb22f620a3c147007109b623b82a119d634ac1cd8d37051209b468285c721d2075c4458653109215da136c3a1153a09b423cc399168909b6874888b21d616bc60b8cc90a8609b21ddc3bb087e211223bc39b19d643a444590eb08f211dc6824479a1d634dc2e38abe88ef0e645a282ab051216bc339896d04db31a469b8c25157e203c13643bb8dea1cbc2a183bb0faa10060ab852e85130a2468d43bb8dea1cbc2a187d5055e113c224843f13a600e218ec7e718490a261cd8c6907422a7469b89ed1849000e0a28002848b16fc0eb423b8e2a011a06ac0d5193505be21d833f1c1d052e2a085ab048a2ada068c5a910b23a5c2c240c3879202a42da81e280e701cc65240a187ba43ac78a80a122ad01960b38064814316dc1dd81af02d901ce05080731716326c25d87ce80e701cc2d980a101860f0c5f780d11716329c1ee8b2d0b92098c35381af02562b540f280a9005503461e185b3193e2e2459583dd130a17241318d9f112a06bc09585b7098607840b68215047a323441a8c92818701cc2d980a10f0e326c3de888d1116459c40087f517de2e2c380836107760ee41c48387035e0c740618ab51b3e13e45968c3f04761db41e880ef0ba5030e3808b2f188249bc353823b02562b5c10a895c814301cc26f814a813b1d4411e892c80e732946428bef013a329c64d8b8b00e602843e7889b07ba0d8437d87231582259c446888b026e20043fa847702de369a050c5a9194e0f7437d89851b3e223444585b710021fd494e8861035e0c1c298898b0c2a185c5a58bc90ace369a039c09d1716326c03987cf191e14d4200409d994a2fbc04e8ca711362e2c01d83a5187d00ee1ee83610df62974873893b111a222c44b847903e220043fa84c909f221841c38c7901de00ea04ecbef013a16a464d8ca71716387c4c283dd111a367c40085b7253a06bc0618306813b0e94050407397161c0438f807317de02741ee8ca6813b32141b08701194e11e4647871f111a1f8411486331d0501ce44688530fc2320c6468535148208a4015812b086201cc2da809c814302846538bef036e19cc14480d10f0e01cc13e889e81a3321c64e8b8d19220d84383853501a1227e6ee802b0d5610ec037834f056a15fc5be40a18f0e0fb4015807304fa0bbc265843b01520b2c1648fab1ef200f4070915301411ef639089850e022e3a144c3a70f0e1ef45f7836105111e1e3c38b6d0f0e227c5e847bd971e2e345b68b55170e2e142e388d88f0f1ef41e68787171d20ee7f78f770322408a175c26105d50f3e29883ce8c4f087c49d44658a82189a144cca5191620ec5394277878a0a6c23285470a8a0a2413b803891c70d3c1aa80dc91bf08040c3483390660c4c2a3801b8036079246ec26704e52346570914904ce233609582728ffb1ff480f43e98e1a0fa2444c35f111109ce4378bb7087501be1e4806e81ef3a5c07b414b8b6605641398312824f16cc4e887d9029a08dc6cd86130c1a016c26d81270295000e0018ae88123000c048425b8006096a2a7c0030a9d04a6001812883e7000c0f94273800609ca447c0031439050600181408beb000c2fa487d80062582418c00312f10476001811c8c4f) (q (ReplayFast.packedGroup 6 0x114c1224139814219cc13d813901aa08ec14083b3067e0d4c6518c3f194e1ea46b243b387920eca136c535183504e613d82ef014204b4339867b0cf2284c6958b49178234ec50786f30502181416e86e3086204e42d7880f18e209b469f4139825a2f043808ccf1a421c8c44687e11a12145409c8d3e876710ec18880a51d8509ee42782538cf202843fc423b825a2e2a050c5df1246028406a422584f603e20a5c5b302b23a9c3f283130a8e094a050c5df1246177c11280a10cf604b4697814b18d22ee45008a0505de09b469b414b825a2ee41e0875106a620d41d28b4506ba02741e5814b19d6253469b414b8b56052c11d83b30f1d18865a58ab3164e0cdc58a45df95be19cc1128af30c423b32050c0a1124619cc0508225091318847668ade814319ec68d867b044a34dc33d812d1772439c4458c2521d60f7476b80a11a0904e6380872311161fd4875888d10020d741ee8139149a25aa0a5c5df0295119637a8464882b165416844098ee210547bd84891f05089611289230812099c112812d21c6191e41b8d7d1789102620482248af31fa43fa9130844b0894096871d01aa191c33d8d3719d633245dc8a0514022bcc177857918d209b61eb8a5d04da1da22bccbb9074a2d142bc883587562a721ddc53312890cde16c83e685d30d7438090e7106e2b0444b82670256132413982e8844b0eec4228337044909b6359826c866f04b45dc8651184a0e9401d8c6884db439c44b84c914ba13e446d8e0f03e24762112c847106a09b419b822510c604b44038bbc90c704b433d8b8f100f1c0440348358df6211c09688451069211e42383bb877634da423c18b15e60bbc2b688450756211c8af888d1116225c8b390eb0fea132463481df14ba13e446d8e0f03e203bc18d83490fc6481c431891512224892431d1491d2230e2423c12d1771211633d80d4906b2d145dc8cc9153a201e1ae8ac48ba7111c2974515985a19e45f7444187921f7a1c7c38f05a10a1e2298835048b2dd469d41f58a9a1cca096c12d08820a1c226824503ea1134431428783ea04b433983991d922cb433c8b48848b0a1440341f5848a04b422081f5089a182c3398e2115be25f42e98514848b1104096824508a60a1c41ac67910890a1e1228441108e34ec41a812c848b09140fac441025a07d4143444b8c162b7a143c2870cf2112c651484591b2328a225c441025a255446c4287908e11040968d3b106a211c69f86fb08821504157812b1b0a30b213ac547108909162258679194e328c3568c8b088204b40088807050e09d407c824510b63252225c847088204b469d844b106b114c5ba444b908e04b440382810ff107d62d981f488830e640968441106a2d2433c8b2d1696218c2258a3290c72d2c305880d8d462aca220c441108e335c66887971bba0e6c62683d31805110660b8847088204b4339880d10c6333c33c8c8511da16ea431c86307422ab2431c8a710c619cc09688ed0cf22b7c14083a111cd23b64d2844b0a3a128c041889a90c719e46458863194523663508c8090c704b433986a310c62b52453ccf3025a19cc3fc88638502252c16e480f8ea244e2406c847088220346638cd719a21e5c407480d908e04b43398863101a0e8433c889b0502239a431cd3f1a8a19e46538b9d0d422694660480d8882388409686731a7633cc69085bf0ff21a841408cb905ba25f42188ca1101a120c4314847825a20d63398ec8901f09146614441825a11044238835114e19e446c880f07321c5a46cc3991659229e1cc8b48901f19cc4074847825a211c14088a6908f04b442388350ce60b7421888d90cf21bf44738723111a1f846848c8511d725f42dd48e7954e29cc350897d14f523666678c171545229e423889e888304b422090e3025a211c2208281113f36a460b889b954e1a8c5214441873204b4339844112fa226c38bc7171669226e220812d0ce625f442388598b76140c09b8a7b0d422a9a220c12d108e20d4008867310b21ba431187330c5e211422083990a4a19cc16e801300be015444d8a73190a2cb46538ca3026e1ea47ea489b8ce6076242cc12d0ce6181442c484782f604b43798011108e0a1c13a825a90b320d43fc8679109f328c3518ad4908f05ec096867309660d9241ac6f30ce618841558d7b13ba276c72d8834908b0a1c13a8038906b0044339863f18be0a1c01c480f8896147424f48078ce60b723fccd3b0d462be23eac0c701b614aa3e7c9771a8910263108a508807100c20447bd8a82273a03dc07b00291db62268d528e671c6476847178d422d2a355c453109e231a32dc6a50d3e32da318c43f0a5d18a65328cfc8c2f152431445cd818a377a2e4c6f50dde1ccc189407b80f607a22c7c4bb007115de218912e82b725ec65a414782b6051a0a0c5b10a8a03e40a084550565159e2f6820b05c511e62d984788977229c18943df8df616f455843cf9162117c50b43bb8cf6329a19bcb2f0cf62d1a136cc890cf63332112ca9f0cf629d20ebc7e3069104b60eb826d025a1c740db86750e3a0894667878b0d55089633a83a11546305c32d41d7825a09b433d81d707420aac25d8ca714e608942b38c84844b1bec38e8225066d075e1cd871d04da19ec1cc81d7192a30fc3e7826d0cf6329c37d812d077632148a78a7313da2fba1ddc67b044a) (ReplayFast.packedGroup 6 0xf948e28779037611b403e42b78aee182a147caf3014233dc0508aa701a602841ce80bf00e2094c38f828f11161fd44e2816704fa01c415b806f087606141659002856f308c3528bf8851f22341298c4b18de314c63386150a66262c5f041479bea2a9a050c1471afa0a3c038839d017e094c38f888d0fc2051c05080d317162e645d082851b7a0adc5c9837b06d10ade30c82b70cc10a3e147814781420d6c1ce80bf028e0e0c427412f8a661c040974383a1ce222c42486a30ff2226c573846d0ed1051e1ce814706b60f14142814306d20b2c448843b014a0edc21890e7111a1f848978b5286d30f641d94147828e0e721adc0d3014201c41ce8cc314fe059c29e82c5059e0b2c15d8da906e20bbc499835b030b06140c3803301ae0bb21adcfe31fd23f947ac8317081a03ac27981d681430e740508ba913fe0656347828512f9028605081950d421a7c3518a771506269451d41958142065435e868f050a25f456f8135850a1a3c1ec8134832b0284873888d22ce06546fa8b38832b02840698cc28143439c44687e101a60e740508a7f13f61a3c0ca413587c61472050c0a121ce222c3fa89c5073a02fc1e38c2d026a14cc1ce90e7111a1f84038886b028e0d6c14282eb960e0d1a0a3c0a1017e051a0cac5770bd104d61ce80d30ac21a3c3be40a196fe1c7428c8c5501a6362c038871f0a2e222c4248893096202845318a6b14be14cc097c61910d611b4331838305cd02860698d8b00e21c7c445888d0a2e0e7437b88950f5621243fa87e102ce14f416582bb058a0b3c1668c4d0a660b9c0368555142630ec6de83c7188610ec0ca812b025e04d41a38bdf11861bb41ad86e106d21e1405082eb030a291a0cac1950ab115562368c3e8a7b400c0c385fd0df208047e98f95032640c228ecdc30b25146605f83b08a2f0e742ba868f050a25f41124401879a2eb2126c5b3058e09346d0862308010a3e34f8bb882232b9c0888c0c828f1a7c37e40d381a61c741d8814b15e5034e38e83b109be034c13e828f028e0c0a28accf11542271461543e38d1e0f8a27ac6890d9508e61e08238851f0a3c0cbc4df032d052e26f814a89131a2c404444b82061e6a1f5c03513a50f6e18b8990833f01ac0cf41f78e1a145a0dcc1f703710a6618b829887ab0c941ea43b787b220c2191c92309110a3e26f84f4817f0e9c05f828f04fa0dec191430f86220c3c1a782ec86f70b2c21d41478dda0dec0a34367831e209205fc3a5051e0e6413e83c5017e0d9c1db8715068e19b4374842886cf0a3c13e83c5017e0edc1a383990ba2248c1b3438b80be118a05fc27d24260ad405f436787da01c4801907121460e14469869f25410c8e28a828f87d62bca0a3c93506ce051c120851884ef05342d9895c84e734bc63482e9168905de0e2861081431fd40b38a350716092419181bb0f960f6c30f853d07c101c6096807113fe04b40388bc501421a843518b95134a2aea038c07102ee0e9c2788af3060602a43808723106e350444b82670256132439682730b2d05de05080710e0219cc0bb897d04ce20dc8714177814200442f380350eda19cc56f844b0b76274c39186050862223437486dd0fc215540bb858284d31cec18442258d4231120b7cd370cea34fa038c12d02de27fc0b780710b660894278830315e61a6c1e480a9025620ca11dc1ff1d6908960b780710b660284008815906062bcc2248276832f05643ed82af051e08920b7c0a100e216cc2268d6c80e308ec37f823b025a01c44ff87e513f501c611d812d13fe08ec4fd8701047605bc873888d112e1f84264819706062bcc13e8070832f0c0c579859704fa09cc21d812b067e157444c8639043e346a0b7c23b0dfe08ec4fd816f025a387c11d8269161a2ee45e68137032e457a134c16f04761f920b7c011014209a411d812d0ce605bc33c83030e2a14742538db90586047237ecd2f1a5634dc1ddc6ad14b909a611d812d0dfa09a45298aa7153a2a141dd8a4884d31bf411d82690fcb201c2784269825a2c345dc826917411bf611d812d13fe05be11d86fd21ce0e9444b84c915e6165c13e816f11551bf6181823b8fca0284096867304761bf44be8267101e294c41b8a48901f305c87147e5814204b43398b990fca2cdc41b826711d51f9605086730efb0a1447546fd84761bf20e0c1c10bad14e629c8b4a84770284008867307c6370c11d43e38dd60d9c1b483e31b951dc60b38c388dfb04b438b86fd014211ec3398837100e099c473476982ce0b9a37fc56119a11bf660b8a528cf732bc3508d0e8897112c0504679825a2ee433a8bc08aab38542aa4629889a182a2efccad0d4233da28ac92306050cee18b85708413082419d4287937a18a213dc8cb10ad094e37e82868477004433982850b25084641b8b1e82ab311c1e68bfc823b0f1c1d38211068e055408e842884231bb41b48794841b0844106858482731c54259866c81431c740088673014204e40db825304761c0413d8dc70c0a17a43758623086220bc09581470efa3212129c0a10e3a06dc09c812d002219cc33c8bc104a6371c30285e90dd6188c218882f21ce04ac0a3888d1aea333a1d9c59306ca1bac6e142878dfe1c045cf4139814219cc09c83b301aa1454140828705b9145642783b3814219e433d8d2b027219cc129828105ba))))) (q (q (q (ReplayFast.packedGroup 6 0x2e62069c04f17620454038804f00ea034c5bf8725112e13244469167173204445864115809e35f2088c7eb0a061b3409588dd06e5034e027807f1afa00ec0a0807480ff013c4ff40759752013e0cb804f169601c403a862d18ea30c43808721111a459c570889709922004256807e80eb01d4579407f8e021c8444b84c9111a200448b835d24de01241e690e10b960fea03ac03b074e013c03a870100e21c844468897099220041e48b4b122e099c0a5407598ea013e03a803b009e04544aa811100fe062c2b68da90e0201c4390888b0fea223435180d3158d0456579811180760e9c03f80750e0201c43908897099222348b388d1015216d401d804f0222255437983c9022a1cbc30b84bd0a92254c4ca813b046e07042ec886f025e393c38a852103e612e209dc3c90b6a1cbc3ef871d0ea5045638080710e42225c264888d22ce23443f08115046e21bc0958b3714822cfa08ac7010e42225c264888d22ce234459b8b4311662cfa088c07500fe00ec1d380710e021c8444b84c9111a459c46884f081a720041e689e1127607ac400870106c227840888389022a14d43a0407f80760e9c03f40bf85160d1c05f86eb1b5902fe14583d9068e21f4375865e80ff065401d807500e2034c05485b5079208dc0f181af00fe04ac3808721111a200405f926f03622ca2069c71d009e01d42ba895500e2313406985b507921cbc3a987de81a7318c4598c5c80eb1c0411280710e42225c264888b21d601d42f8803b03161a8466083d710e6077c7078a4b0d661ac44d689b101de034a03acadf00760e9c5198071009e00ec8a780750b761a8448b82670e3a050c09d826d195d01d61e4822521ce225c264888d100201c4350869f1662245c13387a500e9050e1e486f30e5e16a40b4413582a6114c2bd40758d3e01d2088c7010221013e01d83a7009d04461f38699131501d63508bf4809f01d4027803b031604442f8870100e21c8444b84c9111643ac48c8b39123a2d4452e81df0d621acc46d8e0f0b9e03bc3a2412f8e0201c4390888b21d604d203ac12f00ea01c4088862116862ce459b85330fd5044609780750e02013c0388721112e1324446916711a21c040388721111a20043518da902222b1c29983e70d32306a097cadf0792050c380804f00e21c8444b84c9111a200414087a5144901d60a1803b00ea04bc519413b8c3218fc122410f8a761e2203ac701009e01c4390888d22ce45240958143122e099c24985530c5a00ec0c58a25122e1c04390888d22ce4524024835d11161fd44008337079a27841f38389021e092c13780750275050e57984f105d2013a0a0c39f126e0504463412f873e114c4638da10281013e01d83a7028600ec2ba8071009e051c0978195046e21bc112412f8e021c7c4458849112612c444687e122ce04ac0a4813d22922c6c4828b190a6618bc2ac8431025e44cc3418b22828f013c38081470e4204ac44691670fc245240c2404f989a013c39d8126828f16bc11b85c510f20784071873b11c21834309820f1256007c0c4404f928616bc11b87d9029a079c0f08d9b10f2116422981ad01f2013c4728dc68287051c380803b00e21c7c44691670aea06e46248c510a662f6c4c5861918c2050c1d38b1e837301c40a38c4d044a315429987eb0329065e1d3803a830b219c58d4147807615d40a68147044a114c249819704ce08420a3c0710e021c7c44a84c3111a214c0a6822508a6124c40281970f92099c2988837163a2c6c2dc84dc823b150c739816c81a707c43a240bf86ba0612050c157028a18ba045c2130b222b3a01dc03b178a0e7405f803b00e2368c44590eb16fe2d9c5e08bcd07a62b9201dc11d007601c4380871f111a21b405081bb028e02fc06981db19a217c403887010e3e222c3fa90eb111a1f84400856d1a7630c46a28361079a27840ef8a5d0712022c35a810f148206e20edcaa71862189c6914147807601c4380871f111a459c0508b4b229204ac2d0814719a106ee08e803b00e21c0438f88970992223440083c9073a09f40a5c7a51861047601d8c7481a701c42a0814b0eae034c54d8d190802308a069c4670862137c0ac814b078e2b6c4c9844309b2099c32086150c6500ee0698071023a0e7405f81bb03b60eec01d8c2c83b730dc19b8b0483770a141e387010e3e225c264888b21d6223440087a505de30dc0ef8a5d0776236c70786b10d6607c45098a0f23b1050e1568ae0826b14e44398b50823b01c406980a1073a06540a582850e021c7c44687e10e3a0da408e8c4d0596050c09a814b078e224405283b7086220f411487af18b904763a9828506d20f1c16582cf1122047416686e10fbe076c417411d82860ed409a814b050a0f1c448843b014a0edc6d9811c832b1a8c56840d381a62bca0c2c3611621034e2ba869f01a602fc37e40d38d3e09ca050c0a1178a028467b8185073a0a3c03880bf04a6028438f888b109222343f080d31b5206ec553807104a61c7c44588490fea059c4e282e7032a2fb42368514832b065456f41bb850a02fc5368c6f130e0b9c2368c3d078e0f8c1754185814233dc06980a1073a02fc03882530e3e0a3c1428cd1111a1f8415b8aa70a660bbc038871f111621241b8816705ce14f416582cf057624cc0c28f591fc63fa47f280eb00820c5c128840d0f82) (ReplayFast.packedGroup 6 0x30fc61c8773115204bc43940e98e1e1a045c583210e1e076c5968ca70e9e1d341038c3f192a099c6f782230b6e16fc2de815f191603a464740b5816a2c0215fc573200504963778257024a0c9a143c31703a9016e030805a836306c41438cee83630a1c0d842a39c7e09443b786c485432a5c52783d714cd0a2e71f864a8203079c08081e48297007c0a542779c7e20aa123c73b0e72091c0f281ff01f909d627f86c4838f16c40e3401b9346006a12dc45305b90936249801a806700cc00f829083d707ac513410183fe040211bc019134209d446340a18c8602820cac19518e908b61458524839f073c0c141578b66055c4d482ae84070d4c52a41cf82ae26ca0e3c0190a5e11540ab82b2831f1dac22f82ae822b09443c940819a4a04546524063814a09fc040844f02ae018a0c1c631071905868b3880102c1046605483c90b6a21bc08c81e282e702ac01d400384e209fc001888e8157076c02cc0710e4a22340c1869f100205342da81730dea1e0c05483c3169602ac0f281af00b2104458082d30fae30c2055c12b0155060e0a687830e4a2234437812b0d3e02ae0548b4b015619ba0bdce970b01046608c8c7e82e705343c18173078616d411a80a906a61cb4580826705a61c94446869f169619bc09581e5035e200434f8b4b0cde1f5c3ba8c0082e705343c180a90b6a0f0c39683ab19bd045e08b8de282c30a9c4d38636829b18b4181411da12e197482d40f18fee459c31d8ae08163076c0588b4481cf169408e40198a8a006206bc48910a9034e07882d6816f1a9466040b18d4a2cd203fc01b12462b7a00dc01b073a0e0c38e875300fe16cc0098adf07921d6c06989eb1d1a1b8c3738015049a0dec12192a5040649ec1d3407f83b601fc42c871680ff1c7400d839d00e2076c3a98adf0792034c392888d0fc227ac1c187170b76140c1b4812b08620b1c0b986e90dc61bac31280b10882073c187401b80360b641c1801b073a01c456f83c913d6093406b82a10e42224c44584b121d6212403f82a102f60d6c0b086a119ee343c18e8c7480ff0e740388383003601fc56f83c90b5e27ac12680d708b2111c254843103b60fac2a1896f0752060c317803906ca0a8c6c782d301ce0b3c18881cb038e0a843908893096205ec0a68c371a7e02dc63e414d8d42053206bc44708b2150438c87bd1cfe1ccc06b414d969630c44288c7481af111c15f80be80ff004c11b876d229e3aac0a687d905ce151c6cd832b08b2063c047807f01ae09da0c7c5af1302091c3b28acc8037006c56f860b15be0f240388725111a1f8400d85af03b610c4228818f1c461a3c1b2862f07d60da200dc0710036076c0c782a10e4222343f087170b76177c4428a7b1b7a29ca06bd0f101ae1d94105822c831f0e841c14173879205ca0bdccad198232ec640875f1971006e1c185af03b62b7c1e4801b058e1ba4312862307320c3c71180a50e6600e200dc47707921c642d78db3225a05ec63f801b014a165422e8427139e43c44ae85af059a15f4301844082f70f24379817b12860c3c052825a82e70b1c312862f014a0c3a0b0cc0d185a2fbc72b8c18816f1c844468801155a33e46538b5102e602dc236877b07f205840c78fdc827b04f430940a18dd2028415743b388b2111c05f43a992b21b2418343a78546363a1cec39b07050e660bd84b287070e0c5d48bc4870701c456f803b13320b4c3808721111a200451688610f9d0dee14685d286d316ec114867a86b71a846a24347844a1e1c236827a845b1844283822c866f03146e742e98c9e0ba2175c457094d0ba612b862a82531bac09441c38386184a173c5ab1d4d0b6e2da84e280b7016c18742039172080c0f142d9889a16720b9c1731f763d740c78fd8828f051c53941db8732076a160d03320e63e5c802908d07de429215fc3f100290ade24d829c84a7094c3dc87c6850b3d7c0c78fda83b70e9415b8285075200ec0ed8369059610ec76d42b7874a00ec1d486c080ab015404242ad8402048a14fc747030e0804306428f851e0f741eb8bd2851f2d5c1e98b6e851727e4270427d81b6272a139ccd70f2e3342136c6550ca64152129cc2118ca0f345d94251818e03243624225844a1a7204ac023006e02542a782da848b1c1c3a489b9114908964b983dd16b62f5a108c47d0c9a42bc24190aa841f1b3c5b883d307ae2d620f5c8fd05b225d20a9c153148505be0b78d4883b700ec59941c194f61a9454e41bb8d4a2e520dcc0d7018a0d620d8cd471a0d065e3538bb88313004c12182c1057e06f20c2c31f0b0905de65f86a51a6905a63538d3482a32f3c4b881510b7233ea0a9c6a71539053e8408fe920a61ff42ff414b806a11820a4cc251a6e2a745dc894f19d5051e0a38a94825f04bc65141478a1a29ea0a1d0311f2a06448014141822229c48bd852c827f102414f413d89fa183209dc4530a4904d612483db11fd04be3d48ca6822b143465f411181b64a2a07dc1030a55034e39785a90fbd02fe31784a9081d01fe4a080fb1c0a184203acab7142e1ebc2eb85d909f605da027c43b00de0ca4480403b809e2f140278d7d079201fc05f803b046e250c03a886f027a05243178645088a00e46e3827906f502fe0278071007601d4069807f1afa04d41e280bf025604fc0a783b708621c9444687e10aba)) (q (ReplayFast.packedGroup 6 0xc400186f50472008400c836f088e1c54039869303b21d94487852503021772010c003127a00bc2a08805008e05640a283c902ae00ac37a8039004207cc130804f13320f6a010c0470b6600ac01080870b5a0f3a010c715002615041e4802f02ae0514001893d00722014015914f0062016c0cd86af018629c40108dc704f201fc69e80810576119a02dc715002615041e4802f02ae051449e8039100a00ac2d9914f00ae00c402d822b018608340108dc704f201fc1a98a5705760b0202dc541079200bc0ab8145127a00e402d80e7097a02a41a8802c80b7000c02d81110309016e38a8585002615041e4802f02ae051449e80390b6608e4402802b229e015c02380310ada445c88880b3159e1394010875b1b8e09e403f835314ae020415d841720223e447ff909f20da22fc04f4057834a021407a81e2808f453c00185410db610a2018d14f0b66000c2a087110852207a017d14f0006150474b802f0e22160a017d14f00060ec42d081cb06a60f24186914f00060ec42d081cb0bf20d4c0e283c90666106c398872d005a0b0c162802b00061bd41768073018e036c48781d8805b4ae4188402b9ab21e2c22683028007015c001878b1ab210fc015872f0656005402e8271039e00440c4402b800600c402380571ab210fc03087190a821bd412b82e9157a05f44118259019a1b0c2ea4003873600b402b8047074600c438c85410dea0b1403a80570746011c01682c5005e16cc38c8031008e015c8a782c500b60f240ed87a300060b0c37a842b1c7200ac37a85b30e3200c402b914f058a016c1e481db0f46000c2158e39142e149202dc02d00ae011c1d180310e32150437a805b00eb0ba4017c1b7005d016e2d9802d229e015c02383a300621c641e485410dea285c15789e51a0238fc0e88003057a016c215842d016a025202dc2c31c72192c09f812e805704fc015402f858606f2016c05704fe00c4053802f005a016c01880a70dea1c6403a83c90f1e00bc155817d072e16c420183a3156e1d4a017c0a7079201d43c785b10062453c232802f12be181c0ed87a2814f015c371871905620b143364057a29e015c3c58075808e0c0a02ec6e309e9015e2d985410626015c38c8c5a80b717d42074057879227ac02380310e32150437a817d1ab2017c02b864f08be00e4130806e80af1cbc02b84250679015e93f8014808f090c1d183c90a820a0402384591162016c3ef829b00ae0f8a02dc3a30b620da476d404787920a044f580310486103c31181f5017d00c637580470c8a0c0c023803106da0dac37585410b6239dc02e8039085e030c25f825e808f011c1b5836d00b6023c01c84430dce0ecc181405b8062150402d89cf00ea124202dc36b06da016c181836b07920c9a02dc5410f1616c44af83d2808f0dac1e4805a80630dac018804700bb0f242a080a704820174187404780621bac146830280631b9c3ad85410062180c589403186da0dac1e4841713ca00e41b580310e72073c1b686e70e3211dc22183b3008d11de39c879e84bf0db44ad882d21e1063e3608edb04aa2cca00fc5410f2a007c2c141219492097c52d40358d4a2ee200fc1210a9a00d400f88270b92190c0c74467a17a435432e906a88c319dc06a445d8dca22ec42d4457854e307a228c1db1685111632b8ff687070e0c55144418a8210a2097c1b7025e004c34990d88763076c1d84427943645221dac1030769006e31f801a846f0e7c11b441186be2d3a206c0650d9a3442204c949103d0a1e020855b050d09361de82a704ce04ac31f824c839f15040e744019af23c4c2408f0287e304b41df83f11a7a04dc1c143f1825a33521f5c68f0d550f9e40d807e87c71cb43a943db86de325a0a7c14f1ee90f663818c0887a700642c743c783b62c321b4c25506d10d7e1af8aaf09aa2d141af8368878b1c5c1afcb4b09e2095440642918b6a0f24054835f00dd008e01b802305210efe4928b4e85bf03ac16f80410d290eee2db8580876f0f5c60441b383660382197c0c7065e247a1dac6011cbd0ea626884b4874f159c2f2439d8a1a03521ccc58909810e361ae857922910e0e54e867515550dee6ed8dd90e850d7e0f282d3116d05c61af8725159220a40b88896808b0f340224369850201fa1b2c12d1b3d0b1e3f4914884871b8c397873512460a043028013058e090c00a84d705960c42121c2cb04850956140806f08760ca41658254864f0a04187417184ce132446640a38e720f2405188ef11d101160b8812b054e1fa48b38f15102601143bd41718b6a02a41e4886f03ca08540b8431d9646291410f8b4080b32f2c02c8bb881d316242f240d581aa03a40388ca481ab329c06a831d187e0e9459680e9194a2614446916706ca099c1934365863a30fc1d28b2d078603a46528985111a200437d807f0b6a2fbc131812b092632143f38a73046a21bc0f08ad5035e0efc651431d81d232944c2888d22ce03540ed8b2d063a0c9e1de8bee863b0fdc0748ca5130a225c264826700fe2fbc5498c7905a60bc40378ad484bf097c15342e782ce28d40fe85110b6e2054450860c81d303a406a42dd8e0e0e1c722915685b30d741eb8dec85af087c43240e98746329c5c580e905ae322c1d78a730d1a0eb41fa812f187e208464a42d781d2329c5c581db165a0ebc5398167075a) (q (ReplayFast.packedGroup 6 0xf943d08f23117a026c75b892705be1a7c13740eb8012037206dc92909460352047c3111ce222f402081071e461e648c8404b801200140148ed51d96357c76284850d120352004cd730ca20014155804b08f60ac4047802901da194443884ab23761e0403e87a7001201842b58e60812701c433f408188f600a407686f10102023e33f81730cf9020628284ab0fc61e041a589e707ee062c1d840618562399a025c0d5090e123c78440059ae600a4767808108f60184047804b01d6001403e877f080a47ec7358efd0c7a04d404986f30de234d440c812d04663ac2049c47b0ca219f2047c00500c204d4047809301b63c72049c8bd09a6024a06dc08108f635cc0148ecf00c239ac02081070eee46ec7868135000a108c3e6887b0ca205bc79e40938e7a1bcc39f86f5084a024c1c589a903f6079a047c6730daa1b4419c8667011d0206002867300c200a406a82d102fe036c77e84db010105fe00286730de6035437a845b08d10206014873f06221bc4038809b01022c0a0bccd570c7a359a040c029010236546c482f11b2105be19c8274811f1bc4014873f06620c240388b03011e3b6473a82f11d7504d6002867300c205e206ec2bb1af10016002806101ba04d43448e70826b001406e847b0ca200a479c8d731d9e3c3424b804101d63bf403e841f0eee46ec8e2847309ee3cf43328e930492167a06ec0050ca2018401486f30dea03547358f391ae63b3c78684811dfa116c26d8da5026a0aec7494005800a1bcc181400580c200a4379873f0de20374188830909b6001406a8693080100160098061005211ec6b9921302de03ac76c80291d823b1472a80051cf905e601482d082df11ec0098f3d1e1a0f54749407980523b3a025c0791ace012c6ab411783a23622030c2c505621bc436886d50cda018469e8013115a2312030c11705621b4416286d500c219b4049843100521bcc37a86f700e2004c7898f231af23b5474c8f45121613bc21180eb0cba09cc1b1847b030a116c613888d0996136c01187e11b560bbc11483a903b9047e6e686571b7d045e08b82c50949045e16280d508023bf406a80db891a35ca049c6f30dea10942698462811f1bc452b402980520b246b9402985963ce401480d5090e3c3203cc04300823972014c02901261cfc008808f08f61bcc37882b505920b2c15e8e991af23adc6d58e7113d607ac17b81b311e20e040b9402985960b246b980db1c8201e406d816f00521cf439f81910326045c0f0811f1b61045e03c80db02de06440148dfb0e7a1cfc37a86f7023e045a0b7cf390de22aac379812d0d760d4c0a940db8de2036c37986c081b701e43788413076204b479c40838de61bc43604079810601e406c80db0de20bac76d80711e7101e603c815187560e8401d407980f208fc1d586f30e6e1bc40a888e3046223840bb41518daa1b4437881b906b210643c9832f14ae0e842a58ef280f301e447180dd8de62bca03cc3a10756020c15e83ed00f205cc77386f311a501e606e80290dea1bcc3788151040a082c2f2854b0b12358c7778e311c22396403c863b10850546378854b1dd5037601486d70b6e06fc37986f102a205cc0d8402980521b5436882cb056a19b2014c2cb0de61bc4014820301ba3ce208ac6f10026295c7a240dd822a1bc40148d3d04320cfc37986d10dae06dc0b780dd056a0af416486bb11ae441c0bf88e302f216042f1831f16d23a0432a8ef282ff1bc469e86f302de1c0c37b83bf160605fc32a8e4d038709ac69a417f9cea09ac0fa40dd83860d3c1aa811504321b4436c86d703aa03740bf8587105a0c7c15a839683ab1bcc37881b70592235a0e1c6f30de200a452a41158052086437986f10dae3ce40db816f03aa1aec4e7822b022a070a115c355069e1fca0e1c6f70de61bc41df81b71606070c1968997057a39d4779826b0eb1070e39e8737221e070a0eac6f1005234f43798f3902de1c0c19f83a1132e2da46048c7a80531bcc37b807100263d141158301065239c411c824102e60e04352869f169609ac15a839b05923a646bc832503aa1f2c93581dd1b560c1401442419a5e1ab469b42398de634ac34f8d3a84571bd403880131e8a09cc0388eb70d2e1bcc69786f7169605cc60b83a1154d086637989cc841b24a406a41f58de61bc46358bbb076e34e20f9c56f0131078e1eb82e6839f076c1af417d82fa2b1a0e5d0cd21ae163480941c98e3a227c20841bd8ad2346201ac0351721067e38e8647082106262d48cde823b154467980cf823a1afa065c0cb019e17b20c2c0471b450476136811c830312b4570417d8d4630c2017c02f0ec1056601788c8815f00bc05740d3805e034a0abc02f033d05160178762827f00bc0e4412f805e13b207ac02f06810266017809881cf00bc10c40cd805e21fa05fc02f24b502d60178968816700bc23a40a7805e489204fcaff183d025656c8c7c810f09f449c40858502006a040c08105ee0bec75040819ca20bcc72a4075910e1bd40f94073910e0df43aa405d8d9a210202dc0a90f85015e0958290809f1e3c0548cde808f04b43924039826e0b62018c137198d00be01788f90d46288a017c02f1446095452c402f93621a84511402188ae2d0a00cc5411c06453c01880030762150440283c9005616cc8a7802f02ae015c0238159028a) (ReplayFast.packedGroup 6 0x2ac1d28b44801f00cc00783ad18b9003e017800e807b1d34093402f80660ebc548803d0be23454020835d07ae00bc16c80650b6604ac40f8cdc807b00f45d580430b663454548803306ba0f5c67f874d00460b9c8a4812b156e3372021c0590086331202cc03d1a2a00bc5d24043807a2eac019874d0b5e2a440218d14809f0d741eb87ec80930d740f14043804637d2020c03d175500be1ae83d70082010c53e802f0fee204c4518c3922620fec1fe81df1aa20c5c2e080990aae0424262402f87ae459c5709149005e04ac098821500920fec17e8a3d10de29e43508a8e8093088410d835d102a204440b851121d6130c61c913110e635443248325019900be8a4813115c2012413388d507ae1c1c1ae80330182263442f83fd0b86093c40a8511187200bc29b8afd0c6a186c54582071519010e16c8137198901061eb89df198e2a243ae8df5026e1fa48b3838d21d6204c43981df07f60ff419281f109f200fe07780ae807b0e8c019cd1315da0da4457402985f22182011c3d70fd2459c875881303be28541fe401788720352007c1db167d002607780a6800f03bc0f880a6800b020c0388005059e3ce2002c0230de21bdc2088029000a35cc076801700f20024379873f0e6e1bd47498317001e0fdc1cd83ab08360d2c02c83cb0fc60d7457b92350f4e01f4003803f008623fc1bb870b0fd21fd41c492971c4a36dc71a88b500e60464460400f80f2001400480171ae6008c74983170de21bdc20886f5001e1aec1c082870066010401e8c7b189a29bc02381370f21010639e86f30e7e1b4c39b86f50dee38941628e47025a148c6db88b500e60bbc02787b1118238d201ec6f10dee104418b80670dea034c1fc803d06ca0a2466b403d8de21cf439b8aab043e184c692403387021bc471e8e670b320b146fb8f2f072204b477183f918f5003e03c80050012005c6b980231d260c5c01480ed00ce062c1d087bb0efe2bdc8fd83490082003c71e822f007a00cc030403d9c7a0bbc18b81f1017e13e479982fd1cce0cd417a8eac801f01e40028009002e35cc7498317005203b40c587bb0efe47ec1a48781084200f403a84eb001d01d61d0802901da0c5c0c587bb0efe47ec1a48041005203b418b818b0f761dfc8fd834906961bcc060889c80c300a4076831703161eec3bf91fb011e0d2201ec029000a35cc07680790012005c749831703161eec3bf91fb06920e8403380d3045e00f4020c6f3032d00f601480051ae603b403c8009002e3a4c18b818b0f761dfc8fd8349011e00ce37886f7082200a40028d7301da01e400480171d260c5c0c587bb0efe47ec1a4834b07420354379803304ce09ac1688aa91a6d00ce37886f708221bcc6f789171a6e19d40404023805200146b980ed002e01e400486f30de21bdc01183f70736101c02c806105de00cc740831906961f8c57b80e100fa00fc01e40338de61bdc18b834b0fc62bdc91a87a701c201f4003803f008236ec6e48033070a06846d84061805203b439e873f0e6e0d343f18af7246a1e9c070807d000e00fc01e87c5008236ec162811f06f501060cd81d11b0224346cc403d9b1a07446df4023842a00a40028d7301da005c06a80790012008c16886730d12018401e807d067615c43c08e8f017a0c6c18a84210a263a7473c837f099e3a2a01ec03f007a010408b8dba80c300a40768061011e0c5c37886f708221bcc37a81850d4e223444b8cc918d234dc8b384c9049e2bec143837911e9018617e8e4c8047008c0048e92804700a40028d7301da005c03c831700460d243f18af7246a1eec14c818b00c1008e03c82150de235cc00b80d5000a1bcc0118169062e1bcc096808102e619546348d370ce22ee2011c6f30dee0bbc01980230de2104416282670e7a1b4439f86d30e6e1bd436b808f122e1a9c6648a0717720e8403a8a9d026e0dea047c6f10de605a2030c3810d75012e556813719ad005e6b980051e52121478640098012001437986f10dee012c15d8f2f077e01c403081c30052001400b80ed00121bcc378804b05763cbc0db847b00c21e9c3bf91fb05623b2c39f86f50dee023c188830904660e3c1d083f11dc6374c05c81d11c79012e158804b05de026c17782bb0de61bc406d807114a9036e0148ed51ce20bc475b404b85760ac4014801700121cfc02583f7073608cc184808f1daa39c475b8041062a092c1a287e309e609bc055811480970aec1588029002e0024379873f0de21bd437b804b04660e3c1d0839301b601c404783f107060c4407580dd18f636ec72c83f903a23892075c0291b8a37a40e881911c59037637986f10c7634d206dc029000a03b40338ed51ce23bbc7008041063207e40978f4506fe0834791847b09ce04fa025c2bb056200a4002873f0612023c49482bb0052002439f82b10612023c0258016811f1bc40388b02809700a476a8e7101d6004c7a240178562002415d8d7900e21bc437980291abe00146b78d35145e1bdc1df80f30e7e355c0bc8e0b04d60c4418488bd046635ac1c7839309ce358c6a7831903f2029a004c00901ba0aec0148005002e012c00486510e7e3cbc789892901b60ac404740eb80820c6c17e8570802f00a400280eb01da0a9402580090ca21bcc37b82bb1e5e3c4c49480db09d20ffc00b8e710082041c3bb87792376)))) (q (q (ReplayFast.packedGroup 6 0x2c3207cc0f917aa2a5a07cc5c701f100b601680bc821f423c84980ed1eed042e00d8685027104162d985d11baa0c4a07cc5bd1501030e343801a81630b3c03a40a18142026415b404181320102040c0eb1f95018e05e8501001d00661ae87071319000e00d83af0006207c39c8de50031000e3888003229e110200fc205018500662048711003e000e1d1800312aa018a001c0030031018e0018af280bb430486880eb1f2500de02e81fc805716ac15986130c1a014c3e8850a802300ac04080f90ce600bc008803709fe018c3db4037810203e40178011006e018e2fa8e02806f00ac04080f90ce600bc38780b105060044333866d006e14bc21f84430a4900de01b8063131e133475140f9805e00ac38780110ce636e407c40cf89f61592058c3af00a50206339802b005e1c3c141844f08aa1492015c02b08a600bc491801880830284040402f81620104067802f036d02e62df83d7081902de0fb88a481630eb402080b70a4a16c453880cf01720e04339810f020a02c474f81230aa2042a087c041019e02dc08780b907ae233a087cc7108c231a2085ccf308c233aa082ce1904fa14b205bc041019e02e41c08673093200ec19b87d5075a0fcc05b80b1075e061c6e88110816f0eb43398381066e1f541f980b1075e3a7c0c38dd101c202dc6318c7d18aa29bc2df8d0c816f0f5c05b40e18aa220ec54240b980820e8c06780b91771033e226813a81730e8c05c8461007606ea05cc3a3178102c61d784090e22110204bc12b0093026405083128083012424c844d012e010401d80b0808319cc28d802f0cd604ac1d6874d017616ac0208c690fba34da020c6730cd604ac1c085fd075a02e46388c55075e29bc163816706ba1fd42228040817319cc335812b070217f43a685ab2292008c67c8d3f0c2a1a9c58283af025645243f487f521d60d742d58011021e041430685b70172077c4718aad0ffa059c51a804107f22fca04bc049089a025c1d1802f807600ba04bc03b006b06ec01a404982160ebc085867307ea19ac14187130bfa1e340248aa319e6025c0b38bc0812f3fdc0708f588093042c1d6867307ea076c33582830e2617f4095874d0b56118402480cf042a180404b810504fa046408a811714dd046663e8cf9186e2f341e68550822f045462a8b2716fe14ec2e383e8822b04541e386c716cd045606080230b8e452459c40498b56114c54e8ceb1a6e2d1463480491771033e3a6813d08c219cc1fa85fd0f1a14a41288e190222033c32980e11f2d044654e8d3718d22ee41eb883a820b180406fc1c500fd033e33983f50bfa1e343a685f1027a14a406f810504a2386433988390562033c81481ef029d042e33981b7088e11640088c5f0a5d04261028174820f11ec21e409388f6024a06ac49501a903ce28780d481db120406a40eb890a035203bc07701a9038624380d481bb10cc06a40db88fe0352069c46d01a903462c485ee818716242f540bf8b120caa007c307001d02f6171800e8173176c00740ab8b52003a050c5a5001d02762d1800e81371524007408b8e5e003a042cad3010a194c15f4085a0c619548614083886e0352039c49f0422035202cc1d901a9015e0398a76808f01645a1401980322b72017c01902ed00ae00c86c08037063c00cc09b0d4600bc045802b0032011c446880122ce006c0ed8083010a0274590805715950276017808515e600ac0458019025a076c0b8835e810b00bc042409b805e020c69740998a86003a017c08b046e00ba045c30306d22b7a015c02f007600ac3148302805700cc017401b803600ac579401b8036011c4469167005600bc0ed871d013100ce01d8ade803700cc015801a806700ac017808b15b500ae017808307360064019802b07560522042c083184900be0428369005d02160a88083153a073c60b8083199100be01781db07420722017caf30037006c13381db033d006e00d802e80670214019409982fa0934208408f88d20352045c03b0031020e0a68173008e22343c181cf1002459c02b869f18610206170800e80ff05b4007407d87020a3c0aa4079886a035203ac48b09420352039c6a51505015e1de82a704ce015a002c00507b501c6002812480cf001487b4065800a046a031c00504b90186002910280b700143a14059844e307a021c3ed023a0894129827b0b723052020c70d033900ee1f5803b109a003a01dc5b1089239dc2c48af305b6018c01b818280670a04017401980320da456f8019005e099c0ed8255033d00be00c807f005e0f9c12d839f014100be00c807f0b6a095403881db0e3a1c944468da9005e2d94208402f900200ec1e1871d0822067c5ce817d113e08d40f08161035e0f743eb8d7d05f22ae2016c5a7001d006601d8af3005e00cc05583c106a6010405483ab087627cc016826704fe010c4c18019015606f200cc0a907820e9400c850904262b3c04584250a5e052a00cd15f112a130c37d83df156217ec00785bf042a062400c8c0a808702ac41b8bbc808302ac0ad8071006603540558985112a130c68d8cb31a0616dc08585bd001e0eac068403380e200cc02085af047a1d44021812b11d20d4c04e83cb0222367c2db85290c1d010e0388033005e02ac1318c248083001411e87510782016c87b80a901863a249438d9d061d00ce0558d36805f) (q (ReplayFast.packedGroup 6 0x1fbc3f484af07c215bc08980cd06ae166c8aa80e7015e035429a853f020e01340a2400b87ae1fdc2889167102a2f9a004c00106ba002c89880091849002e1eb835d0d6a1adc38186590052200c400913d0a22204c61c83fd07a2002a014c7030d6e1ad4000806b0cb201840148c2480c30d741b9804f044637bc3b387e903e20d0c78a83e1022615bc066821f015e162c29a929d17fe000c605400b87ae0d7440184c7100244f42b188a91026452408681df07fa07cc1fd40098fee14448b38801102a0602000c6ad02aa0d7435b870307ae001c0348001001602b430e82230a2209bc40a84f303ae0fea003c6ad00c233dc0be83d706ba1ad435b8703000e44c461c865902be018c2db80091026220c298858080130ff400483fa80c30d7435686b50d6e1c0c0304063818200246084061827e0f5c5538a1f000e28d2004c1ed0011001e3b98511115220543a583fd000e0fea00cc61506ba0f5c3818019070e0b740f887fb0a2212c440a866307f601b4004404386ba228c45288a922ce144426483751dc230e201ad0572146410c84090930cae024c484402d824a0b3c0754013827e004c00e801503ea000c02481b7007607ec0168201021200740968125094e0ae4021402d807607ec07e812e802b004c2d983130dbe04940dd4013807610fc00980030332069c2af85b3003a005424c849b057204b40e2802d03a600d40e781f5008500d6001819d01d100b62d9803b00c50056006803b087e004c06b81250bc2069c01d81fb03a606c2009c7310db6022c05f818f002a102c24d81e8801b00740d2802d08a6111c01a808b017e004c03d840b001900d60e2802d08a6074c0d281a70b6600d40308059076a0e6400881ca80c3062402d40358b6601fc0de805b03120162016c1a5005a01640c48035059a074c3c7402d806a06942af81a70b66134c00881bd038a00b40e585650312045a01ac1a50abe069c2d98cb103a6071405e8035076a033c030820280bf077485b4035834a016415d85b3034a01640c481d3196201ec02d401d81860072019c1791825007e3ae8ce6803b04fc0bc818f030e007c0db801d08f20aa200fc01f03b605e40c7818703fa1cec01981d10a3e0bb44f1830e806705e40c78187003a04b40ad81fd036e007c09a80df006600d405180910e761ce40f280a50252017c15287b280bf05e40c7818703fa06dc00f812d026a056c06f8033006a028c04887390e760794052801d025205e436182ed0cd20ad41344035924605e40c781870586129c22d8111028e027c1048e4b07ba00d2019c18703fa1cec39c873102f202a41098acf084a00cc08081e508762c040ff808d0afe01c2019c1db030e0074398805f00ca00cc03740df82f2063c0c3801d036e07f400f873b0e721cc40fc81fb020600ec054809103ca076c28f88b500ca0bb403740338e6205e4019815c80cb05e415e888f160200ce2bf8064803f04b400f8179031e061c09f8003036e38ec019809581be0122019c179031e061c00f813f026a000c0db8e3b006607e40f58138806700cc00fc179031e061c096813f036e052c0ad801f012a29fc66b8175022a330a04ac179031e061c09f81b7025a056c00f81db0296085404a8149155a294c0728a848293052410582d700f905265e68cf90eba01f204ac179031e061c09f81b7025a056c00f814b026a085404a82111fde05dc0b3885f0291056e0c3873b0e72056a108c13f02d1052e0bc818f030e04fc0968215198e076c0a58b4317622a546938df510ea2bea0f5c1870b2a06940f5420f8c5a04b44ff420d8e722bd200bc0171bc1082e5d0803900f9025604a814e83bb43042c6900e833716cc00182ac803f05f42c18585003e026a0adc19b01ed04e6075805d040e078a09ad17d02710216098808481d703ac84e411d826a28240ad40eb9eee03ac8494085823a068c0f18085182900f601e81dd172d08267248d26840f16e42e38d26822f074c02d4111a15e04c484e81bf002e072203ec117022100f608b807c803700f400d4043822e010a102c117068d080e08b828a812b045c04a4087822e021a0fec1171a01040608b810083f7045c6e841f9822e09da0fbc117063907d608b82a283df045c15041eb822e091a0cac1170329079e08b825283c7045c11241e1822e08220eec117051d03de08b80f683b319ac00d40d781ae006a0eac1170b2d073e4e4801a8393045c46941c3822e20920dfc117041d007608b801c837b045c22540fd822e03f20ddc283003506e61fa801a836f045c71f41b39c0e006a0d8ce43003506866bb801a833f1efc00d419d9102006a05dc0bb0035065e1ca801a831f0c8400d41898e56006a0c3c74d00350616394801a82ff1c9c00d417d8e22006a0bcc70f003505de08b8c5482eb045c6264173822e31120b8c11718d105be08b8a6082db045c5344169822e29ba0b0c117164d056e08b8b2882ab045c63a4151822e31c20a7c11716fd053608b8ad08297045c6314149822e2e0a09fc3af003504ee08b8fcf1f1a42741b38ffc8273045c3d64135822e282c7154131822e0fb2097cce1003504b61d1801a824f1c0c3828cf2824b1a4400d411f802e2faa08dc68d003503fe02980ff045900c60188b42823319543da80938fa6024a08bc3ad0035045605c8b9882232ce45938b510172) (ReplayFast.packedGroup 6 0x17c400481db027e000c0db8e3b0016007410a817719e62a1c5d18c0f167645541b0870b0ffe26344448813102e1fb40d7829702662004261807f077217dc0448e828017002400e8215000a000c0f181a30e12002c000800d034e21a4024400d801200740d1800b0002001400181e30e1217c410a81b71c7621a404a400b8016072408d86ab06b600f2005c0050be2002400181e3003a002c01e803b040a00440d3804901d20032008c0050006078c2f88009001600f401d801d040a06dc71d800d0129002e005813f000a000c0f18009003a17c40db8e3b00260254102800d840e4302005c0090016069c6cd400b899600142f88009003a000c0db800b040a0e7404182032151002e09280fb00e50026004801b0006002400285f1001a03a402485fd0076035c098813f001600440b686a502dd004641d80a10065002e00281310016087c811400b800a00240068003026217c407480490bfa0044030813f025616cc04c84bb0196002c0ed81250242063c25382d30dc21b7416182b904ca060a008c009000600142f8800d01d201242fe800b032e00ec06b813102ee078c6798011027e015a008c83b043e028415c90252042195c80b400d80120014098800d024a0042006c00d0b66002c002800303c616e404580150091003600480050262000c00c818b020a00842f9800d10750086004801b807600ba00cc13100324282008c0550be500362d9800b093a126470d818e801300142f8800b000616cc004818f0dbe05e418985fd001a01640d482b900a2031c06485cd0d8a0212006c00b0012063c0bc85b30dbe0a7409880030022428c10290c28013000c00285f102620034004801b01d217cc09f8003020a014c070401b8b6600142f881310016000c045809900920b3c075805d002b016c0e6807e8013000c00a80490bfa0b3c0044015859e001400181e30b7217c4074800d205e00547e885b302623e4c0c981c3035a21e409180c501b204e46b88526802b000c2fe82cf20023e4c0c88018801b16cc00285f10262000c14e8099059e03a408781e30b723e4c85980ed21810016001800503ce003401a8015005617f43c6801b0013078c09f80c305960aec0e181a3040a1ff400490291fee0fbc831401b800a079c0068035002a000c015878d0bfa002c0c786df10b600440a1801b0385005600281e7001a00d40058003024a063c0ec86df0bfa216c008849902860062006c00503ce16ac005800d00260a7436f8125031d003600281e7001600540c781d90dbe003442d4015802a00740028003040a068c0cd81e300421e340d3800d03860aec162811b001201dc0e48ff721564114831838502c603740ab4021800a079c00a8601003a000c10285ab00920acc17283990476017a00cc13f0385005600e800503ce000c10281a3033616ac0058609159a005400c8049056603440648041027e078c09881c3001204ec43b808080330b3c0068074800b04c40108005003216ac0168601008e012415982e5073208ec84d90a10b1a4032023c00d008d00160108131009a0064015804700220014851402b80560762026c0350033000c00c8ce68043000c00c80d700760084026803512a101362d9800b00260a7436f80b1031d0086098812500a90066098800b00060064010804d0b6601842fe82b30626125c0d040618076000c2358550809b013400c405d89fa3a7c47d83a680ab002c2d9818f0dbe0a7400890a2809b000c0108131027e04144db8550804304c4010804d0022428c002802b801604fc08d802b13f50016001849703b60614098800b0b5604f422e812b0bfa1e3441d813f02360b2c1628121000a0b4c26d84710616290a026c1310016276442d86df031e0494023c78d021d0086300819b0aa100660988019004200b6016801583b201cc00a800c80430064098800303360084009855101d61734020c1ab00a900862d98003053a02640748550803300d4228803502620dc401080191a4e171c8504019806a01fc02481af0256006201ac00b1dbd008600180e90b6e0dc469387050e96228c8b38097004100ce41d82c305920ae401a402f81ae00f435281c88017002c01d80d7060500662f9804680171ce40c3813f0016165407f800b027e0ae4001812d020a06240c3807300aa031c06485cd0d8600cc042400b800604b409f81050032076c398817f005e002c030804d00ea0104002850a808301d40c38003028e018c02e804101f232c40244063800604b40c38087038603aa020c1870006010407c90d0809b061c39c895f005e06240bf804c80c300bc39c8189030e05fc292895f009b36e40e3402f800604b409f8105003206240c380590a12050453885251d3e023c01784d3028601040e590a3035e07bc4058a84803306240c3813f03f207ac02c400b83120c8a004c0d31f09001e03c8de08003000409681b48003000435681db16950006004800100d6002c0034001801600041ae86b50d6e002489880f1003100a6352817280171a9c000c00100131ab40aa40018d5a1944004813f023600048a4800b02562a9c05c8df50f3a0764139400186ba1fa489e87f5000244c2005caa719ee37d4001827280031c0c35b86b5000201ac32c8295001630e432e865507ae0d7440a88a507fa0fec0ef81f1068603d40ac911b103a1aa417e82ff06e6))) (q (ReplayFast.packedGroup 5 0x33240038cb2802300a400183c5024a212c1ae800b027e000466b804b17d50006000816a80170034096813f078a002c529400f824a0012006c11b000b04fc0068005113500360028aad03b62924007800d025a294c491828106ba0f5c55191dd154e0f64122833f16ba0a4c57589a50829003e0028168801b00144fd400b82d207040a9804514b500160ed812d00060014005813719ae000c0058005026e05d40068b9906ba010c439870722ae000427c8ccf001e30e43b8838702be06340b28cc305260c9402781b90216092401880b301e6009a007c003000a002c09b8175008621cc8ab84f906ba26fc3fb851122ce200440a837307fa0fec10b821d0636029c2568c02801b000c0058005026e06fa005c00b025a0472005c00b070204c40c5800f00160e0400688df1fde059c59c400d801e0074006818b00160e04002812b037202ec09a81f502b6392c16182b921464294821811920ad003e006800f01761cec39c81b90316002c1c08005025603dc28582b902162d440c5812b07021ce439d80f7041a00440c681f71fde00040f09004802304c4811400f8016003c5a1838100f9003e0058381000a04ac0c581870b5e003c14f850a801f062c00682c303761b740d981870b5e1c6c16a8302801b062c0058381000a003c0c381b90022004c0b38b510b5e00dc2db8b25001a062c0988fdb1fe63fb40c980db1eaa014c7f54013801e06e459c4011801e06e4005801d16a22d2459c800101a6059c05b846e801f002c0078215003a2d440b08b490e0e00044988b14801f2d0c007821f02c1003e0c5800b000a04ac007859501c606bc0b087ff1629003e5a1800b000a0e040c58b5100fa1c1c42e85b70b7a02ac04d800f02623a5c142400b825a2c32002c00503b60f12002c00b000a04b40a7400d830e0a7a005c00d001600140968ba114522d9a006c005025a000c5cc400b8016003410f86c7000a04b45b3400d837200140968bb0801700140968bcc800b000c002817506ba2fac2188195033e0752002c003000a002c00682d9198e06e4661400d8006001466b400b800645243f487f502ce271461c8c04801345248b388130fd21fd48758c39071a077c43983d702ca13e419283fb007e0ff2002d1490fe212dc5208885001200140c3809d004633e2004d1490fd243ac3f884c3096e290461985310fea062c1c0817d0372063c39c8009001616dc4d58d26801705f40bd800e801305f461c81df02be0eea002c01f007233e2001c12d000600142f88009001604fc0db8e3b001a00740018127042a02542de885c801b002400285f1027e000c0db8e3b11be002c0988551000a) (q (ReplayFast.packedGroup 3 0x22005c20f000e0f140028001001637bc3b38963009e1a7c11181f109f20c6c0778069016a107435c400b8016000432d400b878a09ac1338005000e0f5c09f81310026002c012843a802700041e288f3147e2b0c09b8039141a0022003c13f078a00046968bc3000e2a92001c003199d002e0058066801320fc00440058002001406181508023030c002400b83120012003c13706ba047a000c005001a04b40c482cf059a00045dc86a50d4e2e540338aba8003002c16782cd058a0b2c0928189001a0f14003800102e21a9c033814c80030d740008d370d4e005c001843b15c5001e00183c506ba002c092800d0022) (ReplayFast.packedGroup 1 0x781db001a00440008003025a04fc1e280050002001c00589fd15322ed409b8039084e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39920 : (runProg 6 (evenMask 217) (s39920,get4 s39920 0) p39920).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3334 := (m.bitC 1 3 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s39920 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R (R Z7287 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u71 Z736 71),(R (R Z4681 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5547 u93 93) u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6226,Z2489,Z2489⟩⟩,⟨⟨(R u84 Z183 84),Z3833,(R (R Z7701 u44 44) u108 108),(R u84 Z183 84)⟩,⟨(R u84 Z903 84),Z4869,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1822,(R (R Z5660 u56 56) u120 120),Z1822,Z1822⟩,⟨Z2694,Z6414,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z368 71),Z4256,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,(R (R Z5309 u117 117) u127 127),Z1103,Z1103⟩,⟨(R u71 Z2018 71),Z5821,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6620,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z540,Z4450,Z540,Z540⟩,⟨Z1341,Z5441,Z1341,Z1341⟩,⟨(R Z2238 u108 108),Z6034,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,Z6861,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3644,(R Z7454 u99 99),(R u65 Z22 65)⟩,⟨Z778,(R (R (R Z4710 u56 56) u117 117) u120 120),Z778,Z778⟩,⟨(R u1 Z1666 1),(R (R Z5571 u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2535 121),Z6288,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R Z272 u14 14),Z3881,(R (R Z7791 u44 44) u108 108),(R Z272 u14 14)⟩,⟨Z943,(R Z4894 u117 117),Z943,Z943⟩,⟨(R (R Z1866 u99 99) u108 108),(R (R Z5699 u56 56) u120 120),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6450,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4310 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1145 7),Z5346,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,(R (R Z5844 u56 56) u120 120),Z2071,Z2071⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6664,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z578 92),(R (R Z4504 u56 56) u120 120),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5478 u56 56) u120 120),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2347,Z6080,Z2347,Z2347⟩,⟨Z3424,Z6957,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3708,Z7520,(R u1 Z38 1)⟩,⟨Z803,(R Z4780 u117 117),Z803,Z803⟩,⟨Z1741,(R Z5597 u127 127),Z1741,Z1741⟩,⟨(R Z2584 u58 58),(R (R Z6334 u44 44) u108 108),(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u71 Z318 71),Z3988,(R (R (R Z7827 u44 44) u99 99) u108 108),(R u71 Z318 71)⟩,⟨(R u84 Z1009 84),(R Z5227 u93 93),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1919,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1919,Z1919⟩,⟨(R (R Z2874 u117 117) u120 120),Z6502,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨Z470,(R Z4354 u117 117),Z470,Z470⟩,⟨Z1184,Z5398,Z1184,Z1184⟩,⟨(R u121 Z2112 121),(R Z5868 u127 127),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 Z3209 126),Z6704,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4578 u56 56) u120 120),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 Z1541 126),(R (R Z5500 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2409,Z6120,Z2409,Z2409⟩,⟨Z3488,(R (R Z7103 u44 44) u108 108),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3758,(R Z7612 u99 99),(R u65 Z71 65)⟩,⟨(R u65 Z854 65),Z4827,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1762,Z5633,Z1762,Z1762⟩,⟨Z2634,(R Z6374 u99 99),Z2634,Z2634⟩⟩,⟨⟨(R u7 Z335 7),(R Z4036 u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1047,Z5266,Z1047,Z1047⟩,⟨(R Z1975 u118 118),(R Z5795 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2957 121),Z6580,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z496,(R Z4392 u93 93),Z496,Z496⟩,⟨(R u57 Z1248 57),(R Z5425 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z5988,Z2180,Z2180⟩,⟨Z3323,(R (R Z6789 u44 44) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z701 78),Z4630,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1569,(R (R Z5517 u93 93) u117 117),Z1569,Z1569⟩,⟨Z2438,Z6176,Z2438,Z2438⟩,⟨Z3546,Z7203,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R Z7325 u99 99),(R u1 Z7 1)⟩,⟨(R u71 Z745 71),Z4686,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u92 Z1639 92),(R Z5552 u93 93),(R u92 Z1639 92),(R u92 Z1639 92)⟩,⟨(R Z2501 u108 108),Z6240,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3854,(R (R Z7727 u44 44) u108 108),(R u7 (R u1 Z205 1) 7)⟩,⟨Z907,Z4876,Z907,Z907⟩,⟨Z1830,(R Z5671 u127 127),Z1830,Z1830⟩,⟨(R u84 Z2702 84),(R Z6424 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R u1 Z389 1),Z4270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u118 118),Z5314,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2030,(R Z5828 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3032 57),(R Z6634 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z545,(R (R Z4458 u56 56) u120 120),Z545,Z545⟩,⟨(R Z1364 u28 28),Z5448,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2295,Z6046,Z2295,Z2295⟩,⟨Z3376,(R Z6868 u99 99),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3651,(R (R (R Z7470 u44 44) u99 99) u108 108),(R u65 Z26 65)⟩,⟨Z783,(R (R Z4718 u117 117) u127 127),Z783,Z783⟩,⟨(R u65 Z1695 65),(R (R Z5576 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),Z6300,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u78 Z293 78),Z3886,(R Z7798 u99 99),(R u78 Z293 78)⟩,⟨(R u84 Z950 84),(R (R Z4900 u117 117) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,(R (R Z5714 u56 56) u120 120),Z1871,Z1871⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6468 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩,⟨⟨Z436,Z4318,Z436,Z436⟩,⟨(R u71 Z1158 71),(R Z5351 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2079 u120 120),(R Z5852 u127 127),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u92 Z3106 92),(R (R Z6674 u44 44) u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u92 Z586 92),Z4530,(R u92 Z586 92),(R u92 Z586 92)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5484 u117 117),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R u126 (R u78 Z2384 78) 126),Z6092,(R u126 (R u78 Z2384 78) 126),(R u126 (R u78 Z2384 78) 126)⟩,⟨Z3430,Z6990,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3716,(R (R Z7561 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R (R Z4796 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1749,Z5610,Z1749,Z1749⟩,⟨(R Z2608 u118 118),Z6344,(R Z2608 u118 118),(R Z2608 u118 118)⟩⟩,⟨⟨(R u71 Z322 71),(R Z3996 u93 93),(R Z7831 u99 99),(R u71 Z322 71)⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5234 u93 93) u127 127),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨(R Z1923 u117 117),(R (R Z5776 u56 56) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2940 57),Z6512,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u78 Z477 78),Z4362,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R Z5409 u56 56) u120 120),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u121 Z2121 121),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z6727 u44 44) u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4590,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R (R Z5505 u117 117) u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨Z2415,Z6134,Z2415,Z2415⟩,⟨Z3498,(R (R Z7148 u44 44) u108 108),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3763,Z7622,(R u7 (R u1 Z99 1) 7)⟩,⟨Z873,Z4832,Z873,Z873⟩,⟨Z1770,(R (R Z5640 u56 56) u120 120),Z1770,Z1770⟩,⟨Z2661,Z6384,Z2661,Z2661⟩⟩,⟨⟨(R u7 Z339 7),(R Z4048 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5287,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1984 7),Z5800,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),(R (R Z6588 u44 44) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z509,(R (R Z4406 u93 93) u117 117),Z509,Z509⟩,⟨(R u121 Z1271 121),(R Z5429 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2187,(R Z6004 u99 99),Z2187,Z2187⟩,⟨Z3328,(R Z6811 u99 99),Z3328,Z3328⟩⟩,⟨⟨Z705,(R (R Z4638 u56 56) u120 120),Z705,Z705⟩,⟨Z1579,(R Z5524 u93 93),Z1579,Z1579⟩,⟨(R Z2450 u127 127),Z6190,(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3563,(R (R Z7244 u44 44) u108 108),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,Z7391,(R u1 Z13 1)⟩,⟨(R u71 Z751 71),(R (R Z4698 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1646,(R Z5559 u93 93),Z1646,Z1646⟩,⟨(R Z2505 u108 108),Z6258,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3861,(R Z7777 u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨Z915,(R (R Z4880 u56 56) u120 120),Z915,Z915⟩,⟨(R Z1839 u44 44),Z5685,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u84 Z2712 84),Z6432,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨(R u1 Z401 1),Z4289,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1128 u118 118),(R Z5327 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2052,(R (R Z5834 u117 117) u127 127),Z2052,Z2052⟩,⟨(R u121 Z3047 121),(R Z6644 u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z551,(R Z4468 u127 127),Z551,Z551⟩,⟨(R u92 Z1373 92),Z5458,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6054,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,Z6877,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3661,(R (R Z7484 u44 44) u108 108),(R u65 Z30 65)⟩,⟨Z791,(R (R Z4722 u56 56) u120 120),Z791,Z791⟩,⟨Z1712,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1712,Z1712⟩,⟨Z2564,Z6314,Z2564,Z2564⟩⟩,⟨⟨(R u7 Z305 7),(R Z3919 u93 93),Z7810,(R u7 Z305 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5204 u117 117),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨Z1885,(R Z5739 u117 117),Z1885,Z1885⟩,⟨Z2839,(R (R Z6478 u44 44) u108 108),Z2839,Z2839⟩⟩,⟨⟨Z450,Z4326,Z450,Z450⟩,⟨(R u71 Z1167 71),Z5367,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z5858 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3195 126),Z6684,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z612,(R (R Z4543 u56 56) u120 120),Z612,Z612⟩,⟨(R u92 Z1443 92),(R (R Z5491 u56 56) u120 120),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R u126 Z2391 126),Z6102,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3445,(R (R Z7027 u44 44) u108 108),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3733,Z7577,(R u65 Z63 65)⟩,⟨(R u1 Z827 1),(R Z4809 u117 117),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1754,Z5618,Z1754,Z1754⟩,⟨Z2613,Z6354,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z327 71),Z4014,(R (R Z7843 u44 44) u108 108),(R u71 Z327 71)⟩,⟨(R u84 Z1019 84),(R (R Z5244 u56 56) u120 120),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1928,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R (R Z6520 u44 44) u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z481,(R Z4370 u93 93),Z481,Z481⟩,⟨Z1210,(R (R (R Z5416 u56 56) u120 120) u127 127),Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z5964,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6751,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u78 Z689 78),Z4602,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1556,(R Z5509 u93 93),Z1556,Z1556⟩,⟨Z2423,Z6148,Z2423,Z2423⟩,⟨Z3505,(R (R Z7167 u44 44) u108 108),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3793,(R (R Z7628 u44 44) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z891 84),(R Z4837 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1787,(R (R Z5644 u56 56) u120 120),Z1787,Z1787⟩,⟨(R Z2665 u99 99),Z6394,(R Z2665 u99 99),(R Z2665 u99 99)⟩⟩,⟨⟨(R u7 Z343 7),Z4232,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1077,(R Z5299 u117 117),Z1077,Z1077⟩,⟨(R u7 Z1992 7),(R Z5807 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6596,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z518,(R (R (R Z4410 u56 56) u93 93) u120 120),Z518,Z518⟩,⟨Z1288,Z5433,Z1288,Z1288⟩,⟨Z2204,Z6012,Z2204,Z2204⟩,⟨Z3337,Z6820,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z714 7),(R Z4646 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5531 u93 93) u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2454,(R Z6206 u99 99),Z2454,Z2454⟩,⟨Z3569,Z7262,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3619,(R (R Z7419 u44 44) u108 108),(R u1 Z18 1)⟩,⟨Z765,(R Z4706 u127 127),Z765,Z765⟩,⟨Z1652,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1652,Z1652⟩,⟨(R u57 Z2518 57),Z6272,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z268 u14 14),Z3866,(R Z7781 u99 99),(R Z268 u14 14)⟩,⟨(R Z938 u20 20),Z4889,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1857,(R Z5694 u117 117),Z1857,Z1857⟩,⟨(R u54 Z2726 54),Z6442,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4301 u56 56) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1137 7),Z5340,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2057,(R Z5839 u117 117),Z2057,Z2057⟩,⟨(R u121 Z3060 121),(R Z6652 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z573,Z4494,Z573,Z573⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5470 u56 56) u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2342,Z6066,Z2342,Z2342⟩,⟨Z3412,(R (R Z6913 u44 44) u108 108),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3689,Z7503,(R u65 Z34 65)⟩,⟨(R u78 Z798 78),(R Z4730 u127 127),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1726,(R (R Z5586 u93 93) u127 127),Z1726,Z1726⟩,⟨(R u54 Z2572 54),(R Z6324 u99 99),(R u54 Z2572 54),(R u54 Z2572 54)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3963 u56 56) u120 120),(R Z7821 u99 99),(R u7 Z314 7)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5218 u117 117),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨Z1895,(R (R Z5744 u56 56) u120 120),Z1895,Z1895⟩,⟨(R Z2848 u56 56),Z6488,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R Z461 u14 14),Z4340,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u71 Z1174 71),(R (R Z5387 u56 56) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2093 57),(R Z5862 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3202 126),(R (R Z6694 u44 44) u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z621 u14 14),Z4554,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5496 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2402,Z6112,Z2402,Z2402⟩,⟨Z3469,(R (R Z7049 u44 44) u108 108),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3754,Z7602,(R u65 Z67 65)⟩,⟨(R u65 Z847 65),(R (R Z4822 u93 93) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z5625,Z1758,Z1758⟩,⟨Z2626,Z6366,Z2626,Z2626⟩⟩,⟨⟨(R u71 Z331 71),Z4020,(R (R Z7851 u44 44) u108 108),(R u71 Z331 71)⟩,⟨Z1032,Z5260,Z1032,Z1032⟩,⟨Z1961,Z5790,Z1961,Z1961⟩,⟨(R u121 Z2953 121),Z6530,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u78 Z485 78),(R Z4382 u93 93),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1232 u120 120),(R Z5421 u93 93),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R (R Z2160 u44 44) u58 58),Z5976,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3319,(R (R Z6760 u44 44) u108 108),Z3319,Z3319⟩⟩,⟨⟨(R u78 Z695 78),Z4614,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1562,(R Z5513 u93 93),Z1562,Z1562⟩,⟨Z2428,Z6162,Z2428,Z2428⟩,⟨Z3521,Z7191,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3821,Z7634,(R Z162 u20 20)⟩,⟨Z897,Z4851,Z897,Z897⟩,⟨Z1791,(R (R Z5649 u117 117) u127 127),Z1791,Z1791⟩,⟨Z2674,Z6402,Z2674,Z2674⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4243 u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u54 Z1083 54),(R (R Z5304 u56 56) u120 120),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u7 Z1997 7),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3018,(R Z6604 u99 99),Z3018,Z3018⟩⟩,⟨⟨Z526,(R (R Z4420 u93 93) u127 127),Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5437,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2212 u44 44),Z6022,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,Z6854,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),Z4666,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R (R Z5538 u93 93) u117 117),Z1614,Z1614⟩,⟨(R (R Z2479 u44 44) u64 64),Z6216,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3575,(R Z7275 u99 99),Z3575,Z3575⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R (R Z7288 u44 44) u108 108),(R u1 Z4 1)⟩,⟨(R u71 Z739 71),(R (R Z4682 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u92 Z1633 92),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨Z2490,Z6228,Z2490,Z2490⟩⟩,⟨⟨(R u84 Z187 84),Z3835,(R (R Z7708 u44 44) u108 108),(R u84 Z187 84)⟩,⟨(R u84 Z904 84),Z4870,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1824,Z5666,Z1824,Z1824⟩,⟨(R u84 Z2696 84),Z6416,(R u84 Z2696 84),(R u84 Z2696 84)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4258 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1104,(R (R Z5310 u56 56) u120 120),Z1104,Z1104⟩,⟨(R u71 Z2019 71),(R Z5822 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6622,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z541,(R Z4454 u117 117),Z541,Z541⟩,⟨Z1355,(R Z5442 u127 127),Z1355,Z1355⟩,⟨(R (R Z2239 u99 99) u108 108),Z6036,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3372,(R Z6864 u99 99),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3645,(R (R Z7457 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R Z779 u14 14),(R (R (R Z4711 u56 56) u117 117) u120 120),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u1 Z1672 1),(R (R Z5573 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2541 121),Z6292,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u78 Z287 78),Z3882,(R (R Z7792 u44 44) u108 108),(R u78 Z287 78)⟩,⟨(R u84 Z945 84),(R (R Z4895 u56 56) u120 120),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1867 u99 99),(R (R (R Z5702 u56 56) u117 117) u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6452,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4312 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1146 7),Z5347,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R (R (R Z5847 u56 56) u117 117) u120 120),Z2074,Z2074⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6666,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u92 Z580 92),Z4506,(R u92 Z580 92),(R u92 Z580 92)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5480 u127 127),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u126 Z2377 126),Z6084,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z6973,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3710,(R (R Z7535 u44 44) u108 108),(R u1 Z39 1)⟩,⟨Z804,(R (R Z4781 u56 56) u120 120),Z804,Z804⟩,⟨Z1743,Z5603,Z1743,Z1743⟩,⟨Z2589,(R (R Z6336 u44 44) u108 108),Z2589,Z2589⟩⟩,⟨⟨(R u71 Z319 71),Z3990,(R (R (R Z7828 u44 44) u99 99) u108 108),(R u71 Z319 71)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R Z5230 u93 93),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R Z1920 u117 117),(R (R Z5758 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z6504,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4355 u117 117),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1196,(R (R Z5400 u56 56) u120 120),Z1196,Z1196⟩,⟨(R u121 Z2115 121),(R (R (R Z5869 u56 56) u117 117) u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),Z6708,(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z4579 u56 56) u120 120),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5502 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2411,Z6124,Z2411,Z2411⟩,⟨Z3489,(R (R Z7114 u44 44) u108 108),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z87,Z3759,(R (R (R Z7614 u44 44) u99 99) u108 108),Z87⟩,⟨(R u65 Z856 65),Z4828,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1763,(R (R Z5635 u56 56) u120 120),Z1763,Z1763⟩,⟨Z2637,(R Z6376 u99 99),Z2637,Z2637⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4038 u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1049,(R (R Z5274 u56 56) u120 120),Z1049,Z1049⟩,⟨(R Z1976 u118 118),Z5796,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2958 121),Z6582,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z497,(R Z4394 u93 93),Z497,Z497⟩,⟨(R u57 Z1253 57),(R Z5426 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2183 u108 108),Z5994,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3324,Z6790,Z3324,Z3324⟩⟩,⟨⟨(R u78 Z702 78),Z4631,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1574,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1574,Z1574⟩,⟨Z2440,Z6180,Z2440,Z2440⟩,⟨Z3547,(R (R Z7211 u44 44) u108 108),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3610,Z7329,(R u1 Z10 1)⟩,⟨(R u71 Z746 71),(R Z4690 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1640,(R Z5553 u93 93),Z1640,Z1640⟩,⟨(R Z2502 u108 108),Z6244,(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3858,(R (R Z7728 u44 44) u108 108),(R u7 (R u1 Z206 1) 7)⟩,⟨Z908,Z4877,Z908,Z908⟩,⟨Z1831,(R (R Z5677 u56 56) u120 120),Z1831,Z1831⟩,⟨Z2706,Z6426,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),Z4278,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1125 u118 118),(R Z5323 u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2035,(R (R Z5829 u56 56) u120 120),Z2035,Z2035⟩,⟨(R u57 Z3033 57),(R Z6636 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z546,Z4462,Z546,Z546⟩,⟨(R Z1365 u28 28),(R (R Z5451 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2308,Z6048,Z2308,Z2308⟩,⟨Z3378,(R (R Z6870 u44 44) u108 108),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3653,(R Z7471 u99 99),(R u65 Z27 65)⟩,⟨(R u78 Z787 78),(R (R Z4719 u117 117) u127 127),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u65 Z1703 65),(R (R Z5577 u93 93) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2556 u117 117),Z6304,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨Z296,Z3895,(R (R (R Z7799 u44 44) u99 99) u108 108),Z296⟩,⟨(R u84 Z952 84),(R (R Z4901 u56 56) u120 120),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1876,Z5718,Z1876,Z1876⟩,⟨Z2825,Z6472,Z2825,Z2825⟩⟩,⟨⟨Z440,Z4319,Z440,Z440⟩,⟨(R u71 Z1161 71),Z5357,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2080 u120 120),(R (R Z5854 u56 56) u120 120),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u92 Z3115 92),(R (R Z6676 u44 44) u108 108),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u92 Z589 92),Z4534,(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5485 u56 56) u120 120),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨(R u126 Z2386 126),Z6094,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3437,Z7007,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R (R Z7562 u44 44) u108 108),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),(R Z4799 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1750,(R Z5613 u117 117),Z1750,Z1750⟩,⟨Z2610,Z6348,Z2610,Z2610⟩⟩,⟨⟨(R u71 Z324 71),Z4000,(R (R Z7837 u44 44) u108 108),(R u71 Z324 71)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5241,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z1924,Z5777,Z1924,Z1924⟩,⟨(R u57 Z2941 57),Z6514,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4366 u127 127),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R (R Z5412 u56 56) u117 117) u120 120),(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u121 Z2123 121),Z5956,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6737,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4594,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1553,(R (R Z5506 u56 56) u120 120),Z1553,Z1553⟩,⟨Z2417,Z6136,Z2417,Z2417⟩,⟨Z3500,(R (R (R Z7154 u44 44) u99 99) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3764,(R (R Z7623 u44 44) u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z4833,Z882,Z882⟩,⟨Z1771,Z5641,Z1771,Z1771⟩,⟨(R Z2662 u99 99),(R (R Z6386 u44 44) u108 108),(R Z2662 u99 99),(R Z2662 u99 99)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4197 u93 93),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5288 u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1986 7),(R (R Z5804 u56 56) u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2962 121),Z6590,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z512,(R (R Z4407 u93 93) u117 117),Z512,Z512⟩,⟨(R u121 Z1276 121),(R (R Z5430 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2188 u108 108),Z6006,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3331,Z6812,Z3331,Z3331⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z4640 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1600 u93 93),(R Z5527 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R Z2451 u127 127),Z6192,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3564,Z7257,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3615,(R (R Z7393 u44 44) u108 108),(R u1 Z15 1)⟩,⟨Z754,(R (R Z4699 u56 56) u120 120),Z754,Z754⟩,⟨(R u92 Z1649 92),(R Z5560 u93 93),(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2506 u108 108),Z6260,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3862,(R (R (R Z7778 u44 44) u99 99) u108 108),(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,(R Z4882 u127 127),Z917,Z917⟩,⟨(R Z1842 u44 44),Z5687,(R Z1842 u44 44),(R Z1842 u44 44)⟩,⟨(R Z2713 u120 120),(R (R Z6434 u44 44) u108 108),(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u1 Z402 1),Z4290,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1129,(R (R Z5336 u93 93) u117 117),Z1129,Z1129⟩,⟨(R Z2053 u56 56),(R (R Z5835 u56 56) u120 120),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),(R Z6646 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z557,Z4474,Z557,Z557⟩,⟨(R u92 Z1375 92),Z5459,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6056,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3386,(R (R Z6878 u44 44) u108 108),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3663,(R (R Z7485 u44 44) u108 108),(R u65 Z31 65)⟩,⟨Z794,(R (R Z4724 u56 56) u120 120),Z794,Z794⟩,⟨Z1715,(R (R Z5582 u93 93) u117 117),Z1715,Z1715⟩,⟨(R u54 Z2566 54),Z6316,(R u54 Z2566 54),(R u54 Z2566 54)⟩⟩,⟨⟨(R u7 Z306 7),Z3923,(R (R Z7812 u44 44) u108 108),(R u7 Z306 7)⟩,⟨(R u84 Z999 84),(R (R Z5205 u56 56) u120 120),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1888,(R (R Z5740 u56 56) u120 120),Z1888,Z1888⟩,⟨Z2840,(R (R Z6480 u44 44) u108 108),Z2840,Z2840⟩⟩,⟨⟨Z454,Z4334,Z454,Z454⟩,⟨(R u71 Z1169 71),(R Z5369 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R (R Z5859 u117 117) u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3198 126),Z6686,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z615,(R (R Z4544 u56 56) u120 120),Z615,Z615⟩,⟨Z1458,(R Z5493 u127 127),Z1458,Z1458⟩,⟨(R u126 (R u78 Z2393 78) 126),Z6104,(R u126 (R u78 Z2393 78) 126),(R u126 (R u78 Z2393 78) 126)⟩,⟨Z3446,(R (R Z7031 u44 44) u108 108),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3735,(R (R Z7584 u44 44) u108 108),(R u65 Z64 65)⟩,⟨(R u65 Z840 65),(R (R Z4810 u56 56) u120 120),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1755,(R Z5621 u117 117),Z1755,Z1755⟩,⟨Z2619,Z6356,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z328 71),Z4016,(R (R Z7844 u44 44) u108 108),(R u71 Z328 71)⟩,⟨Z1023,Z5252,Z1023,Z1023⟩,⟨Z1951,(R (R Z5785 u117 117) u127 127),Z1951,Z1951⟩,⟨(R u121 Z2950 121),Z6524,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z482,(R Z4371 u93 93),Z482,Z482⟩,⟨(R u84 Z1219 84),(R Z5418 u93 93),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2136,Z5968,Z2136,Z2136⟩,⟨(R (R Z3315 u120 120) u127 127),Z6753,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z690 78),Z4603,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1557,(R Z5510 u93 93),Z1557,Z1557⟩,⟨Z2425,Z6150,Z2425,Z2425⟩,⟨Z3506,(R (R Z7168 u44 44) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3795,(R (R Z7629 u44 44) u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z892 84),(R (R Z4846 u56 56) u120 120),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1788,(R Z5646 u127 127),Z1788,Z1788⟩,⟨Z2666,Z6396,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z344 7),Z4233,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1079,(R (R Z5300 u56 56) u120 120),Z1079,Z1079⟩,⟨(R u7 Z1993 7),(R (R Z5808 u56 56) u120 120),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6598,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z519,(R Z4414 u93 93),Z519,Z519⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5434,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R (R Z6014 u44 44) u108 108),Z2207,Z2207⟩,⟨Z3339,(R (R Z6825 u44 44) u108 108),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z716 7),(R Z4648 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1604 u127 127),(R Z5534 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2463,(R Z6208 u99 99),Z2463,Z2463⟩,⟨Z3570,Z7263,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3620,Z7420,(R u65 Z19 65)⟩,⟨Z768,(R Z4707 u127 127),Z768,Z768⟩,⟨Z1656,(R (R Z5565 u93 93) u127 127),Z1656,Z1656⟩,⟨(R u57 Z2521 57),Z6276,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R Z269 u14 14),Z3868,(R (R Z7783 u44 44) u108 108),(R Z269 u14 14)⟩,⟨(R Z940 u20 20),(R Z4890 u117 117),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1860,(R (R Z5695 u56 56) u120 120),Z1860,Z1860⟩,⟨(R u54 Z2729 54),Z6444,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4302 u56 56) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1139 7),Z5343,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2061,(R (R Z5840 u56 56) u120 120),Z2061,Z2061⟩,⟨(R Z3069 u127 127),Z6656,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z574,(R (R Z4501 u56 56) u120 120),Z574,Z574⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5472 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2344,Z6068,Z2344,Z2344⟩,⟨Z3413,(R (R Z6942 u44 44) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z35,Z3690,Z7510,Z35⟩,⟨(R u78 Z799 78),Z4775,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1729,Z5593,Z1729,Z1729⟩,⟨(R u54 Z2573 54),Z6328,(R u54 Z2573 54),(R u54 Z2573 54)⟩⟩,⟨⟨(R u7 Z315 7),Z3967,(R Z7822 u99 99),(R u7 Z315 7)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R (R Z5219 u56 56) u120 120),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z1897,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1897,Z1897⟩,⟨(R Z2850 u56 56),Z6490,(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R Z462 u14 14),Z4342,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u71 Z1175 71),(R Z5389 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R (R (R Z5863 u56 56) u117 117) u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3203 126),(R (R Z6696 u44 44) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R Z623 u14 14),Z4566,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5497,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2403,Z6114,Z2403,Z2403⟩,⟨Z3470,Z7071,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3755,Z7603,(R u65 Z68 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4823 u56 56) u93 93) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1759,(R Z5628 u117 117),Z1759,Z1759⟩,⟨Z2629,Z6368,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z332 71),Z4022,Z7852,(R u71 Z332 71)⟩,⟨Z1034,Z5262,Z1034,Z1034⟩,⟨Z1963,(R Z5792 u117 117),Z1963,Z1963⟩,⟨(R u121 Z2954 121),Z6532,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z486,(R Z4386 u93 93),Z486,Z486⟩,⟨Z1235,(R Z5422 u93 93),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z5980,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3320,(R (R Z6775 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u78 Z696 78),(R Z4618 u127 127),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1564,(R Z5514 u93 93),Z1564,Z1564⟩,⟨Z2431,Z6164,Z2431,Z2431⟩,⟨Z3522,Z7193,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z163,Z3823,Z7641,Z163⟩,⟨Z899,(R (R Z4856 u56 56) u120 120),Z899,Z899⟩,⟨Z1818,(R (R Z5650 u56 56) u120 120),Z1818,Z1818⟩,⟨Z2680,Z6404,Z2680,Z2680⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4244 u56 56) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1088,(R Z5306 u127 127),Z1088,Z1088⟩,⟨(R u71 Z2007 71),(R Z5816 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3019 57),Z6612,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z529,Z4434,Z529,Z529⟩,⟨(R u92 Z1317 92),Z5438,(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2213 u44 44),Z6024,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R Z6856 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),(R Z4670 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5539 u56 56) u93 93) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R Z6218 u44 44) u108 108),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3577,(R (R Z7279 u44 44) u108 108),Z3577,Z3577⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3596,(R (R Z7289 u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u71 Z740 71),(R (R Z4683 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u92 Z1637 92),(R (R Z5550 u93 93) u127 127),(R u92 Z1637 92),(R u92 Z1637 92)⟩,⟨Z2495,Z6232,Z2495,Z2495⟩⟩,⟨⟨Z189,Z3837,(R (R (R Z7714 u44 44) u99 99) u108 108),Z189⟩,⟨(R u84 Z905 84),(R (R Z4873 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1825,(R (R Z5669 u56 56) u120 120),Z1825,Z1825⟩,⟨Z2700,Z6420,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z370 71),Z4264,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1105,(R (R (R Z5311 u56 56) u120 120) u127 127),Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R (R Z5825 u56 56) u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3030 57),Z6628,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z543,(R Z4455 u117 117),Z543,Z543⟩,⟨Z1358,Z5445,Z1358,Z1358⟩,⟨(R (R Z2240 u99 99) u108 108),Z6040,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3373,(R (R (R Z6865 u44 44) u99 99) u108 108),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3647,Z7459,(R u65 Z24 65)⟩,⟨(R Z780 u14 14),(R (R (R Z4712 u56 56) u117 117) u120 120),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u65 Z1692 65),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),Z6294,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u78 Z290 78),Z3883,(R (R Z7793 u44 44) u108 108),(R u78 Z290 78)⟩,⟨(R u84 Z947 84),(R Z4897 u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1868 u99 99) u108 108),(R (R Z5705 u56 56) u120 120),(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6460,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4314 u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1148 7),(R Z5348 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2077 u120 120),(R (R Z5850 u56 56) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),Z6668,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4510 u127 127),Z583,Z583⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5481,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u126 Z2380 126),(R (R Z6086 u44 44) u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z6980,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3713,(R (R (R Z7548 u44 44) u99 99) u108 108),(R u1 Z40 1)⟩,⟨Z809,Z4794,Z809,Z809⟩,⟨Z1744,(R (R Z5605 u56 56) u120 120),Z1744,Z1744⟩,⟨Z2602,Z6340,Z2602,Z2602⟩⟩,⟨⟨(R u71 Z320 71),Z3992,(R (R (R Z7829 u44 44) u99 99) u108 108),(R u71 Z320 71)⟩,⟨(R u92 (R u84 Z1011 84) 92),(R (R Z5231 u93 93) u117 117),(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R Z1921 u117 117),(R (R Z5765 u56 56) u120 120),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6506 u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4356 u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1203 u20 20),(R (R Z5405 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2117 121),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z6710,Z3231,Z3231⟩⟩,⟨⟨(R u78 Z679 78),Z4582,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u126 Z1544 126),(R (R (R Z5503 u56 56) u117 117) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2412,Z6126,Z2412,Z2412⟩,⟨Z3491,(R Z7138 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3760,(R Z7615 u99 99),Z88⟩,⟨Z859,Z4830,Z859,Z859⟩,⟨Z1764,(R Z5637 u127 127),Z1764,Z1764⟩,⟨Z2646,Z6380,Z2646,Z2646⟩⟩,⟨⟨(R u7 Z337 7),Z4042,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1070 u93 93),Z5280,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1977,(R Z5798 u117 117),Z1977,Z1977⟩,⟨(R u121 Z2959 121),Z6584,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z499,(R Z4404 u93 93),Z499,Z499⟩,⟨(R u57 Z1254 57),(R (R Z5427 u93 93) u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2185 u108 108),Z5996,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3325,(R (R Z6802 u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z703 78),Z4632,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1577,(R Z5519 u93 93),Z1577,Z1577⟩,⟨(R Z2448 u127 127),Z6184,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3548,(R (R Z7223 u44 44) u108 108),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3611,(R (R Z7366 u44 44) u108 108),(R u1 Z11 1)⟩,⟨(R u71 Z748 71),(R Z4696 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u92 Z1643 92),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2503 u108 108),Z6248,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3859,(R (R Z7729 u44 44) u108 108),(R u7 (R u1 Z207 1) 7)⟩,⟨Z909,Z4878,Z909,Z909⟩,⟨Z1834,Z5681,Z1834,Z1834⟩,⟨(R u84 Z2707 84),Z6428,(R u84 Z2707 84),(R u84 Z2707 84)⟩⟩,⟨⟨(R u1 Z396 1),Z4280,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R Z1126 u118 118),(R (R Z5324 u56 56) u120 120),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2041,(R Z5831 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3034 57),(R (R (R Z6638 u44 44) u99 99) u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z547,(R Z4466 u127 127),Z547,Z547⟩,⟨(R u92 Z1370 92),Z5452,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2310,Z6050,Z2310,Z2310⟩,⟨Z3382,(R (R Z6874 u44 44) u108 108),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3656,(R (R Z7479 u44 44) u108 108),(R u65 Z28 65)⟩,⟨(R u78 Z788 78),(R (R Z4720 u117 117) u127 127),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u65 Z1704 65),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2560,Z6306,Z2560,Z2560⟩⟩,⟨⟨(R u7 Z303 7),Z3907,(R Z7801 u99 99),(R u7 Z303 7)⟩,⟨Z969,(R (R (R Z4902 u56 56) u120 120) u127 127),Z969,Z969⟩,⟨Z1879,(R (R Z5722 u56 56) u120 120),Z1879,Z1879⟩,⟨Z2836,Z6474,Z2836,Z2836⟩⟩,⟨⟨Z443,Z4320,Z443,Z443⟩,⟨(R u71 Z1163 71),(R (R Z5360 u56 56) u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u120 120),(R Z5856 u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R Z3118 u108 108),Z6680,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4541 u56 56) u120 120),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5487 u127 127),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R u126 Z2388 126),Z6096,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3441,(R (R (R Z7018 u44 44) u99 99) u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z61,Z3719,(R Z7571 u99 99),Z61⟩,⟨(R u1 Z823 1),Z4800,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R (R Z5614 u56 56) u120 120),Z1752,Z1752⟩,⟨(R Z2611 u118 118),Z6350,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z325 71),Z4002,(R (R Z7838 u44 44) u108 108),(R u71 Z325 71)⟩,⟨(R u84 Z1015 84),Z5242,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1925,(R Z5778 u127 127),Z1925,Z1925⟩,⟨(R u57 Z2947 57),Z6516,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4368 u127 127),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R Z1208 u20 20) u56 56),(R (R Z5414 u117 117) u127 127),(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u121 Z2125 121),Z5960,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3302 126),(R (R Z6744 u44 44) u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u78 Z684 78),Z4595,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1554,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1554,Z1554⟩,⟨Z2418,(R Z6142 u99 99),Z2418,Z2418⟩,⟨Z3501,(R (R Z7159 u44 44) u108 108),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3776,Z7626,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z885 u20 20),(R Z4834 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1773,(R Z5642 u127 127),Z1773,Z1773⟩,⟨(R Z2663 u99 99),(R (R Z6388 u44 44) u108 108),(R Z2663 u99 99),(R Z2663 u99 99)⟩⟩,⟨⟨(R u7 Z341 7),Z4210,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R Z5289 u56 56) u120 120),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1987 7),Z5805,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2963 121),Z6592,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z514,(R (R Z4408 u93 93) u117 117),Z514,Z514⟩,⟨(R u121 Z1277 121),Z5431,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2189,Z6008,Z2189,Z2189⟩,⟨Z3333,(R (R Z6814 u44 44) u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z710 7),Z4642,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5528 u93 93) u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2452 u127 127),Z6200,(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3566,(R Z7258 u99 99),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R (R Z7407 u44 44) u108 108),(R u1 Z16 1)⟩,⟨Z758,(R (R Z4700 u56 56) u120 120),Z758,Z758⟩,⟨(R u92 Z1650 92),(R Z5561 u93 93),(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R u57 Z2509 57),Z6264,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3863,(R Z7779 u99 99),(R u71 (R u65 Z233 65) 71)⟩,⟨Z932,(R (R Z4886 u56 56) u120 120),Z932,Z932⟩,⟨(R Z1843 u44 44),(R (R Z5690 u56 56) u120 120),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u54 Z2722 54),(R (R Z6436 u44 44) u108 108),(R u54 Z2722 54),(R u54 Z2722 54)⟩⟩,⟨⟨(R u1 Z405 1),Z4291,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1132 7),(R (R (R Z5337 u56 56) u93 93) u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2054 u56 56),(R (R (R Z5836 u56 56) u120 120) u127 127),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 Z3058 121),(R Z6648 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4478,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1384,(R (R Z5461 u56 56) u120 120),Z1384,Z1384⟩,⟨Z2334,Z6058,Z2334,Z2334⟩,⟨Z3388,(R (R Z6879 u44 44) u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3666,Z7489,(R u65 Z32 65)⟩,⟨(R u78 Z796 78),(R (R (R Z4725 u56 56) u120 120) u127 127),(R u78 Z796 78),(R u78 Z796 78)⟩,⟨Z1723,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1723,Z1723⟩,⟨(R u54 Z2567 54),Z6318,(R u54 Z2567 54),(R u54 Z2567 54)⟩⟩,⟨⟨(R u7 Z309 7),Z3939,(R (R Z7813 u44 44) u108 108),(R u7 Z309 7)⟩,⟨(R u92 (R u84 Z1001 84) 92),Z5214,(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨Z1893,(R Z5742 u127 127),Z1893,Z1893⟩,⟨Z2842,Z6484,Z2842,Z2842⟩⟩,⟨⟨Z455,Z4336,Z455,Z455⟩,⟨(R u71 Z1171 71),(R (R Z5370 u56 56) u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R (R Z5860 u56 56) u120 120),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3199 126),Z6688,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z618,Z4546,Z618,Z618⟩,⟨Z1461,Z5494,Z1461,Z1461⟩,⟨(R u126 (R u78 Z2394 78) 126),Z6108,(R u126 (R u78 Z2394 78) 126),(R u126 (R u78 Z2394 78) 126)⟩,⟨Z3447,(R (R Z7032 u44 44) u108 108),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R Z7598 u99 99),(R u65 Z65 65)⟩,⟨(R u65 Z843 65),(R Z4812 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1756,(R (R Z5622 u56 56) u120 120),Z1756,Z1756⟩,⟨Z2620,Z6358,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z329 71),Z4017,(R (R Z7845 u44 44) u108 108),(R u71 Z329 71)⟩,⟨Z1025,(R (R Z5255 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1954,(R (R Z5786 u56 56) u120 120),Z1954,Z1954⟩,⟨(R u121 Z2951 121),Z6526,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u78 Z483 78),(R Z4372 u93 93),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u84 Z1220 84),(R Z5419 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z5972,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3317,Z6755,Z3317,Z3317⟩⟩,⟨⟨(R u78 Z691 78),Z4604,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1558,(R Z5511 u93 93),Z1558,Z1558⟩,⟨Z2426,Z6152,Z2426,Z2426⟩,⟨Z3517,(R (R Z7169 u44 44) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z141,Z3799,Z7630,Z141⟩,⟨(R u84 Z894 84),(R Z4848 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1789,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1789,Z1789⟩,⟨Z2668,Z6398,Z2668,Z2668⟩⟩,⟨⟨(R u71 Z361 71),(R Z4240 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u54 Z1080 54),Z5301,(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u7 Z1995 7),(R Z5810 u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6600,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z522,(R Z4416 u93 93),Z522,Z522⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5435,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2209,(R (R Z6016 u44 44) u108 108),Z2209,Z2209⟩,⟨Z3341,(R (R Z6835 u44 44) u108 108),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z719 7),Z4654,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5536 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6212,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3572,(R (R Z7268 u44 44) u108 108),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3635,Z7439,(R u65 Z20 65)⟩,⟨Z775,(R Z4708 u127 127),Z775,Z775⟩,⟨Z1659,(R (R Z5568 u93 93) u117 117),Z1659,Z1659⟩,⟨(R u57 Z2522 57),(R (R Z6280 u44 44) u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨Z270,Z3875,(R (R Z7787 u44 44) u108 108),Z270⟩,⟨(R Z941 u20 20),(R (R Z4891 u56 56) u120 120),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1863,Z5696,Z1863,Z1863⟩,⟨Z2735,Z6446,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4303 u56 56) u120 120),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1141 7),Z5344,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2067,Z5841,Z2067,Z2067⟩,⟨Z3071,(R (R Z6658 u44 44) u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u92 Z575 92),(R (R Z4502 u56 56) u120 120),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨(R u92 Z1426 92),Z5473,(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2345,Z6072,Z2345,Z2345⟩,⟨Z3417,Z6950,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,Z7513,(R u1 Z36 1)⟩,⟨(R u78 Z800 78),Z4776,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨Z1733,(R Z5594 u117 117),Z1733,Z1733⟩,⟨Z2576,Z6330,Z2576,Z2576⟩⟩,⟨⟨(R u7 Z316 7),Z3984,(R (R (R Z7823 u44 44) u99 99) u108 108),(R u7 Z316 7)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5222 u93 93),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨Z1899,(R Z5748 u117 117),Z1899,Z1899⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6492,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u78 Z467 78),Z4346,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1177,(R Z5393 u117 117),Z1177,Z1177⟩,⟨(R u57 Z2097 57),(R (R Z5866 u56 56) u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3205 126),(R (R Z6698 u44 44) u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z625,Z4570,Z625,Z625⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5498 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2404,Z6116,Z2404,Z2404⟩,⟨Z3471,(R (R Z7078 u44 44) u108 108),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3756,Z7604,(R u65 Z69 65)⟩,⟨(R u65 Z851 65),(R (R Z4825 u93 93) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1760,(R (R Z5629 u56 56) u120 120),Z1760,Z1760⟩,⟨Z2632,Z6370,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z333 71),Z4026,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1044,(R Z5264 u117 117),Z1044,Z1044⟩,⟨(R Z1971 u118 118),(R (R Z5793 u56 56) u120 120),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2955 121),Z6572,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z490,(R Z4388 u93 93),Z490,Z490⟩,⟨(R u57 Z1239 57),(R Z5423 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z5984,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3321,Z6782,Z3321,Z3321⟩⟩,⟨⟨(R u78 Z699 78),(R Z4620 u127 127),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1566,(R Z5515 u93 93),Z1566,Z1566⟩,⟨Z2432,Z6168,Z2432,Z2432⟩,⟨Z3524,(R Z7195 u99 99),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3824,(R (R (R Z7669 u44 44) u99 99) u108 108),(R Z164 u20 20)⟩,⟨(R u84 Z901 84),Z4860,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1819,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1819,Z1819⟩,⟨(R (R Z2689 u20 20) u56 56),Z6406,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z365 71),Z4248,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u54 Z1089 54),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u71 Z2012 71),Z5817,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R (R Z6614 u44 44) u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z535,Z4436,Z535,Z535⟩,⟨(R u92 Z1328 92),(R Z5439 u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6028,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3355,Z6858,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4673,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5541 u93 93) u127 127),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2482,(R (R Z6220 u44 44) u108 108),Z2482,Z2482⟩,⟨Z3579,(R (R Z7283 u44 44) u108 108),Z3579,Z3579⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3608,Z7290,(R u1 Z6 1)⟩,⟨(R u71 Z742 71),(R (R Z4684 u56 56) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u92 Z1638 92),(R Z5551 u93 93),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨Z2500,Z6236,Z2500,Z2500⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3840,(R (R Z7723 u44 44) u108 108),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z906 84),(R Z4875 u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1828,Z5670,Z1828,Z1828⟩,⟨(R u84 Z2701 84),(R Z6422 u99 99),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨Z387,Z4266,Z387,Z387⟩,⟨Z1108,(R Z5313 u93 93),Z1108,Z1108⟩,⟨(R Z2024 u99 99),(R Z5827 u127 127),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u57 Z3031 57),(R Z6632 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z544,(R Z4456 u117 117),Z544,Z544⟩,⟨(R Z1363 u28 28),Z5446,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2241 u99 99),Z6044,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3375,(R Z6867 u99 99),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3649,(R (R Z7464 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R Z782 u14 14),(R Z4716 u117 117),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u65 Z1694 65),(R Z5575 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),Z6296,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z292,Z3885,Z7796,Z292⟩,⟨(R u84 Z948 84),(R (R (R Z4898 u56 56) u117 117) u120 120),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1869 u99 99) u108 108),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2790 54) 62),Z6464,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4316 u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1149 7),(R (R Z5349 u56 56) u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2078,(R (R (R Z5851 u56 56) u120 120) u127 127),Z2078,Z2078⟩,⟨(R u92 Z3104 92),Z6672,(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u92 Z584 92),Z4518,(R u92 Z584 92),(R u92 Z584 92)⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5483,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R u126 Z2382 126),(R (R Z6088 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z6983,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3715,(R (R Z7557 u44 44) u108 108),(R u1 Z41 1)⟩,⟨Z811,(R Z4795 u117 117),Z811,Z811⟩,⟨Z1746,(R Z5607 u127 127),Z1746,Z1746⟩,⟨(R Z2607 u118 118),Z6342,(R Z2607 u118 118),(R Z2607 u118 118)⟩⟩,⟨⟨(R u71 Z321 71),(R Z3994 u93 93),(R Z7830 u99 99),(R u71 Z321 71)⟩,⟨(R u84 Z1012 84),(R (R (R Z5232 u56 56) u93 93) u120 120),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1922 u117 117),(R (R Z5771 u56 56) u120 120),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6508 u99 99),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4358 u56 56) u120 120),Z476,Z476⟩,⟨(R (R Z1204 u20 20) u56 56),(R Z5407 u127 127),(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨(R u121 Z2119 121),(R (R Z5871 u117 117) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6712,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),(R Z4586 u127 127),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),(R Z5504 u117 117),(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2413,Z6128,Z2413,Z2413⟩,⟨Z3493,(R (R Z7141 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3762,Z7621,(R u7 (R u1 Z89 1) 7)⟩,⟨Z864,Z4831,Z864,Z864⟩,⟨Z1768,(R Z5639 u117 117),Z1768,Z1768⟩,⟨(R Z2660 u99 99),Z6382,(R Z2660 u99 99),(R Z2660 u99 99)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4046 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1072 u117 117),(R (R Z5282 u56 56) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z5799 u56 56) u120 120),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2960 121),(R (R Z6586 u44 44) u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z503,(R (R Z4405 u93 93) u117 117),Z503,Z503⟩,⟨(R u121 Z1270 121),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2186 u108 108),Z5998,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3326,Z6806,Z3326,Z3326⟩⟩,⟨⟨(R u78 Z704 78),(R Z4636 u117 117),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1578,(R (R Z5520 u93 93) u127 127),Z1578,Z1578⟩,⟨Z2449,Z6188,Z2449,Z2449⟩,⟨Z3550,(R (R Z7234 u44 44) u108 108),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R (R (R Z7379 u44 44) u99 99) u108 108),(R u1 Z12 1)⟩,⟨(R u71 Z749 71),(R (R Z4697 u56 56) u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u92 Z1644 92),(R (R Z5558 u93 93) u127 127),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2504,Z6252,Z2504,Z2504⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3860,(R (R Z7772 u44 44) u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨Z910,(R Z4879 u117 117),Z910,Z910⟩,⟨Z1837,(R (R Z5684 u56 56) u120 120),Z1837,Z1837⟩,⟨(R u84 Z2708 84),Z6430,(R u84 Z2708 84),(R u84 Z2708 84)⟩⟩,⟨⟨(R u1 Z398 1),Z4284,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u118 118),(R Z5326 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2048,(R (R (R Z5832 u56 56) u117 117) u120 120),Z2048,Z2048⟩,⟨(R u121 Z3046 121),(R (R (R Z6640 u44 44) u99 99) u108 108),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z548,(R Z4467 u127 127),Z548,Z548⟩,⟨(R u92 Z1372 92),(R Z5453 u127 127),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6052,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,Z6876,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3658,(R (R Z7483 u44 44) u108 108),(R u65 Z29 65)⟩,⟨Z790,(R (R Z4721 u56 56) u120 120),Z790,Z790⟩,⟨(R Z1706 u99 99),(R (R Z5580 u93 93) u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u54 Z2561 54),Z6308,(R u54 Z2561 54),(R u54 Z2561 54)⟩⟩,⟨⟨(R u7 Z304 7),Z3915,(R (R Z7808 u44 44) u108 108),(R u7 Z304 7)⟩,⟨(R u84 Z997 84),Z5197,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1883,(R (R Z5729 u56 56) u120 120),Z1883,Z1883⟩,⟨Z2837,Z6476,Z2837,Z2837⟩⟩,⟨⟨Z444,Z4322,Z444,Z444⟩,⟨(R u71 Z1165 71),(R Z5362 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u120 120),(R (R (R Z5857 u56 56) u117 117) u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6682,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z599,(R (R Z4542 u56 56) u120 120),Z599,Z599⟩,⟨(R u92 (R u84 Z1440 84) 92),(R Z5490 u117 117),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u126 (R u78 Z2390 78) 126),Z6100,(R u126 (R u78 Z2390 78) 126),(R u126 (R u78 Z2390 78) 126)⟩,⟨Z3443,(R (R Z7023 u44 44) u108 108),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3722,Z7575,(R u65 Z62 65)⟩,⟨(R u1 Z825 1),Z4806,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1753,(R Z5616 u127 127),Z1753,Z1753⟩,⟨(R Z2612 u118 118),Z6352,(R Z2612 u118 118),(R Z2612 u118 118)⟩⟩,⟨⟨(R u71 Z326 71),Z4010,Z7842,(R u71 Z326 71)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5243 u117 117),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R u54 Z1927 54),(R (R Z5780 u56 56) u120 120),(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6518 u44 44) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z480,(R Z4369 u93 93),Z480,Z480⟩,⟨(R u84 Z1209 84),(R (R Z5415 u56 56) u120 120),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),Z5962,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3303 126),Z6750,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u78 Z687 78),Z4598,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1555,(R Z5508 u127 127),Z1555,Z1555⟩,⟨Z2420,(R Z6144 u99 99),Z2420,Z2420⟩,⟨Z3503,(R (R Z7163 u44 44) u108 108),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3789,(R (R Z7627 u44 44) u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z887 u20 20),(R (R Z4835 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1779,(R Z5643 u117 117),Z1779,Z1779⟩,⟨(R Z2664 u99 99),Z6392,(R Z2664 u99 99),(R Z2664 u99 99)⟩⟩,⟨⟨(R u7 Z342 7),Z4218,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1076,(R Z5291 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1990 7),(R Z5806 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2964 121),Z6594,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z515,(R (R (R Z4409 u56 56) u93 93) u120 120),Z515,Z515⟩,⟨(R Z1282 u93 93),Z5432,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2202,Z6010,Z2202,Z2202⟩,⟨Z3334,Z6817,Z3334,Z3334⟩⟩,⟨⟨(R u7 Z713 7),(R Z4645 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5529 u56 56) u93 93) u120 120),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2453 u127 127),Z6204,(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3568,(R (R Z7261 u44 44) u108 108),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3618,Z7414,(R u1 Z17 1)⟩,⟨Z764,Z4702,Z764,Z764⟩,⟨(R u92 Z1651 92),(R (R Z5562 u93 93) u117 117),(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R u57 Z2512 57),(R Z6268 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z247,Z3864,(R Z7780 u99 99),Z247⟩,⟨Z935,(R Z4888 u127 127),Z935,Z935⟩,⟨Z1856,Z5693,Z1856,Z1856⟩,⟨(R u54 Z2723 54),Z6440,(R u54 Z2723 54),(R u54 Z2723 54)⟩⟩,⟨⟨(R u65 Z415 65),Z4294,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1135 7),(R (R Z5339 u93 93) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u56 56),(R Z5837 u127 127),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3059 121),(R Z6650 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4482,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1393,(R Z5463 u127 127),Z1393,Z1393⟩,⟨Z2339,Z6060,Z2339,Z2339⟩,⟨Z3390,(R (R Z6880 u44 44) u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3668,(R (R Z7497 u44 44) u108 108),(R u65 Z33 65)⟩,⟨(R u78 Z797 78),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1724,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1724,Z1724⟩,⟨Z2570,Z6320,Z2570,Z2570⟩⟩,⟨⟨(R u7 Z311 7),Z3947,(R (R (R Z7819 u44 44) u99 99) u108 108),(R u7 Z311 7)⟩,⟨(R u84 Z1003 84),Z5216,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨Z1894,(R Z5743 u117 117),Z1894,Z1894⟩,⟨Z2843,Z6486,Z2843,Z2843⟩⟩,⟨⟨Z456,Z4338,Z456,Z456⟩,⟨(R u71 Z1172 71),(R (R Z5379 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2091 57),(R (R (R Z5861 u56 56) u120 120) u127 127),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3200 126),(R (R Z6692 u44 44) u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4550 u127 127),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1464,(R Z5495 u117 117),Z1464,Z1464⟩,⟨Z2401,Z6110,Z2401,Z2401⟩,⟨Z3449,Z7042,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3752,(R (R Z7601 u44 44) u108 108),(R u65 Z66 65)⟩,⟨(R u65 Z845 65),(R Z4813 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,(R Z5624 u127 127),Z1757,Z1757⟩,⟨Z2623,Z6360,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z330 71),Z4018,(R (R Z7849 u44 44) u108 108),(R u71 Z330 71)⟩,⟨Z1027,(R Z5257 u127 127),Z1027,Z1027⟩,⟨Z1957,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1957,Z1957⟩,⟨(R u121 Z2952 121),Z6528,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u78 Z484 78),(R Z4374 u93 93),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1222,(R Z5420 u93 93),Z1222,Z1222⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z5974,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3318,Z6756,Z3318,Z3318⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4610 u56 56) u120 120),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1560,(R Z5512 u93 93),Z1560,Z1560⟩,⟨Z2427,Z6160,Z2427,Z2427⟩,⟨Z3519,(R (R Z7184 u44 44) u108 108),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z156,Z3800,Z7631,Z156⟩,⟨Z895,Z4850,Z895,Z895⟩,⟨Z1790,(R Z5648 u117 117),Z1790,Z1790⟩,⟨Z2669,Z6400,Z2669,Z2669⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4242 u56 56) u120 120),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1082,(R Z5303 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1996 7),(R (R (R Z5811 u56 56) u117 117) u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6602 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z523,(R (R Z4418 u93 93) u127 127),Z523,Z523⟩,⟨(R (R Z1312 u28 28) u58 58),Z5436,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2210 u44 44),Z6020,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,(R (R Z6852 u44 44) u108 108),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4662 u56 56) u120 120),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5537 u93 93),Z1606,Z1606⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6214,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3574,(R (R (R Z7274 u44 44) u99 99) u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3642,(R (R Z7440 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z777,(R (R (R Z4709 u56 56) u117 117) u120 120),Z777,Z777⟩,⟨(R u1 Z1663 1),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2524 57),Z6284,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z271 u14 14),Z3880,Z7790,(R Z271 u14 14)⟩,⟨(R Z942 u20 20),(R Z4893 u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1865 u99 99) u108 108),(R Z5697 u127 127),(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6448,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4306,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1143 7),Z5345,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2069,(R Z5842 u127 127),Z2069,Z2069⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z6660 u44 44) u108 108),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z577,(R (R Z4503 u56 56) u120 120),Z577,Z577⟩,⟨(R u92 Z1427 92),Z5476,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨Z2346,(R Z6076 u99 99),Z2346,Z2346⟩,⟨Z3422,(R (R Z6955 u44 44) u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3707,(R (R Z7518 u44 44) u108 108),(R u1 Z37 1)⟩,⟨Z802,Z4779,Z802,Z802⟩,⟨Z1740,(R (R Z5595 u56 56) u120 120),Z1740,Z1740⟩,⟨(R u54 Z2579 54),Z6332,(R u54 Z2579 54),(R u54 Z2579 54)⟩⟩,⟨⟨(R u7 Z317 7),Z3986,(R Z7825 u99 99),(R u7 Z317 7)⟩,⟨(R u84 Z1008 84),(R Z5224 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1902,(R (R Z5750 u56 56) u120 120),Z1902,Z1902⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6500,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨Z469,Z4350,Z469,Z469⟩,⟨Z1182,(R (R Z5394 u56 56) u120 120),Z1182,Z1182⟩,⟨(R u57 Z2100 57),(R (R (R Z5867 u56 56) u120 120) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3206 126),(R (R Z6700 u44 44) u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4577 u56 56) u120 120),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5499 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2407,Z6118,Z2407,Z2407⟩,⟨Z3472,Z7098,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3757,(R (R Z7608 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R u65 Z853 65),Z4826,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1761,(R Z5631 u127 127),Z1761,Z1761⟩,⟨Z2633,Z6372,Z2633,Z2633⟩⟩,⟨⟨Z334,Z4030,Z334,Z334⟩,⟨Z1046,(R (R Z5265 u56 56) u120 120),Z1046,Z1046⟩,⟨(R Z1974 u118 118),Z5794,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2956 121),(R Z6576 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4390 u93 93),Z493,Z493⟩,⟨(R u57 Z1242 57),(R Z5424 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2171,Z5986,Z2171,Z2171⟩,⟨Z3322,Z6784,Z3322,Z3322⟩⟩,⟨⟨(R u78 Z700 78),Z4621,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1568,(R Z5516 u93 93),Z1568,Z1568⟩,⟨Z2434,Z6172,Z2434,Z2434⟩,⟨Z3545,(R (R Z7198 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3830,(R Z7672 u99 99),(R Z166 u20 20)⟩,⟨(R u84 Z902 84),(R (R Z4865 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1821,(R Z5652 u127 127),Z1821,Z1821⟩,⟨(R (R Z2691 u20 20) u56 56),Z6408,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩⟩,⟨⟨(R u71 Z367 71),Z4254,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u54 Z1092 54),(R Z5308 u117 117),(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨(R u71 Z2013 71),(R (R Z5820 u56 56) u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),(R (R Z6616 u44 44) u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z538,Z4437,Z538,Z538⟩,⟨Z1339,(R (R Z5440 u56 56) u120 120),Z1339,Z1339⟩,⟨(R (R Z2237 u99 99) u108 108),Z6032,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3357,(R (R Z6859 u44 44) u108 108),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z4674,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5545 u93 93),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2488,Z6224,Z2488,Z2488⟩,⟨Z3589,Z7286,Z3589,Z3589⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39920 ok39920)
