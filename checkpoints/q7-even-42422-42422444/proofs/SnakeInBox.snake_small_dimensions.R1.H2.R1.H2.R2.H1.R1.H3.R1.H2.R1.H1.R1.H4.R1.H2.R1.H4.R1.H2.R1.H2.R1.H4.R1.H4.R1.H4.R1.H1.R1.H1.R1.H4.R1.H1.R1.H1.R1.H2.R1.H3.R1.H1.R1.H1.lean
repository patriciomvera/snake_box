import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s36045 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3383707) (lf 7305793440084505690132) (lf 155653)) (node (lf 15101075601) (lf 810733703289798684) (lf 15101075601) (lf 15101075601)) (node (lf 125908377182403) (lf 1080963974583681078) (lf 125908377182403) (lf 125908377182403)) (node (lf 195719848542244) (lf 1103489670777962516) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155085) (lf 954863182198259719) (lf 108862791794726) (lf 1155085)) (node (lf 12416589961) (lf 6715425585324827770924) (lf 12416589961) (lf 12416589961)) (node (lf 121510062301381) (lf 16644030584) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 1130514568285077542) (lf 2023669) (lf 2023669))) (node (node (lf 12013723795) (lf 119856096428122) (lf 8781623061066245931070) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 9150666019036560490540) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1531272257522516036) (lf 1008922871206690900) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3482023) (lf 1103500669249847366) (lf 3482023) (lf 3482023))) (node (node (lf 119307280490633) (lf 8486367048604578218008) (lf 119307280490633) (lf 119307280490633)) (node (lf 12953526455) (lf 1008905281033994292) (lf 12953526455) (lf 12953526455)) (node (lf 9224371956933029675162) (lf 9150621013826612281444) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195211) (lf 7969849198544423469064) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1204363) (lf 83568655269899) (lf 828755799991205910) (lf 1204363)) (node (lf 8338730055520019054755) (lf 119857237147676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 123158993305676) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407143297191) (lf 138001058545686) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7527046286980775231620) (lf 1138774) (lf 104465416306736) (lf 7527046286980775231620)) (node (lf 95668988559498) (lf 7822239236948668891180) (lf 95668988559498) (lf 95668988559498)) (node (lf 6375989319) (lf 1008911876090413120) (lf 6375989319) (lf 6375989319)) (node (lf 2040053) (lf 1130525563669954602) (lf 2040053) (lf 2040053))) (node (node (lf 99516339626131) (lf 8412417942723020161048) (lf 8191291226307494019142) (lf 99516339626131)) (node (lf 132504104607889) (lf 116560312827956) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002018649834291348) (lf 9150621005030519259220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326223) (lf 16443441240) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 9150539907251877609496) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532533) (lf 125356540198966) (lf 532533) (lf 532533)) (node (lf 69825498701915) (lf 1130488177992351752) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490135) (lf 8191291192222633558024) (lf 3490135) (lf 3490135)))) (node (node (node (lf 9463472261) (lf 1026906483658555399) (lf 107762206408726) (lf 9463472261)) (node (lf 11611185285) (lf 864776898818342940) (lf 11611185285) (lf 11611185285)) (node (lf 1477229061658411016) (lf 15301640278) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 69826572574823) (lf 1130507970409906202) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 1433735) (lf 16644137080) (lf 936857586492899398) (lf 1433735)) (node (lf 96768634470540) (lf 136350985551916) (lf 96768634470540) (lf 96768634470540)) (node (lf 7583965263) (lf 1008911878103760960) (lf 7583965263) (lf 7583965263)) (node (lf 16712130743) (lf 1130534360165761072) (lf 16712130743) (lf 16712130743))) (node (node (lf 7822230220957683957892) (lf 774702705905336344) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 101716973740181) (lf 8486367063997741006900) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332287348761) (lf 123153758814294) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178789) (lf 7010429355525432049672) (lf 3178789) (lf 3178789))) (node (node (lf 14832345229) (lf 8855464059666025971736) (lf 14832345229) (lf 14832345229)) (node (lf 864796144030826654) (lf 8043699250522946633782) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123160269275294) (lf 1130525561388253192) (lf 123160269275294) (lf 123160269275294)) (node (lf 3424613) (lf 90169349013516) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1237127) (lf 819754097288069172) (lf 118757591285786) (lf 1237127)) (node (lf 12282290339) (lf 1116978477548617756) (lf 12282290339) (lf 12282290339)) (node (lf 981897982156300426) (lf 136354475212896) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 202317723713616) (lf 1130507971080994852) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940557) (lf 1008922873824018516) (lf 1071978769453793374) (lf 14026940557)) (node (lf 12819243183) (lf 954857687458938924) (lf 12819243183) (lf 12819243183)) (node (lf 1080987069898670224) (lf 981896874993303628) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007261) (lf 1130522266477199422) (lf 2007261) (lf 2007261))) (node (node (lf 1253401) (lf 9150404799263056248856) (lf 1253401) (lf 1253401)) (node (lf 105015777091735) (lf 8412670159695316156468) (lf 105015777091735) (lf 105015777091735)) (node (lf 136903762026649) (lf 1035947769519194202) (lf 136903762026649) (lf 136903762026649)) (node (lf 3309873) (lf 6272631650169745866760) (lf 3309873) (lf 3309873))) (node (node (lf 12819095703) (lf 8855211860285916020764) (lf 12819095703) (lf 12819095703)) (node (lf 13624729795) (lf 1116992771199778870) (lf 13624729795) (lf 13624729795)) (node (lf 15101272273) (lf 1103490769752735756) (lf 15101272273) (lf 15101272273)) (node (lf 3482023) (lf 828744804740546580) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 286739) (lf 3506559) (lf 107762072190996) (lf 286739)) (node (lf 1008911880251736208) (lf 7822239228152575868956) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 125908377182341) (lf 12885606464) (lf 125908377182341) (lf 125908377182341)) (node (lf 134155788370116) (lf 1130517865612050452) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 81000834017446539126980612) (lf 1008906381149601846) (lf 96768432144426) (lf 81000834017446539126980612)) (node (lf 101166211170440) (lf 7822230229749414133804) (lf 101166211170440) (lf 101166211170440)) (node (lf 936861435992506508) (lf 8412634137495366893632) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 2007219) (lf 16443031590) (lf 2007219) (lf 2007219))) (node (node (lf 7748434236364146507923) (lf 1035951068658057312) (lf 108864805060676) (lf 7748434236364146507923)) (node (lf 132503030849709) (lf 7084369478396991160372) (lf 132503030849709) (lf 132503030849709)) (node (lf 1531272257522401300) (lf 1080980466318360660) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 1130534361642156102) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 864774699795087384) (lf 14564139161) (lf 14564139161)) (node (lf 16711622839) (lf 8855473082258443518004) (lf 16711622839) (lf 16711622839)) (node (lf 15101305051) (lf 1117018060370149476) (lf 15101305051) (lf 15101305051)) (node (lf 3457357) (lf 7674728314962298044424) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597587) (lf 810733698323546119) (lf 891813891356016662) (lf 1597587)) (node (lf 55528894341157) (lf 10469851164) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436399685) (lf 131955086458956) (lf 5436399685) (lf 5436399685)) (node (lf 1108012517094375590) (lf 1130512368188047382) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 647199) (lf 15033524320) (lf 118759067680816) (lf 647199)) (node (lf 26941055131661) (lf 8486322023603420708908) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 1080969471202082880) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 138001058758704) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 9150287705672744402968) (lf 122059079008326) (lf 117108525703317)) (node (lf 3691405347) (lf 125356405981236) (lf 3691405347) (lf 3691405347)) (node (lf 52232641372183) (lf 9150666041026793046100) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 1130534363252768862) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 1026904284635775000) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 434205) (lf 136351656640566) (lf 434205) (lf 434205)) (node (lf 69825364451415) (lf 1130500272620437512) (lf 69825364451415) (lf 69825364451415)) (node (lf 3473755) (lf 122054918258696) (lf 3473755) (lf 3473755)))) (node (node (node (lf 10000375941) (lf 1116978478823964700) (lf 114359276273686) (lf 10000375941)) (node (lf 15369281669) (lf 9150503880653881835548) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 1032278) (lf 50032947060803) (lf 50032947060803)) (node (lf 110620845065368920025317422) (lf 1130517866014703642) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695919) (lf 918839882200645639) (lf 1071965575314260038) (lf 1695919)) (node (lf 3288719403) (lf 864785692227010604) (lf 3288719403) (lf 3288719403)) (node (lf 7584096337) (lf 1026926276613275712) (lf 7584096337) (lf 7584096337)) (node (lf 206716307161176) (lf 138002266783818) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 47832447000599) (lf 98966247473176) (lf 47832447000599) (lf 47832447000599)) (node (lf 1098979476296319124) (lf 864790092957876276) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 6510288981) (lf 1117018059967332438) (lf 6510288981) (lf 6510288981)) (node (lf 3211559) (lf 7969660047360073564168) (lf 3211559) (lf 3211559))) (node (node (lf 4228112411) (lf 9150666008041444212760) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 918834387998048310) (lf 106115691389105) (lf 106115691389105)) (node (lf 1585320401457315920) (lf 1130485979237498892) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457383) (lf 891813890684928012) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1677795333) (lf 954862086109429812) (lf 12349374500) (lf 1677795333)) (node (lf 15503646887) (lf 8486529180390187106332) (lf 15503646887) (lf 15503646887)) (node (lf 44535388921925) (lf 131956697071716) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175186128) (lf 1130514568150859812) (lf 16175186128) (lf 16175186128))) (node (node (lf 1450129) (lf 119855827861590) (lf 7969876249829001691198) (lf 1450129)) (node (lf 16040452267) (lf 94566456410156) (lf 16040452267) (lf 16040452267)) (node (lf 6107603027) (lf 981896877409255500) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 1130534361105285182) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 48929945329673) (lf 10201251864) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015642742935) (lf 954862085505450036) (lf 105015642742935) (lf 105015642742935)) (node (lf 1117015867454554264) (lf 1117012562812010586) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3424567) (lf 6494019600652427411464) (lf 3424567) (lf 3424567))) (node (node (lf 12953313437) (lf 98966515908636) (lf 12953313437) (lf 12953313437)) (node (lf 15235375299) (lf 981884782781349942) (lf 15235375299) (lf 15235375299)) (node (lf 7181475939) (lf 1130525561656688652) (lf 7181475939) (lf 7181475939)) (node (lf 3506547) (lf 7674521155976508391444) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 1106053) (lf 810731504870522904) (lf 7674755343157132083220) (lf 1106053)) (node (lf 2617548835) (lf 8486322014807327686684) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 126456722931776) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 16845537300) (lf 1892455) (lf 1892455))) (node (node (lf 112711552868493) (lf 12886040640) (lf 7231979454286396899370) (lf 112711552868493)) (node (lf 10994466657705893576714) (lf 8412526040109193527340) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 918839885556187200) (lf 1695823) (lf 1695823)) (node (lf 2023603) (lf 1130500274902138922) (lf 2023603) (lf 2023603))) (node (node (lf 29138736029701) (lf 126452897923174) (lf 8191291225207982391364) (lf 29138736029701)) (node (lf 12953460909) (lf 8264961099116549947444) (lf 12953460909) (lf 12953460909)) (node (lf 121510599237829) (lf 1008922871877861460) (lf 121510599237829) (lf 121510599237829)) (node (lf 3195149) (lf 16845979722) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 8412634115505134338072) (lf 50029725442067) (lf 50029725442067)) (node (lf 12416622745) (lf 1080962875072053300) (lf 12416622745) (lf 12416622745)) (node (lf 15101305045) (lf 1117019159881777254) (lf 15101305045) (lf 15101305045)) (node (lf 3391829) (lf 7674737322161552801800) (lf 3391829) (lf 3391829)))) (node (node (node (lf 872488965) (lf 10469212167) (lf 12349259798) (lf 872488965)) (node (lf 10773348927599370608674) (lf 7527136358968959959068) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5436399625) (lf 123159530176596) (lf 5436399625) (lf 5436399625)) (node (lf 1630363545429098570) (lf 16442900502) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 1187975) (lf 15436177510) (lf 12752191550) (lf 1187975)) (node (lf 26941055082509) (lf 116559775957036) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966972619) (lf 981890278997311552) (lf 14966972619) (lf 14966972619)) (node (lf 8121147447) (lf 1130512369932877872) (lf 8121147447) (lf 8121147447))) (node (node (lf 99516339626117) (lf 7084324427007554584600) (lf 122059750096976) (lf 99516339626117)) (node (lf 12148170899) (lf 136351522422836) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215052822) (lf 1026940568519524438) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3408153) (lf 6272523563778688778248) (lf 3408153) (lf 3408153))) (node (node (lf 1946378253) (lf 83571340132376) (lf 1946378253) (lf 1946378253)) (node (lf 69823216672815) (lf 864791189785149494) (lf 69823216672815) (lf 69823216672815)) (node (lf 69825364418591) (lf 1103489669972656136) (lf 69825364418591) (lf 69825364418591)) (node (lf 3342687) (lf 81373255860236) (lf 3342687) (lf 3342687)))) (node (node (node (lf 13221666949) (lf 11543863340) (lf 891813891624452122) (lf 13221666949)) (node (lf 125906229436549) (lf 8486457122796149047324) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 14630600794) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 132507192058031) (lf 16845586458) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 1035933476472012864) (lf 972891881070067792) (lf 3288473613)) (node (lf 3154468903) (lf 864785693569187884) (lf 3154468903) (lf 3154468903)) (node (lf 132505178595533) (lf 1080969471202246720) (lf 132505178595533) (lf 132505178595533)) (node (lf 136905775325369) (lf 138003608961118) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 87421443301523) (lf 8855247886883911794712) (lf 87421443301523) (lf 87421443301523)) (node (lf 1499191) (lf 8265060178308352278580) (lf 1499191) (lf 1499191)) (node (lf 66526426865689) (lf 131949851967574) (lf 66526426865689) (lf 66526426865689)) (node (lf 3162411) (lf 828744803935240200) (lf 3162411) (lf 3162411))) (node (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 8855392018564662329398) (lf 106115624272048) (lf 106115624272048)) (node (lf 123710025212113) (lf 1130494775330652172) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244399) (lf 104463000387596) (lf 3244399) (lf 3244399)))) (node (node (node (lf 106507) (lf 981883680853491723) (lf 118758262374436) (lf 106507)) (node (lf 12416508069) (lf 8855473069064303984668) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920104516) (lf 131956831289446) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 16174940336) (lf 16845668388) (lf 16174940336) (lf 16174940336))) (node (node (lf 1543675923) (lf 126450683002891) (lf 8191246185913173721150) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 8486529189186280128556) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14698586323) (lf 1026932872340865100) (lf 14698586323) (lf 14698586323)) (node (lf 3195139) (lf 1103500669115629636) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462613) (lf 126454038577176) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651925158) (lf 1116991671688151092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 1026943868799320160) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 909828288926007304) (lf 3547567) (lf 3547567))) (node (node (lf 15101075615) (lf 810733700605444124) (lf 15101075615) (lf 15101075615)) (node (lf 6778560579) (lf 8486529194683838267446) (lf 6778560579) (lf 6778560579)) (node (lf 7181459491) (lf 1130485979774369812) (lf 7181459491) (lf 7181459491)) (node (lf 3424633) (lf 855785094202769428) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1597573) (lf 10201686040) (lf 122055723565076) (lf 1597573)) (node (lf 11476967587) (lf 105563585773596) (lf 11476967587) (lf 11476967587)) (node (lf 6912925767) (lf 12885934144) (lf 6912925767) (lf 6912925767)) (node (lf 13208400238163494748198) (lf 1130494776001740822) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 6346382602072256233604) (lf 13691347020) (lf 118758665027626) (lf 6346382602072256233604)) (node (lf 783720904639398026) (lf 9150395803058917769260) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449747535) (lf 8855392024062220468288) (lf 7449747535) (lf 7449747535)) (node (lf 1859795) (lf 1130512369530224682) (lf 1859795) (lf 1859795))) (node (node (lf 83418980732527781374738436) (lf 6641530511643681980440) (lf 122058944790596) (lf 83418980732527781374738436)) (node (lf 132503030833297) (lf 8855256909476329340980) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406084) (lf 8855464092651374805076) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211535) (lf 16443375696) (lf 3211535) (lf 3211535))) (node (node (lf 10404368998033136959498) (lf 8412670144302153367576) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 16711688377) (lf 116560447045686) (lf 16711688377) (lf 16711688377)) (node (lf 14832803997) (lf 1130480481410842632) (lf 14832803997) (lf 14832803997)) (node (lf 3539285) (lf 7674755336560062316552) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1409392645) (lf 954848888546885643) (lf 8191210135125922136086) (lf 1409392645)) (node (lf 99517413499043) (lf 8486367050803601473564) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973254153) (lf 136353669906516) (lf 5973254153) (lf 5973254153)) (node (lf 1957999) (lf 1130494776270176282) (lf 1957999) (lf 1957999))) (node (node (lf 1302667) (lf 1138794) (lf 972885284000301124) (lf 1302667)) (node (lf 95119232770189) (lf 125355869110316) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 8486511185782886891584) (lf 16040845519) (lf 16040845519)) (node (lf 7986798679) (lf 1130522265537675312) (lf 7986798679) (lf 7986798679))) (node (node (lf 6641530511650192507012) (lf 8043555118842196099096) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1482805) (lf 864790090273521716) (lf 1482805) (lf 1482805)) (node (lf 66526426882133) (lf 119855223881814) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 7674476113383164837896) (lf 3195163) (lf 3195163))) (node (node (lf 86322065875085) (lf 981868288764755992) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691372703) (lf 864791191127326774) (lf 106115691372703) (lf 106115691372703)) (node (lf 123160269373646) (lf 1130514566271811592) (lf 123160269373646) (lf 123160269373646)) (node (lf 3490145) (lf 828744804203675660) (lf 3490145) (lf 3490145)))) (node (node (node (lf 188423) (lf 1035922481624170540) (lf 107762474844186) (lf 188423)) (node (lf 10846928735012479320070) (lf 1026906483659030556) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 120410416455883) (lf 125359358771296) (lf 120410416455883) (lf 120410416455883)) (node (lf 1080995317645164718) (lf 1130496975964553252) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5436219409) (lf 112159515033676) (lf 999917876880851032) (lf 5436219409)) (node (lf 7449468967) (lf 918828890439909420) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 8486457149184428113996) (lf 132506252353681) (lf 132506252353681)) (node (lf 1121531563521802424) (lf 1130511271360757822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 711652314142883974) (lf 7084369463003828371480) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11437512784544503578646) (lf 9150503893848021368884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8120901657) (lf 8855446081551400173658) (lf 8120901657) (lf 8120901657)) (node (lf 3309867) (lf 82472499068936) (lf 3309867) (lf 3309867))) (node (node (lf 1826975) (lf 774704903586414620) (lf 1826975) (lf 1826975)) (node (lf 13356277955) (lf 1026920777310191670) (lf 13356277955) (lf 13356277955)) (node (lf 15101321425) (lf 1130500272888872972) (lf 15101321425) (lf 15101321425)) (node (lf 3375473) (lf 7969885229540465754124) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1155211) (lf 1116991672963498036) (lf 7231979452087373643814) (lf 1155211)) (node (lf 12416508041) (lf 85770363551772) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082885) (lf 16643981418) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 138001058676774) (lf 811091) (lf 811091))) (node (node (lf 10403094675) (lf 1008926172627337306) (lf 7969930293024530235454) (lf 10403094675)) (node (lf 62126769446957) (lf 8855473077860397006892) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698569875) (lf 1035940071595622476) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 16845930564) (lf 3260675) (lf 3260675))) (node (node (lf 10268876937) (lf 10201579544) (lf 10268876937) (lf 10268876937)) (node (lf 9076653868811560468630) (lf 8412724202890844700724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1558297154224275482) (lf 9150666047623862812768) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408201) (lf 12349145096) (lf 3408201) (lf 3408201))) (node (node (lf 12953297041) (lf 8486313007608072929308) (lf 12953297041) (lf 12953297041)) (node (lf 6778691653) (lf 1035927976967716918) (lf 6778691653) (lf 6778691653)) (node (lf 15504007363) (lf 1130500273425743892) (lf 15504007363) (lf 15504007363)) (node (lf 3187075) (lf 999900282278887444) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 286725) (lf 3408255) (lf 7453367392674450538516) (lf 286725)) (node (lf 864778000343957648) (lf 100066027552796) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 125908377247941) (lf 1116992771602710582) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 1103490770289606676) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 42334217805837) (lf 954863185621057590) (lf 8191327237512327004198) (lf 42334217805837)) (node (lf 828759099600830600) (lf 98967589650476) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724033677) (lf 7822338327135587500096) (lf 114912724033677) (lf 114912724033677)) (node (lf 2056437) (lf 1130517866820010022) (lf 2056437) (lf 2056437))) (node (node (lf 14161207443) (lf 1117012563684425818) (lf 122058542137406) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 1080958477025542188) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1531272257522515988) (lf 1026937269984608340) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3514795) (lf 1130525565549002822) (lf 3514795) (lf 3514795))) (node (node (lf 119309428007061) (lf 864774698452910104) (lf 119309428007061) (lf 119309428007061)) (node (lf 106115288719513) (lf 8486529193584326639668) (lf 106115288719513) (lf 106115288719513)) (node (lf 9224371956933029609626) (lf 1035953267077333092) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3342667) (lf 8191210127429340741640) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1335435) (lf 981868287690473483) (lf 828759098526138390) (lf 1335435)) (node (lf 1351717) (lf 123155772080156) (lf 1351717) (lf 1351717)) (node (lf 126457193447558) (lf 125358016593996) (lf 126457193447558) (lf 126457193447558)) (node (lf 1108016365720846534) (lf 1130507970141470742) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 253969) (lf 14630838362) (lf 7969876242132420296752) (lf 253969)) (node (lf 1417261) (lf 819749695953223724) (lf 1417261) (lf 1417261)) (node (lf 7449731143) (lf 1026926274868330560) (lf 7449731143) (lf 7449731143)) (node (lf 2007269) (lf 16443064362) (lf 2007269) (lf 2007269))) (node (node (lf 117108525670547) (lf 8486204919017992585240) (lf 114362497499206) (lf 117108525670547)) (node (lf 8855301943827497320592) (lf 12080300084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775721031) (lf 1035944470984310868) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195157) (lf 16846094424) (lf 3195157) (lf 3195157))) (node (node (lf 8043492070650799079562) (lf 954846692342661144) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 532525) (lf 126456051843126) (lf 532525) (lf 532525)) (node (lf 69825498701911) (lf 1130493675550572552) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178841) (lf 114358336749576) (lf 3178841) (lf 3178841)))) (node (node (node (lf 10000343173) (lf 1026906483658555403) (lf 7969885235038023893014) (lf 10000343173)) (node (lf 15369347237) (lf 918820091662532636) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 15435874390) (lf 1663051) (lf 1663051)) (node (lf 69826438324327) (lf 1130511268944838682) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695879) (lf 1106046) (lf 972886383511928902) (lf 1695879)) (node (lf 95119165653132) (lf 11543756844) (lf 95119165653132) (lf 95119165653132)) (node (lf 6510223437) (lf 8486529200181396406336) (lf 6510223437) (lf 6510223437)) (node (lf 16577781943) (lf 138001461477438) (lf 16577781943) (lf 16577781943))) (node (node (lf 7822230220957885309060) (lf 9150359763266782461976) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 99517816152213) (lf 864790091615698996) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901719) (lf 1035953265466703958) (lf 8120901719) (lf 8120901719)) (node (lf 3195173) (lf 7231790284410349322248) (lf 3195173) (lf 3195173))) (node (node (lf 990878240020267148) (lf 1035911484293300248) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 105015575691422) (lf 8486421108292781178934) (lf 105015575691422) (lf 105015575691422)) (node (lf 122610177917086) (lf 16442785800) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457381) (lf 93467883945996) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1368199) (lf 12080021515) (lf 93469494558756) (lf 1368199)) (node (lf 15503515811) (lf 8412724189696705167388) (lf 15503515811) (lf 15503515811)) (node (lf 981896882577490058) (lf 15033417824) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 202317723713584) (lf 1103489671851704356) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1187977) (lf 1035944471588290644) (lf 15973417070) (lf 1187977)) (node (lf 16040468655) (lf 1026915279752052780) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898653840) (lf 1026932871938097228) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 16779215068) (lf 1130525565012131902) (lf 16779215068) (lf 16779215068))) (node (node (lf 13745439023113) (lf 105563317338136) (lf 13745439023113) (lf 13745439023113)) (node (lf 135802505339063) (lf 8486457135990288580660) (lf 135802505339063) (lf 135802505339063)) (node (lf 136904298930329) (lf 1080983764853407834) (lf 136904298930329) (lf 136904298930329)) (node (lf 3391797) (lf 6493992579054663139336) (lf 3391797) (lf 3391797))) (node (node (lf 14966579351) (lf 9150359765465805717532) (lf 14966579351) (lf 14966579351)) (node (lf 14161600707) (lf 100064014549046) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976714764496) (lf 1130512367516958732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3506545) (lf 7010438369321756573716) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 548883) (lf 83571943604235) (lf 7674737328758622568468) (lf 548883)) (node (lf 1008911880251703440) (lf 819740899860201500) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1026937276964839618) (lf 119859653066816) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 134155788370084) (lf 1130522263658627092) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 81000834017453136196747268) (lf 1035927978913873974) (lf 891813892698193962) (lf 81000834017453136196747268)) (node (lf 101166882275464) (lf 810742496698466348) (lf 101166882275464) (lf 101166882275464)) (node (lf 990906280989769868) (lf 8486421113790339317824) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 2056439) (lf 16845684774) (lf 2056439) (lf 2056439))) (node (node (lf 1220629) (lf 1117015861950873696) (lf 7969903274725300846660) (lf 1220629)) (node (lf 12953460911) (lf 7527091336166825705524) (lf 12953460911) (lf 12953460911)) (node (lf 119311307530437) (lf 1117009263874195540) (lf 119311307530437) (lf 119311307530437)) (node (lf 3227913) (lf 1130517869235929162) (lf 3227913) (lf 3227913))) (node (node (lf 119309428007049) (lf 7822338305145354944536) (lf 119309428007049) (lf 119309428007049)) (node (lf 12953526453) (lf 1035926878798266420) (lf 12953526453) (lf 12953526453)) (node (lf 14832853205) (lf 1117019159479009382) (lf 14832853205) (lf 14832853205)) (node (lf 3490125) (lf 7969876220142187741192) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1597603) (lf 810733703893778460) (lf 936849887629803542) (lf 1597603)) (node (lf 55528357404677) (lf 131951865233436) (lf 55528357404677) (lf 55528357404677)) (node (lf 5973270597) (lf 136353133035596) (lf 5973270597) (lf 5973270597)) (node (lf 1108016365720617126) (lf 1130514567211335702) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 647215) (lf 15301640203) (lf 891817192172601406) (lf 647215)) (node (lf 3020251173) (lf 819749698637578284) (lf 3020251173) (lf 3020251173)) (node (lf 14966989007) (lf 1116998268757917760) (lf 14966989007) (lf 14966989007)) (node (lf 8523817079) (lf 1130507971886301232) (lf 8523817079) (lf 8523817079))) (node (node (lf 99516071190661) (lf 702645113209454616) (lf 114362765934666) (lf 99516071190661)) (node (lf 3691405331) (lf 126455917625396) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 1080980467258097748) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3277079) (lf 16443621486) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 83569997955096) (lf 1286173) (lf 1286173)) (node (lf 368669) (lf 12214845494) (lf 368669) (lf 368669)) (node (lf 69825364451407) (lf 134702523547656) (lf 69825364451407) (lf 69825364451407)) (node (lf 3490139) (lf 7231790286609372577804) (lf 3490139) (lf 3490139)))) (node (node (node (lf 11074117765) (lf 810742500255236140) (lf 8191327228716233981974) (lf 11074117765)) (node (lf 99517413499013) (lf 954848888681562140) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829979623499) (lf 123159932829786) (lf 58829979623499) (lf 58829979623499)) (node (lf 110621361578709332299202606) (lf 1130522264061280282) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 7600842271574581133446) (lf 105562176667712) (lf 936859785516154954) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 8265006130714777223212) (lf 3288719399) (lf 3288719399)) (node (lf 6510223377) (lf 1035933474525855808) (lf 6510223377) (lf 6510223377)) (node (lf 25233924214) (lf 138002669437008) (lf 25233924214) (lf 25233924214))) (node (node (lf 84022336846697872777953286) (lf 7822230218754297856024) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9002839869819446395028) (lf 7822338320538517733428) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 66526963769429) (lf 125352782102614) (lf 66526963769429) (lf 66526963769429)) (node (lf 3227943) (lf 8191020976244990836744) (lf 3227943) (lf 3227943))) (node (node (lf 6375596059) (lf 1116976278928293912) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 954863182332723254) (lf 12953575609) (lf 12953575609)) (node (lf 193520556818520) (lf 1130488178260787212) (lf 193520556818520) (lf 193520556818520)) (node (lf 3391851) (lf 972878683977744396) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1677860873) (lf 954862082686615563) (lf 7231979450987862016036) (lf 1677860873)) (node (lf 127005875364007) (lf 1026906484061798428) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388921869) (lf 136354743648356) (lf 44535388921869) (lf 44535388921869)) (node (lf 16175186096) (lf 1130517866685792292) (lf 16175186096) (lf 16175186096))) (node (node (lf 1712273) (lf 123154362794070) (lf 107764890763326) (lf 1712273)) (node (lf 12819226791) (lf 981879285223211052) (lf 12819226791) (lf 12819226791)) (node (lf 6107619411) (lf 8486511192379956658252) (lf 6107619411) (lf 6107619411)) (node (lf 1720444884563509310) (lf 1103490773510832196) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1261056275853262868) (lf 119856968712216) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 135802505322663) (lf 1008905279020646452) (lf 135802505322663) (lf 135802505322663)) (node (lf 136354006204568) (lf 8486529217773582450784) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211583) (lf 855785093397463048) (lf 3211583) (lf 3211583))) (node (node (lf 15100797085) (lf 7084360458003596869660) (lf 15100797085) (lf 15100797085)) (node (lf 8338874188302428700867) (lf 1008906379203444790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6778806339) (lf 16442818572) (lf 6778806339) (lf 6778806339)) (node (lf 3252619) (lf 6272631656766815633428) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 10200743943) (lf 7969930269934786052116) (lf 1138821)) (node (lf 2885984291) (lf 819740901202378780) (lf 2885984291) (lf 2885984291)) (node (lf 8412670172895966150788) (lf 12885770304) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 61029808136231) (lf 1130534358286712852) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 95118293049477) (lf 13690830855) (lf 7969849217236121141290) (lf 95118293049477)) (node (lf 90068884478223274941366282) (lf 8486313016404165951532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 954868679890862144) (lf 5436465227) (lf 5436465227)) (node (lf 2056419) (lf 138001058709546) (lf 2056419) (lf 2056419))) (node (node (lf 46732801155093) (lf 131948912394247) (lf 114362363281476) (lf 46732801155093)) (node (lf 11879686289) (lf 8412535051706494795828) (lf 11879686289) (lf 11879686289)) (node (lf 121510599237781) (lf 8855446078252865290324) (lf 121510599237781) (lf 121510599237781)) (node (lf 3244301) (lf 1130534361910591562) (lf 3244301) (lf 3244301))) (node (node (lf 10404098780955983101962) (lf 8855355973274968883224) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622837) (lf 1116991672091082804) (lf 16711622837) (lf 16711622837)) (node (lf 15101305037) (lf 1117024657037197418) (lf 15101305037) (lf 15101305037)) (node (lf 3424597) (lf 7969885227341442498568) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1409359877) (lf 10469212171) (lf 1071957876451164182) (lf 1409359877)) (node (lf 11611185315) (lf 7822284264148849655836) (lf 11611185315) (lf 11611185315)) (node (lf 5973270537) (lf 125358553464916) (lf 5973270537) (lf 5973270537)) (node (lf 1630363545429098538) (lf 16845553686) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 1302673) (lf 868359) (lf 1071961177267748926) (lf 1302673)) (node (lf 3288702989) (lf 11543429164) (lf 3288702989) (lf 3288702989)) (node (lf 16040714443) (lf 8855419045659984740416) (lf 16040714443) (lf 16040714443)) (node (lf 8523800679) (lf 1130514568956166192) (lf 8523800679) (lf 8523800679))) (node (node (lf 117108525670533) (lf 7527046284777389129752) (lf 122060286967896) (lf 117108525670533)) (node (lf 12282388643) (lf 12080627764) (lf 12282388643) (lf 12282388643)) (node (lf 1777753) (lf 119853881704534) (lf 1777753) (lf 1777753)) (node (lf 3424537) (lf 6493884492663606050824) (lf 3424537) (lf 3424537))) (node (node (lf 10537361557) (lf 8265123213309972791320) (lf 10537361557) (lf 10537361557)) (node (lf 11732417495893667069982) (lf 8265006136212335362102) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 105784551419033653416149022) (lf 1130511267736879112) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3375457) (lf 6051207673089068548108) (lf 3375457) (lf 3375457)))) (node (node (node (lf 13221798021) (lf 864785690750451719) (lf 936849887898239002) (lf 13221798021)) (node (lf 8412526040113556504708) (lf 8855392004271011168284) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 131956025983066) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 131957436235982) (lf 1130534358689366042) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957261) (lf 112159246434380) (lf 999913478834339920) (lf 5435957261)) (node (lf 4228243499) (lf 8855301941074556616748) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353743) (lf 105561572851776) (lf 132506252353743) (lf 132506252353743)) (node (lf 136905708437720) (lf 2007224) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 100615582834835) (lf 9150395792063801491480) (lf 100615582834835) (lf 100615582834835)) (node (lf 30239992635415) (lf 8412634130898297126964) (lf 30239992635415) (lf 30239992635415)) (node (lf 8120967257) (lf 136347898544214) (lf 8120967257) (lf 8120967257)) (node (lf 3195179) (lf 7010438362724686807048) (lf 3195179) (lf 3195179))) (node (node (lf 1302683) (lf 7084324429206577840156) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 9150539923744552026166) (lf 1597507) (lf 1597507)) (node (lf 15101321437) (lf 1103475376589717516) (lf 15101321437) (lf 15101321437)) (node (lf 3285391) (lf 7674728317161321299980) (lf 3285391) (lf 3285391)))) (node (node (node (lf 221195) (lf 1008905281637974068) (lf 891813892429758502) (lf 221195)) (node (lf 11208532105) (lf 1035913684658733084) (lf 11208532105) (lf 11208532105)) (node (lf 1495239061920104460) (lf 136354877866086) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 1130534359360454692) (lf 974947) (lf 974947))) (node (node (lf 1812111379) (lf 136348502523990) (lf 108864402407486) (lf 1812111379)) (node (lf 1450033) (lf 1026915280154820652) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 8855464088253328293964) (lf 14295916739) (lf 14295916739)) (node (lf 3219847) (lf 1130522266879852612) (lf 3219847) (lf 3219847))) (node (node (lf 10268893321) (lf 10201415704) (lf 10268893321) (lf 10268893321)) (node (lf 9076653869361651925142) (lf 98964502921268) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52232909840411) (lf 1035951066711900256) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211591) (lf 936849886690279432) (lf 3211591) (lf 3211591))) (node (node (lf 10537345169) (lf 8043591149838238384156) (lf 10537345169) (lf 10537345169)) (node (lf 55531042021443) (lf 1026920777712959542) (lf 55531042021443) (lf 55531042021443)) (node (lf 15504023779) (lf 1130488178797658132) (lf 15504023779) (lf 15504023779)) (node (lf 3449251) (lf 891813891221798932) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204359) (lf 864774700399067160) (lf 6272631657866327261206) (lf 1204359)) (node (lf 11476983971) (lf 112160655638556) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821735768159698950) (lf 116561923440716) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407143526599) (lf 1130496975025029142) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 7526974222789667537028) (lf 14227767307) (lf 891813893100847152) (lf 7526974222789667537028)) (node (lf 783720904639398026) (lf 810742499382820908) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 1859763) (lf 1130514568553513002) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657363) (lf 6715317487938654404632) (lf 130855037943876) (lf 86321931657363)) (node (lf 12953460881) (lf 819754096684089396) (lf 12953460881) (lf 12953460881)) (node (lf 9003002018649834406036) (lf 1026937271729553492) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244303) (lf 16846028880) (lf 3244303) (lf 3244303))) (node (node (lf 87421711769747) (lf 8486457120597125791768) (lf 87421711769747) (lf 87421711769747)) (node (lf 136902151184537) (lf 12214517814) (lf 136902151184537) (lf 136902151184537)) (node (lf 14832738461) (lf 1103463281693196296) (lf 14832738461) (lf 14832738461)) (node (lf 3359063) (lf 7969903241739952013320) (lf 3359063) (lf 3359063)))) (node (node (node (lf 2483134469) (lf 85770967367708) (lf 104463671476246) (lf 2483134469)) (node (lf 125905692565667) (lf 864776897476165660) (lf 125905692565667) (lf 125905692565667)) (node (lf 5973352457) (lf 14228111444) (lf 5973352457) (lf 5973352457)) (node (lf 62129856929895) (lf 1130496975293464602) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1433739) (lf 16107044875) (lf 13154844740) (lf 1433739)) (node (lf 97318390243469) (lf 126455380754476) (lf 97318390243469) (lf 97318390243469)) (node (lf 1712209) (lf 1008911876761583680) (lf 1712209) (lf 1712209)) (node (lf 7986798647) (lf 1130525564072607792) (lf 7986798647) (lf 7986798647))) (node (node (lf 7822122132367603810436) (lf 8264916047727113371672) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3557187621) (lf 8043645206227906461748) (lf 3557187621) (lf 3557187621)) (node (lf 48934106603545) (lf 1026943867054456918) (lf 48934106603545) (lf 48934106603545)) (node (lf 3244315) (lf 7969624018563054534664) (lf 3244315) (lf 3244315))) (node (node (lf 121506572230797) (lf 8855419023669752184856) (lf 121506572230797) (lf 121506572230797)) (node (lf 105565935550638) (lf 8855301946572114755638) (lf 105565935550638) (lf 105565935550638)) (node (lf 1008928926708908190) (lf 1130517864806744072) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3514795) (lf 7231799293808627335180) (lf 3514795) (lf 3514795)))) (node (node (node (lf 319495) (lf 94567328989228) (lf 108861986488346) (lf 319495)) (node (lf 10847144907794593103878) (lf 1035913683047989276) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 126458870415456) (lf 120410282221763) (lf 120410282221763)) (node (lf 131407076245678) (lf 1103478676735262756) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 9731940489) (lf 1117004867103031372) (lf 14497022040) (lf 9731940489)) (node (lf 7449600047) (lf 954857684774584364) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670284) (lf 954875278302806092) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 136905573990584) (lf 1130512370872401982) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 819738705199775878) (lf 7822239225953552613400) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11437512780695877238806) (lf 918833288486420532) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 103972048137830297584173080) (lf 9150593986731289870426) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 3178801) (lf 828747002958528520) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 8412490002516081475612) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1035927976699150390) (lf 13624713411) (lf 13624713411)) (node (lf 123709890961617) (lf 138001058463756) (lf 123709890961617) (lf 123709890961617)) (node (lf 3408241) (lf 108861046964236) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1269899) (lf 12214919222) (lf 104464745218086) (lf 1269899)) (node (lf 12416589989) (lf 9150666010240467468316) (lf 12416589989) (lf 12416589989)) (node (lf 114912724082829) (lf 1032298) (lf 114912724082829) (lf 114912724082829)) (node (lf 811059) (lf 1130507971215212582) (lf 811059) (lf 811059))) (node (node (lf 12013707411) (lf 1035947770123173978) (lf 114361960628286) (lf 12013707411)) (node (lf 62125695672337) (lf 1035922480751755308) (lf 62125695672337) (lf 62125695672337)) (node (lf 981901281160872082) (lf 9150621000632472748108) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3293443) (lf 1130534361507938372) (lf 3293443) (lf 3293443))) (node (node (lf 12416393365) (lf 7527136356769936703512) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719541) (lf 8486511179185817124916) (lf 106115288719541) (lf 106115288719541)) (node (lf 1558297154224209946) (lf 1080987064327864416) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3457353) (lf 1071957875511640072) (lf 3457353) (lf 3457353))) (node (node (lf 15100780689) (lf 810733701947621404) (lf 15100780689) (lf 15100780689)) (node (lf 55531042086981) (lf 1035927978309894198) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 134702523645972) (lf 15504007331) (lf 15504007331)) (node (lf 3219847) (lf 12349243412) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 548869) (lf 3441023) (lf 7674728321559367811092) (lf 548869)) (node (lf 1008893188419813520) (lf 7084369465202851627036) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 117111747289221) (lf 112163071557696) (lf 117111747289221) (lf 117111747289221)) (node (lf 195719848296484) (lf 1130512368053829652) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 80999653353768227677749252) (lf 954863182198259723) (lf 118758396592166) (lf 80999653353768227677749252)) (node (lf 101166882275492) (lf 7084360466799689891884) (lf 101166882275492) (lf 101166882275492)) (node (lf 121509793800333) (lf 918839882871832640) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007267) (lf 1130522264866586662) (lf 2007267) (lf 2007267))) (node (node (lf 12013756563) (lf 119855828156506) (lf 130854635290686) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 1116987274044571692) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 12544182333624451366932) (lf 1035944469373567060) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 16443293766) (lf 3383707) (lf 3383707))) (node (node (lf 12416393353) (lf 8855301930079440338968) (lf 12416393353) (lf 12416393353)) (node (lf 136902151184567) (lf 8855464075059188760628) (lf 136902151184567) (lf 136902151184567)) (node (lf 9224362949183415074970) (lf 1080989262411546724) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3391821) (lf 104462731952136) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1597579) (lf 1008889888475185176) (lf 855785094336987158) (lf 1597579)) (node (lf 55528357404707) (lf 125354795368476) (lf 55528357404707) (lf 55528357404707)) (node (lf 126457663250566) (lf 126457528238156) (lf 126457663250566) (lf 126457663250566)) (node (lf 1108016365720846502) (lf 1103489670912180246) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 385041) (lf 14630469643) (lf 7969885249331675054128) (lf 385041)) (node (lf 26941055131685) (lf 8043600165833586163756) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449862223) (lf 1035933474257289280) (lf 7449862223) (lf 7449862223)) (node (lf 2007253) (lf 16845717546) (lf 2007253) (lf 2007253))) (node (node (lf 117110136283283) (lf 702645111867277336) (lf 8191327255104513048646) (lf 117110136283283)) (node (lf 1466419) (lf 119858847760436) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 1080980466318524500) (lf 52232775720983) (lf 52232775720983)) (node (lf 3277077) (lf 1130534362850115672) (lf 3277077) (lf 3277077))) (node (node (lf 981871590655615114) (lf 981868287690981400) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 532509) (lf 12214681654) (lf 532509) (lf 532509)) (node (lf 69825498701855) (lf 1130494775062216712) (lf 69825498701855) (lf 69825498701855)) (node (lf 3391835) (lf 8191327221019652587528) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11074084997) (lf 1035913685262712860) (lf 108861718052886) (lf 11074084997)) (node (lf 12148056197) (lf 918820093004709916) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 868438) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076833839) (lf 1130512368456482842) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1433759) (lf 1032203) (lf 999907981276201030) (lf 1433759)) (node (lf 96768634421388) (lf 7527136367765052981292) (lf 96768634421388) (lf 96768634421388)) (node (lf 7583965261) (lf 1026926275271098432) (lf 7583965261) (lf 7583965261)) (node (lf 136356019617974) (lf 134703463465030) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 1237015) (lf 774702707247513624) (lf 1237015) (lf 1237015)) (node (lf 101716973625493) (lf 8855301945472603127860) (lf 101716973625493) (lf 101716973625493)) (node (lf 5973401625) (lf 125351439925334) (lf 5973401625) (lf 5973401625)) (node (lf 3227941) (lf 7305577260705321746440) (lf 3227941) (lf 3227941))) (node (node (lf 1302559) (lf 1035911485635477528) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 918834386655871030) (lf 1581121) (lf 1581121)) (node (lf 1843297) (lf 16845438984) (lf 1843297) (lf 1843297)) (node (lf 3506533) (lf 96766418878476) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1630343) (lf 12080734260) (lf 96768029491236) (lf 1630343)) (node (lf 12282355879) (lf 8486511165991677591580) (lf 12282355879) (lf 12282355879)) (node (lf 981897982089117834) (lf 126459138850916) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 202317723467824) (lf 1130511269615927332) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 11879456905) (lf 1117009264881107028) (lf 7305793463174249873470) (lf 11879456905)) (node (lf 11745452199) (lf 1080958476085805100) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 8265123241897275113548) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 16443228222) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 48929945346069) (lf 112160387203096) (lf 48929945346069) (lf 48929945346069)) (node (lf 101717107859607) (lf 8855392017465150701620) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354476007636) (lf 119855224012890) (lf 136354476007636) (lf 136354476007636)) (node (lf 3359031) (lf 7969732104954111623176) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 774704906270769180) (lf 14966841503) (lf 14966841503)) (node (lf 15235342531) (lf 8265123229802647207990) (lf 15235342531) (lf 15235342531)) (node (lf 1859683) (lf 1130514566540247052) (lf 1859683) (lf 1859683)) (node (lf 3359091) (lf 7305586274501646270484) (lf 3359091) (lf 3359091))))) (node (node (node (node (lf 548899) (lf 702645113813434392) (lf 7969885233938512265236) (lf 548899)) (node (lf 1008911880117485712) (lf 8264961085922410414108) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 954875284410613892) (lf 123158187999296) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1099004218327990436) (lf 1130525562193559572) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 95118293082253) (lf 100064014286859) (lf 972878685991010346) (lf 95118293082253)) (node (lf 101166882259080) (lf 8043591158634331406380) (lf 101166882259080) (lf 101166882259080)) (node (lf 990904631520952460) (lf 918839884214009920) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023651) (lf 1130534359494672422) (lf 2023651) (lf 2023651))) (node (node (lf 29139004497941) (lf 1117015862219309152) (lf 111063828348996) (lf 29139004497941)) (node (lf 16174686383) (lf 7822239241346715402292) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530389) (lf 116556688965716) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293449) (lf 1130525565817438282) (lf 3293449) (lf 3293449))) (node (node (lf 7969822186296669536392) (lf 918817892639277080) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288703129) (lf 98964503085108) (lf 106115288703129) (lf 106115288703129)) (node (lf 14832853197) (lf 9150666050922397696102) (lf 14832853197) (lf 14832853197)) (node (lf 3178833) (lf 8191237149027105013768) (lf 3178833) (lf 3178833)))) (node (node (node (lf 7158066364012550996100) (lf 810733698323546123) (lf 972878684648833046) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 136349911810076) (lf 55528894275589) (lf 55528894275589)) (node (lf 4765294601) (lf 13691240524) (lf 4765294601) (lf 4765294601)) (node (lf 9076870067985174806694) (lf 1130517865746268182) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 972881985465417790) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 105564659515436) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040730831) (lf 105561572687936) (lf 16040730831) (lf 16040730831)) (node (lf 8121147495) (lf 1130511270421233712) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108257235077) (lf 6641602569237720039448) (lf 118760812511306) (lf 117108257235077)) (node (lf 12282405043) (lf 12080463924) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 1117009264277127252) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3293463) (lf 16846274670) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1080947480969527320) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 7527136373262611120182) (lf 1564735) (lf 1564735)) (node (lf 69825364451359) (lf 138001058430984) (lf 69825364451359) (lf 69825364451359)) (node (lf 3277151) (lf 7453151215494289850380) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221601413) (lf 11543085063) (lf 118757322850326) (lf 13221601413)) (node (lf 125906229502117) (lf 8265096193911231774748) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 125358956118106) (lf 58829979639883) (lf 58829979639883)) (node (lf 110621361574202983892762670) (lf 1130525562596212762) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1187857) (lf 105562445103168) (lf 972888582535184458) (lf 1187857)) (node (lf 4228259887) (lf 8412580083304722071596) (lf 4228259887) (lf 4228259887)) (node (lf 7583965201) (lf 8855473088855513284672) (lf 7583965201) (lf 7583965201)) (node (lf 206716307161176) (lf 134704671424600) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 84023517438318590189256710) (lf 8412526029114077249560) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1098977826827436180) (lf 918833285802065972) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8120901717) (lf 126452293746774) (lf 8120901717) (lf 8120901717)) (node (lf 3309863) (lf 81372987424776) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 6641602571436743295004) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 8412670160794827784246) (lf 12953575601) (lf 12953575601)) (node (lf 193520556769360) (lf 1103472078054785036) (lf 193520556769360) (lf 193520556769360)) (node (lf 3441003) (lf 12349177868) (lf 3441003) (lf 3441003)))) (node (node (node (lf 9739988966106397196292) (lf 98961818288135) (lf 104464611000356) (lf 9739988966106397196292)) (node (lf 8486322024707295297670) (lf 8855464061865049227292) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 42336231399437) (lf 15301853284) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507124760752) (lf 1130525563267301412) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 14027202705) (lf 125353654517846) (lf 8781532989073698357310) (lf 14027202705)) (node (lf 16040452263) (lf 9150593961442522431532) (lf 16040452263) (lf 16040452263)) (node (lf 5839151171) (lf 9150593979034708475980) (lf 5839151171) (lf 5839151171)) (node (lf 3162371) (lf 1130512371275055172) (lf 3162371) (lf 3162371))) (node (node (lf 1261056275853262856) (lf 123155503644696) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 135801968320663) (lf 1026919677798563892) (lf 135801968320663) (lf 135801968320663)) (node (lf 136354476007576) (lf 8855464099248444571744) (lf 136354476007576) (lf 136354476007576)) (node (lf 3277119) (lf 882806691161735176) (lf 3277119) (lf 3277119))) (node (node (lf 12953313433) (lf 7527082315773431414812) (lf 12953313433) (lf 12953313433)) (node (lf 1613893) (lf 8855446061760190873654) (lf 1613893) (lf 1613893)) (node (lf 7181492323) (lf 16845471756) (lf 7181492323) (lf 7181492323)) (node (lf 3375481) (lf 6493992585651732906004) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204357) (lf 10201653272) (lf 114359142055956) (lf 1204357)) (node (lf 2886000675) (lf 8855256896282189807644) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276964839556) (lf 131954281152576) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 13208400242012121219142) (lf 1130488178931875862) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 112711552835717) (lf 13691314252) (lf 104465013653546) (lf 112711552835717)) (node (lf 10994736874783114616842) (lf 810742498040643628) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465223) (lf 8265096213702441074752) (lf 5436465223) (lf 5436465223)) (node (lf 2056403) (lf 1130507971483648042) (lf 2056403) (lf 2056403))) (node (node (lf 46732801187861) (lf 136348770959466) (lf 8191327254005001420868) (lf 46732801187861)) (node (lf 16174686381) (lf 8486322028001467220020) (lf 16174686381) (lf 16174686381)) (node (lf 119311307415701) (lf 9150593983432754987092) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 1130522267685158992) (lf 3293453) (lf 3293453))) (node (node (lf 85232590831888008332066826) (lf 954846689658306584) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136901614280857) (lf 105565330604086) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101304989) (lf 136347898544234) (lf 15101304989) (lf 15101304989)) (node (lf 3473749) (lf 8191246156226359771144) (lf 3473749) (lf 3473749)))) (node (node (node (lf 2483101701) (lf 10470121500) (lf 7305766419586253045782) (lf 2483101701)) (node (lf 12148056227) (lf 864776896133988380) (lf 12148056227) (lf 12148056227)) (node (lf 5973352517) (lf 14227947604) (lf 5973352517) (lf 5973352517)) (node (lf 1630363545428901930) (lf 1130534358420930582) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1433745) (lf 1106026) (lf 891820490707484740) (lf 1433745)) (node (lf 97318390292645) (lf 119858310889516) (lf 97318390292645) (lf 97318390292645)) (node (lf 14966972615) (lf 981890280339488832) (lf 14966972615) (lf 14966972615)) (node (lf 8523800663) (lf 1103496269726875696) (lf 8523800663) (lf 8523800663))) (node (node (lf 117110136348821) (lf 7822194189957278826520) (lf 130856380121176) (lf 117110136348821)) (node (lf 12282388627) (lf 7527136372163099492404) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348821) (lf 1080983764853276758) (lf 53332287348821) (lf 53332287348821)) (node (lf 3490073) (lf 7231754255613330292744) (lf 3490073) (lf 3490073))) (node (node (lf 10537361549) (lf 8412697165899917639704) (lf 10537361549) (lf 10537361549)) (node (lf 11732696719620923834398) (lf 8412580088802280210486) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 105785658228184424664121374) (lf 1103490769484300296) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3408225) (lf 6272568601973985820684) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1105927) (lf 864785695783780396) (lf 972878684917268506) (lf 1105927)) (node (lf 1368103) (lf 9150539909450900865052) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 136354072559706) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 131957436235950) (lf 1130494776941264932) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473609) (lf 981896878281670732) (lf 13960151120) (lf 3288473609)) (node (lf 7449468971) (lf 9150449846254446313516) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353741) (lf 1116998269160849472) (lf 132506252353741) (lf 132506252353741)) (node (lf 136905708437688) (lf 2056376) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 100615985488019) (lf 810731504266543128) (lf 100615985488019) (lf 100615985488019)) (node (lf 34638307581975) (lf 8486421107193269551156) (lf 34638307581975) (lf 34638307581975)) (node (lf 6510288921) (lf 8486511200076538052698) (lf 6510288921) (lf 6510288921)) (node (lf 3244331) (lf 7305586267904576503816) (lf 3244331) (lf 3244331))) (node (node (lf 1302679) (lf 7527046286976412385308) (lf 1302679) (lf 1302679)) (node (lf 5033730115) (lf 981884780365398070) (lf 5033730115) (lf 5033730115)) (node (lf 123710025179345) (lf 1130496974353940492) (lf 123710025179345) (lf 123710025179345)) (node (lf 3309935) (lf 7969876222341210996748) (lf 3309935) (lf 3309935)))) (node (node (node (lf 352267) (lf 1035926879402246196) (lf 972878685722574886) (lf 352267)) (node (lf 12416589991) (lf 1080949679992946716) (lf 12416589991) (lf 12416589991)) (node (lf 1495237412451287052) (lf 15436071014) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 1130496976098770982) (lf 974931) (lf 974931))) (node (node (lf 1812127763) (lf 9060728918) (lf 7969903271426765963326) (lf 1812127763)) (node (lf 35737416622125) (lf 9150611975841031946284) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 9150611993433217990732) (lf 14295916691) (lf 14295916691)) (node (lf 3227907) (lf 1130525565414785092) (lf 3227907) (lf 3227907))) (node (node (lf 12416393367) (lf 131951596797976) (lf 12416393367) (lf 12416393367)) (node (lf 9076626847213796245654) (lf 8412697181293080428596) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 50033349713947) (lf 8855473106447699329120) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227975) (lf 972878683709308936) (lf 3227975) (lf 3227975))) (node (node (lf 12953297049) (lf 8264952078723155656732) (lf 12953297049) (lf 12953297049)) (node (lf 5704884293) (lf 8855464076158700388406) (lf 5704884293) (lf 5704884293)) (node (lf 15369789635) (lf 1130494775867523092) (lf 15369789635) (lf 15369789635)) (node (lf 3473785) (lf 936849887495585812) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 1335431) (lf 954846692946640920) (lf 6493992586751244533782) (lf 1335431)) (node (lf 12013887651) (lf 116558702215196) (lf 12013887651) (lf 12013887651)) (node (lf 127007486173379) (lf 13690912844) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805726941383) (lf 1130500273559961622) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 7527046280383705464964) (lf 14228217940) (lf 972878686393663536) (lf 7527046280383705464964)) (node (lf 95669055742090) (lf 100067101294636) (lf 95669055742090) (lf 95669055742090)) (node (lf 6375989323) (lf 954868682575216704) (lf 6375989323) (lf 6375989323)) (node (lf 1728691) (lf 1130517867088445482) (lf 1728691) (lf 1728691))) (node (node (lf 99516071190675) (lf 85772107743256) (lf 7969903275824812474438) (lf 99516071190675)) (node (lf 16174817457) (lf 105565196386356) (lf 16174817457) (lf 16174817457)) (node (lf 9002984002601856041108) (lf 1035944469642133588) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260687) (lf 1130534362313244752) (lf 3260687) (lf 3260687))) (node (node (lf 120407194837147) (lf 954846691000483864) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 119858981978166) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 3408215) (lf 111059801817096) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2483200005) (lf 981870486713761803) (lf 7453367393773962166294) (lf 2483200005)) (node (lf 125906229436579) (lf 8855301932278463594524) (lf 125906229436579) (lf 125906229436579)) (node (lf 1477229061658427460) (lf 14630469718) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 69826572574827) (lf 1130500273828397082) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1695883) (lf 16644104312) (lf 1071964475802632260) (lf 1695883)) (node (lf 792728653582860428) (lf 11543593004) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465229) (lf 8855446067257749012544) (lf 5436465229) (lf 5436465229)) (node (lf 7986667575) (lf 16443113520) (lf 7986667575) (lf 7986667575))) (node (node (lf 7822230220957885309074) (lf 8412490000317058220056) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3557072917) (lf 8265006135112823734324) (lf 3557072917) (lf 3557072917)) (node (lf 6510288983) (lf 1080987063388209238) (lf 6510288983) (lf 6510288983)) (node (lf 3277083) (lf 5534689829625983565832) (lf 3277083) (lf 3277083))) (node (node (lf 10537312397) (lf 8412724187497681911832) (lf 10537312397) (lf 10537312397)) (node (lf 105565935550622) (lf 864791192469504054) (lf 105565935550622) (lf 105565935550622)) (node (lf 123160269373598) (lf 1103500665089097736) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375461) (lf 7453160222693544607756) (lf 3375461) (lf 3375461)))) (node (node (node (lf 581639) (lf 1116987274916986924) (lf 114359544709146) (lf 581639)) (node (lf 10847144912193109417990) (lf 85769021210652) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 8043708269824413548682) (lf 15033253984) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1974385) (lf 1130500274499485732) (lf 1974385) (lf 1974385))) (node (node (lf 1187981) (lf 116557292945492) (lf 1071975470918910040) (lf 1187981)) (node (lf 11879702699) (lf 8265096202707324796972) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 8855392030659290234956) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2056411) (lf 1130514569895690302) (lf 2056411) (lf 2056411))) (node (node (lf 819742003801809030) (lf 819738700836945944) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 11437512784544503480342) (lf 954862082821095476) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136904298930389) (lf 1035947768177016922) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211569) (lf 7969687068957837836296) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 8486276978811053899804) (lf 12819095707) (lf 12819095707)) (node (lf 14161584323) (lf 100062672371766) (lf 14161584323) (lf 14161584323)) (node (lf 15101305049) (lf 1130507969470382092) (lf 15101305049) (lf 15101305049)) (node (lf 3441009) (lf 118756651761676) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1400971) (lf 12214951990) (lf 7969876236634862157862) (lf 1400971)) (node (lf 11879620745) (lf 1080949680932519964) (lf 11879620745) (lf 11879620745)) (node (lf 121509793849541) (lf 136355548954736) (lf 121509793849541) (lf 121509793849541)) (node (lf 679987) (lf 1130511269750145062) (lf 679987) (lf 679987))) (node (node (lf 14161191059) (lf 1035947770391609434) (lf 8191327250706466537534) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 1080958476085968940) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1744981) (lf 1035940072937799756) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 1130514570432561222) (lf 3318163) (lf 3318163))) (node (node (lf 14563877013) (lf 7822284261949826400280) (lf 14563877013) (lf 14563877013)) (node (lf 12416639157) (lf 8855446060660679245876) (lf 12416639157) (lf 12416639157)) (node (lf 1558295504352788506) (lf 1117015861346893920) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3490121) (lf 7231979435594699227144) (lf 3490121) (lf 3490121))) (node (node (lf 15101075613) (lf 8855247889082935050268) (lf 15101075613) (lf 15101075613)) (node (lf 117111747289283) (lf 1080963973644107830) (lf 117111747289283) (lf 117111747289283)) (node (lf 1876069) (lf 138001058529300) (lf 1876069) (lf 1876069)) (node (lf 3416479) (lf 7305766418486741418004) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 286727) (lf 3473791) (lf 7969876226739257507860) (lf 286727)) (node (lf 1008911880251736216) (lf 7527091322972686172188) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 125907840311429) (lf 116561118134336) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 1130514567077117972) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 81000833945388945089052676) (lf 100064618528822) (lf 122056931524646) (lf 81000833945388945089052676)) (node (lf 96768164659336) (lf 7527082324569524437036) (lf 96768164659336) (lf 96768164659336)) (node (lf 990906280989769924) (lf 8265060184905422045248) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007251) (lf 1130525563401519142) (lf 2007251) (lf 2007251))) (node (node (lf 14161240211) (lf 119856096591962) (lf 8191246189211708604484) (lf 14161240211)) (node (lf 11879702701) (lf 100067638165556) (lf 11879702701) (lf 11879702701)) (node (lf 1531270608053633044) (lf 116555346788436) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 16845946950) (lf 3178761) (lf 3178761))) (node (node (lf 14563877001) (lf 9150449835259330035736) (lf 14563877001) (lf 14563877001)) (node (lf 12416639129) (lf 1026919679543509044) (lf 12416639129) (lf 12416639129)) (node (lf 9224371956382669815962) (lf 9150666049822886068324) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440973) (lf 7453367386077380771848) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1335443) (lf 1116976279532273688) (lf 882806692101259286) (lf 1335443)) (node (lf 55528894275619) (lf 126454307012636) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 13691076684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071983720075411622) (lf 1130511268676403222) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 385055) (lf 14630871130) (lf 108863462883376) (lf 385055)) (node (lf 3288703019) (lf 8412535047308448284716) (lf 3288703019) (lf 3288703019)) (node (lf 14027448523) (lf 105560230510656) (lf 14027448523) (lf 14027448523)) (node (lf 2007221) (lf 1130534359763107882) (lf 2007221) (lf 2007221))) (node (node (lf 99516339658901) (lf 8855139800492854706200) (lf 118760544075846) (lf 99516339658901)) (node (lf 3691421747) (lf 123157382692916) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 116556689129556) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162391) (lf 16846143582) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 1008889885857857560) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 434221) (lf 131953610063926) (lf 434221) (lf 434221)) (node (lf 52232909938767) (lf 1130496974085505032) (lf 52232909938767) (lf 52232909938767)) (node (lf 3440987) (lf 118756383326216) (lf 3440987) (lf 3440987)))) (node (node (node (lf 13221568645) (lf 1116978478555529244) (lf 7674755344256643710998) (lf 13221568645)) (node (lf 15369412773) (lf 8855355975473992138780) (lf 15369412773) (lf 15369412773)) (node (lf 58829174317131) (lf 16643981398) (lf 58829174317131) (lf 58829174317131)) (node (lf 69826438324303) (lf 1130514567479771162) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1695903) (lf 1138814) (lf 13289062470) (lf 1695903)) (node (lf 1433647) (lf 7822284272944942678060) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 8855464081656258527296) (lf 62128917192781) (lf 62128917192781)) (node (lf 2039929) (lf 138001998348358) (lf 2039929) (lf 2039929))) (node (node (lf 47830433718291) (lf 6715425574329711493144) (lf 47830433718291) (lf 47830433718291)) (node (lf 1098979476296319140) (lf 9150449850652492824628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 66526426882073) (lf 1080989262411497558) (lf 66526426882073) (lf 66526426882073)) (node (lf 3162407) (lf 7674512142180183867400) (lf 3162407) (lf 3162407))) (node (node (lf 2080595991) (lf 1116976278525526040) (lf 2080595991) (lf 2080595991)) (node (lf 4362592305) (lf 8855355989767643299894) (lf 4362592305) (lf 4362592305)) (node (lf 53332690018385) (lf 1130534357481406472) (lf 53332690018385) (lf 53332690018385)) (node (lf 3424615) (lf 882806691430170636) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1122313) (lf 864790093830291508) (lf 972878685588357156) (lf 1122313)) (node (lf 15503581351) (lf 1008892085552283676) (lf 15503581351) (lf 15503581351)) (node (lf 1679437) (lf 15301689444) (lf 1679437) (lf 1679437)) (node (lf 132507191877809) (lf 1130512369127571492) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14026940553) (lf 1117009265149542484) (lf 7674728344649111994430) (lf 14026940553)) (node (lf 12819226795) (lf 1116987273641639980) (lf 12819226795) (lf 12819226795)) (node (lf 5839167571) (lf 981896876067078220) (lf 5839167571) (lf 5839167571)) (node (lf 1720444884563640414) (lf 16845881406) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 48929945346057) (lf 116558433779736) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015642841255) (lf 9150539922645040398388) (lf 105015642841255) (lf 105015642841255)) (node (lf 123159866671256) (lf 1080983765792981082) (lf 123159866671256) (lf 123159866671256)) (node (lf 3408183) (lf 7969741112153366380552) (lf 3408183) (lf 3408183))) (node (node (lf 10671595673) (lf 6715425576528734748700) (lf 10671595673) (lf 10671595673)) (node (lf 14161633475) (lf 8486484158687564480566) (lf 14161633475) (lf 14161633475)) (node (lf 6913040483) (lf 1130517865075179532) (lf 6913040483) (lf 6913040483)) (node (lf 3391859) (lf 7453160227091591118868) (lf 3391859) (lf 3391859))))) (node (node (node (node (lf 77978150488493595035746308) (lf 702645106632753163) (lf 108861583835156) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 8412535038512355262492) (lf 1335331) (lf 1335331)) (node (lf 1026932878448541828) (lf 125357211287616) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 134155788124324) (lf 16442884116) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 112710479126669) (lf 12885426187) (lf 12349423658) (lf 112710479126669)) (node (lf 1400875) (lf 8264952087519248678956) (lf 1400875) (lf 1400875)) (node (lf 990906280989720716) (lf 8855355995265201438784) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 2023635) (lf 1103478677137915946) (lf 2023635) (lf 2023635))) (node (node (lf 46731190542357) (lf 123154631475296) (lf 7969930296323065118788) (lf 46731190542357)) (node (lf 132504104607919) (lf 819754093999734836) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 8412724220483030745172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3178765) (lf 16443326538) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 8043699234030272217112) (lf 1269787) (lf 1269787)) (node (lf 136902151184565) (lf 9150666023434607001652) (lf 136902151184565) (lf 136902151184565)) (node (lf 14832853149) (lf 1080990362862747750) (lf 14832853149) (lf 14832853149)) (node (lf 3375445) (lf 107761266884616) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1089541) (lf 819740903148535836) (lf 999900282413105174) (lf 1089541)) (node (lf 10773132750418740527108) (lf 10470015004) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5973352519) (lf 14227783764) (lf 5973352519) (lf 5973352519)) (node (lf 61030076604459) (lf 1130525562327777302) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 15435874315) (lf 999903583229689918) (lf 1187979)) (node (lf 3288703013) (lf 112161729380396) (lf 3288703013) (lf 3288703013)) (node (lf 13893198023) (lf 8412697187890150195264) (lf 13893198023) (lf 13893198023)) (node (lf 8121147479) (lf 1103490772168654896) (lf 8121147479) (lf 8121147479))) (node (node (lf 117110136316053) (lf 94568200896536) (lf 118761215164496) (lf 117110136316053)) (node (lf 12148170915) (lf 131953475846196) (lf 12148170915) (lf 12148170915)) (node (lf 103367511405016791359471638) (lf 1008926169741606998) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326231) (lf 6051162634893771505672) (lf 3326231) (lf 3326231))) (node (node (lf 1946378261) (lf 1116976278525362200) (lf 1946378261) (lf 1946378261)) (node (lf 69823350956087) (lf 7822284278442500816950) (lf 69823350956087) (lf 69823350956087)) (node (lf 69825364418639) (lf 1130507969201946632) (lf 69825364418639) (lf 69825364418639)) (node (lf 3318163) (lf 7674512144379207122956) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074183301) (lf 11543085067) (lf 130851950936086) (lf 11074183301)) (node (lf 125905692565637) (lf 8412670146501176623132) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 126458467762266) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192058063) (lf 16442933274) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1140957193) (lf 1026926277485690944) (lf 13557497930) (lf 1140957193)) (node (lf 7449485359) (lf 8486367059599694495788) (lf 7449485359) (lf 7449485359)) (node (lf 101553901350691461298487312) (lf 1035933475868033088) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 25233924184) (lf 138003206307928) (lf 25233924184) (lf 25233924184))) (node (node (lf 84023517546408279781031942) (lf 8486313005409049673752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1098979476296204436) (lf 8043699249423435006004) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5973385241) (lf 1117024657037197398) (lf 5973385241) (lf 5973385241)) (node (lf 3326247) (lf 8781316786604770230280) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 6715389547731715719196) (lf 6375596055) (lf 6375596055)) (node (lf 12953526449) (lf 8486457137089800208438) (lf 12953526449) (lf 12953526449)) (node (lf 123710025212121) (lf 1130493675819008012) (lf 123710025212121) (lf 123710025212121)) (node (lf 3457387) (lf 7231979437793722482700) (lf 3457387) (lf 3457387)))) (node (node (node (lf 684626317392527492) (lf 98965106901044) (lf 7969885242734605287460) (lf 684626317392527492)) (node (lf 11879637157) (lf 1026906485403975708) (lf 11879637157) (lf 11879637157)) (node (lf 44535388872717) (lf 15435907174) (lf 44535388872717) (lf 44535388872717)) (node (lf 132507124760752) (lf 16443015204) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1204243) (lf 126452897726550) (lf 7969885257028256448574) (lf 1204243)) (node (lf 16040583343) (lf 1008900882987483180) (lf 16040583343) (lf 16040583343)) (node (lf 5839151123) (lf 8486529206778466173004) (lf 5839151123) (lf 5839151123)) (node (lf 3187075) (lf 1130517868833275972) (lf 3187075) (lf 3187075))) (node (node (lf 10268893333) (lf 125354526933016) (lf 10268893333) (lf 10268893333)) (node (lf 7010591510958326464662) (lf 1080962874132316212) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1117015867454554264) (lf 9150612004428334268512) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3350935) (lf 891813890416492552) (lf 3350935) (lf 3350935))) (node (node (lf 15100797081) (lf 7822230220953321111580) (lf 15100797081) (lf 15100797081)) (node (lf 5704818755) (lf 1008906380545622070) (lf 5704818755) (lf 5704818755)) (node (lf 7181459523) (lf 1130534357749841932) (lf 7181459523) (lf 7181459523)) (node (lf 3408249) (lf 6494019607249497178132) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 1335429) (lf 10200743947) (lf 118757188632596) (lf 1335429)) (node (lf 11208532131) (lf 9150404801462079504412) (lf 11208532131) (lf 11208532131)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 13208400242012121219110) (lf 1130493676490096662) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 112711552966797) (lf 13690830859) (lf 8191327239711350259754) (lf 112711552966797)) (node (lf 10994736874783047434250) (lf 8855247897879028072492) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 8412670166292385923136) (lf 6376005711) (lf 6376005711)) (node (lf 2056371) (lf 1130511270018580522) (lf 2056371) (lf 2056371))) (node (node (lf 83417800140907063963435012) (lf 6346382606463792283672) (lf 118760409858116) (lf 83417800140907063963435012)) (node (lf 132504104607917) (lf 819754095341912116) (lf 132504104607917) (lf 132504104607917)) (node (lf 121510330671253) (lf 1026937270387376212) (lf 121510330671253) (lf 121510330671253)) (node (lf 3162383) (lf 1130525566220091472) (lf 3162383) (lf 3162383))) (node (node (lf 10404368998033204142090) (lf 8265096191712208519192) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 12953526425) (lf 112162400469046) (lf 12953526425) (lf 12953526425)) (node (lf 14832804045) (lf 1117024657439916144) (lf 14832804045) (lf 14832804045)) (node (lf 3490133) (lf 108860778528776) (lf 3490133) (lf 3490133)))) (node (node (node (lf 4630585349) (lf 954848891969896476) (lf 7969849206241004863510) (lf 4630585349)) (node (lf 15369281699) (lf 8412580074508629049372) (lf 15369281699) (lf 15369281699)) (node (lf 5436383241) (lf 131955623329876) (lf 5436383241) (lf 5436383241)) (node (lf 1630361895557480490) (lf 1130493676758532122) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 1695889) (lf 868363) (lf 936856486981271620) (lf 1695889)) (node (lf 97318390292621) (lf 123156845821996) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040714439) (lf 8412724209487914467392) (lf 16040714439) (lf 16040714439)) (node (lf 8523800631) (lf 1130517867491098672) (lf 8523800631) (lf 8523800631))) (node (node (lf 117110136283269) (lf 774702704563159064) (lf 117110136283269) (lf 117110136283269)) (node (lf 819754100241744018) (lf 7822284277342989189172) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 5973401685) (lf 1117012562409111638) (lf 5973401685) (lf 5973401685)) (node (lf 3522841) (lf 7453115184498247565320) (lf 3522841) (lf 3522841))) (node (node (lf 14832345243) (lf 8486484142194890063896) (lf 14832345243) (lf 14832345243)) (node (lf 106115691372719) (lf 8486367065097252634678) (lf 106115691372719) (lf 106115691372719)) (node (lf 105785658223678075989245982) (lf 1130512367248523272) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3440993) (lf 6493929530858903093260) (lf 3440993) (lf 3440993)))) (node (node (node (lf 73735) (lf 1026915282369413164) (lf 7969849208440028119066) (lf 73735)) (node (lf 56628540203047) (lf 954848891365916700) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385788735498) (lf 14630764634) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131957436039342) (lf 1103475378200330276) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957257) (lf 1035940071326973959) (lf 1071971072872398928) (lf 5435957257)) (node (lf 4228243495) (lf 864785694911365164) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579089) (lf 8265096220299510841420) (lf 132505178579089) (lf 132505178579089)) (node (lf 1121531563521802424) (lf 138004682702958) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 6715326495144419672198) (lf 100065759117336) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11437260579116744491030) (lf 8855355988668131672116) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769369) (lf 1008926170412744794) (lf 66526963769369) (lf 66526963769369)) (node (lf 3260715) (lf 8191029983444245594120) (lf 3260715) (lf 3260715))) (node (node (lf 1564831) (lf 7822194192156302082076) (lf 1564831) (lf 1564831)) (node (lf 5033746499) (lf 1008906378532274230) (lf 5033746499) (lf 5033746499)) (node (lf 15101321433) (lf 1103478675124649996) (lf 15101321433) (lf 15101321433)) (node (lf 3342703) (lf 8191237151226128269324) (lf 3342703) (lf 3342703)))) (node (node (node (lf 614411) (lf 1116991672695062580) (lf 12349390886) (lf 614411)) (node (lf 11879637129) (lf 1116978477548781596) (lf 11879637129) (lf 11879637129)) (node (lf 1495239061920055308) (lf 16107044970) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974899) (lf 1130500274633703462) (lf 974899) (lf 974899))) (node (node (lf 10134659219) (lf 8456421387) (lf 111063425695806) (lf 10134659219)) (node (lf 35737416605713) (lf 1035922479409578028) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 1026932873683042380) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 16443277380) (lf 3252619) (lf 3252619))) (node (node (lf 14563877015) (lf 136349643374616) (lf 14563877015) (lf 14563877015)) (node (lf 9076653869361651826838) (lf 981883681927544884) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1558297154224275530) (lf 1035951068054077536) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3293511) (lf 999900281473581064) (lf 3293511) (lf 3293511))) (node (node (lf 15100780697) (lf 8412526031313100505116) (lf 15100780697) (lf 15100780697)) (node (lf 6778626117) (lf 9150611981338590085174) (lf 6778626117) (lf 6778626117)) (node (lf 15369789603) (lf 1130496974890811412) (lf 15369789603) (lf 15369789603)) (node (lf 3506553) (lf 972878684514615316) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1597575) (lf 83571944112152) (lf 6494019608349008805910) (lf 1597575)) (node (lf 15235113123) (lf 10469687324) (lf 15235113123) (lf 15235113123)) (node (lf 113263053914246) (lf 119860458373196) (lf 113263053914246) (lf 113263053914246)) (node (lf 135805726941351) (lf 134702523662358) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 7527046286980976582794) (lf 704523) (lf 12349472816) (lf 7527046286980976582794)) (node (lf 94569476931722) (lf 7084369473998944649260) (lf 94569476931722) (lf 94569476931722)) (node (lf 7449731147) (lf 981890277923536960) (lf 7449731147) (lf 7449731147)) (node (lf 9224480056518695862450) (lf 1130522265135022122) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108257235091) (lf 702645110525100056) (lf 111063962566726) (lf 117108257235091)) (node (lf 16174686353) (lf 112162266251316) (lf 16174686353) (lf 16174686353)) (node (lf 9003002017000365523092) (lf 8855473099850629562452) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293455) (lf 1130525566756962392) (lf 3293455) (lf 3293455))) (node (node (lf 120407060603027) (lf 8855392002071987912728) (lf 120407060603027) (lf 120407060603027)) (node (lf 9150449853405433594008) (lf 123157516910646) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332690034775) (lf 1130485978969063432) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424599) (lf 7969930263337716285448) (lf 3424599) (lf 3424599)))) (node (node (node (lf 4630814725) (lf 1008892087498440732) (lf 7674728322658879438870) (lf 4630814725)) (node (lf 12148121765) (lf 9150449837458353291292) (lf 12148121765) (lf 12148121765)) (node (lf 1477229060987322376) (lf 15033172054) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 62129856929871) (lf 138001058578458) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1302663) (lf 16643981323) (lf 909835988728627270) (lf 1302663)) (node (lf 96768634470564) (lf 131952938975276) (lf 96768634470564) (lf 96768634470564)) (node (lf 6510223439) (lf 9150593972437638709312) (lf 6510223439) (lf 6510223439)) (node (lf 16712130791) (lf 16845766704) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822230218758660702340) (lf 8486276976612030644248) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1387137825643986964) (lf 8412580087702768582708) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 66526963769431) (lf 1117015860944044118) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293467) (lf 828743704423596040) (lf 3293467) (lf 3293467))) (node (node (lf 14832345237) (lf 9150593950447406153752) (lf 14832345237) (lf 14832345237)) (node (lf 105565935485086) (lf 918834385313693750) (lf 105565935485086) (lf 105565935485086)) (node (lf 1008928926708908190) (lf 1130522262853320712) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391845) (lf 7674521151578461880332) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1122439) (lf 94567329153068) (lf 8191327230915257237530) (lf 1122439)) (node (lf 88859811120685952352403462) (lf 1080949679992782876) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 927853687049044106) (lf 131956428636256) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 62129856716849) (lf 138001058660388) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456909) (lf 116554004594699) (lf 14899675230) (lf 11879456909)) (node (lf 11879702695) (lf 9150539918246993887276) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118928) (lf 9150539935839179931724) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 2056413) (lf 1130517868430622782) (lf 2056413) (lf 2056413))) (node (node (lf 819742003734659206) (lf 8486322012608304431128) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 8265096207105371308084) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622493337) (lf 8855473103149164445786) (lf 123709622493337) (lf 123709622493337)) (node (lf 3244337) (lf 84671522357256) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 774704904928591900) (lf 14966579355) (lf 14966579355)) (node (lf 15235326147) (lf 1080963973643943990) (lf 15235326147) (lf 15235326147)) (node (lf 15101305041) (lf 1130511268005314572) (lf 15101305041) (lf 15101305041)) (node (lf 3457393) (lf 5682272796012252938260) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1663115) (lf 918834388870463542) (lf 7969885243834116915238) (lf 1663115)) (node (lf 12416491657) (lf 1116978477951549468) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 16107159664) (lf 112713566560397) (lf 112713566560397)) (node (lf 1666396739890462770) (lf 1130512369261789222) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10403111059) (lf 119853881704455) (lf 118760007204926) (lf 10403111059)) (node (lf 11216124835161333678124) (lf 94566456573996) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 48933972254741) (lf 9150666036628746534988) (lf 48933972254741) (lf 48933972254741)) (node (lf 3449251) (lf 1130517868967493702) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 864774697110732824) (lf 101715094446217) (lf 101715094446217)) (node (lf 101717107974297) (lf 9150593965840568942644) (lf 101717107974297) (lf 101717107974297)) (node (lf 9224371956933029675210) (lf 8855473108646722584676) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162443) (lf 7305766411889671651336) (lf 3162443) (lf 3162443))) (node (node (lf 15101075609) (lf 9150395794262824747036) (lf 15101075609) (lf 15101075609)) (node (lf 125907840311491) (lf 100064014712886) (lf 125907840311491) (lf 125907840311491)) (node (lf 195719848542276) (lf 1130507970007253012) (lf 195719848542276) (lf 195719848542276)) (node (lf 3359103) (lf 7969849205141493235732) (lf 3359103) (lf 3359103)))))))
set_option maxRecDepth 524288 in
private def p36045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x499610a825aa4c70184903520580f21b74902526187ae14a420d525f804e0a8292dc1fd0b7d48ee75991951d6146260219188a3e718bc1eb857308ad2c0e03d91f290bf1b742e148599e5a0bac91d922524b6217c0e283bf07860e041b482691d520f140e280a305aa01d403186dd1bb60aa442c82fd0eb61d7437786f30ea21c44581916301d6492c06592190366129c0d58085000600e4149862f1c0d2c0e3368af915fb197c78d4af995f22c0c57e485f9e5a496c91d922523f60bac03181d724260efc1e1836904d23aa46ed83c50dba0aa400384910932129442c80cb01d608042df8f1690b3217c42d864310b12c0e3218b02800f01d415480d1000d49768ca8f02a4b748ec91291fb05d63a4c1af91e6a4b303bc07a920f1c75495e72291951c8d4956036800102950c0e18180aca4a7021417e92518e22493e3fd875ca47f129c065523ba47609c40eb923ea30f461c05652498fd61ca2921c72924831fac38d51878e3a461c0a5523f85d6037491d80792472018c79683bf0786032c1e28369245a48fc151924086071c7c18186fd8dfa1d82920c6dd24924904921924b22c612c43368e51038e38b4715924d8cbe18bc63b524ba49639340e78e14a497071c0e58e2ea4933aa49238491000e03541398dc4800f0b3c36e82fd23e21d6c003805900ba1bbc70d8e290ea24654149862f1c55491e03980751c75491606c80d51b7548fe10b804b00f21a5c34a86930d0602740de83490212094c8c283ff0c1148ee17580792472018c79686970d2a0afc91d81d7077e0f0c1e2835f06d20374065922d037a042491f8e931c423aa471f82d5038e01cc24880790d2a1a4c02c91f101b203547658dad0082129c254809d230a120c1f552439c7a071c70e52419c76071c70d523f9d5248fc72f41bd80f206f48f2523f854a3a4a229c78108a51c9e3fc8726a3d701b405691eb0e0d48f6294814ea4770bac13091e69ccb39946d1842d1ccd48e610d82a0a46f184420d523587920d7c1dd523386a20f1491552318596016c05691f10e360f1437b83bb0e960d4412c522fa3ee0f141a883baa45b06d490c522b85fa464412c52298ff21d1a912c2c1058a01f41739224a44f0b14912c2190541488e36e919508fe11ec7848efb08523c72910c4b10b85487e056921d8e721fec38c521b83ae0b841e683bea4331b7490bc07b0349477e34b868b00c2018c1ba91dea42b1bbc383806ca427075c908c3cb077d483e0ee91d6a41b03dc0ab520b829601b439387f90e0d1c8e3fd8722a3f701f48fd52098082481e0b9806ea40b11ec23052038192170a900c72d042a096437e874ca3ff200c3e5c7fd0f9547f63a680ad0dfa1c7a8f9c6dd23e547ee173829ca3f3458c79451f7842a09628fac5c31e5147ce07f81a8a3e30bf48f7c0ad23db1d6c8f5c7f90e2d47a636e80d905fa1d6c3778717015a124c24a91e0a3cf075c1e151e5809202628f1c6dd094212748f0cf09232a3c4a8efc0bf01820f0a8eec0b3016a0f0a3efc515027d1c0638087dea3b7036c03747058d561c1437451d9848e464a8ebc6dd23ab01ec0d451d3896a170a8a3c6ab228d474635586ca877b1a4c345862487770ef406283baa39f0bbc32d80c7077d47361db831d239719ac33884ad0cb547262a984c923411b5635083990da91ffe3cb86cd0e071c0c3fb47058e0a1ffa8e3c08f091d471635686c8a3871aac37547638ffa1d8a8dfc6a7237d1c1638287ed0d990e1636086a1070a1b528e0c6b9083214aa8dfc32d069146f60f283bf019217028ddc6a10da91b4e35086d2a3731aac36651b78f26140a8dac6b70dd51d964008764a36717248d8c7910ffa1ed28d7c14906b11e4e3f98792a35b041434f47358e061cd237fc6ff0ed20d628d5c52b0f371e3c190c8010f350c3e190830f019546a635e8541029214b28d3c6930d0a454a14cc2e705314696172829aa3471b9c33087ff10021f628d0c6c90b92138e3f887f30f6d136e26d80b709c5467e29b919d89ce14028cdc015005210328cbc591232d46662c99197840e08140eb83d0a2df0f848b7519580fe12bc1f08464a3271a9c1c58346a3231d1c3fc875aa31f02dc0638204a31b10bc7cb518b80ca107a8c4c05f01c605e403751878fa61caa8c2c0bd018600b28c1c065095e107a8c0c345027145de02f80eb22ed45fe07181d502e6080a27dc6690ce20b8c25c80ca81fb03f427d517d8b26122a36cc6bf0db145ee07181d502e608128bcc0e300be45de0c3806ea2eb15c48b19168a2e7164c247420d816202fc1044207841a02cc10346db8d421b6a8b8c4ab09c145be03f84af08b945b62ef86e2a2d7174437151699b7215cc6e051678d4e091c307515b80fe0f6c8ad45bd80ca0f6421045b98b7a031c2dc5165895213828b1c1d922c3176425585bea2bf017c2548420a2bb017c073806ea2b711e4253845ca2b312a420f515784a208f401651558d2a1a1c8a9c59b0dc545463658601229f1fbc3dfc7fd0f7d453634a86872297164c3715149889615f28a3c6cb0dd245163f68d3d90021ffa689d1451a2614e469e51458a7e152c68451438d621b328a0cc15074a28aa89fc4f309ea00b289ec21b05ca09b289dc59f09d615da89cc53d098644da650c5430aa632825ebc5430aa62f5a676c4c5099233b289bc4190879) (ReplayFast.packedGroup 6 0xdd41dd81d70c9a0f1406482e7251239d400380751ba202b490287171d061bbc32f875b06094a5e06c80aca52b1bcc79688590d261a2c33586251e221b748ca9291a41a4a1693d8c70a4db01fc36e82e7054200ac23280c72421496e2f0820aa48b03540689245240a3662917c0c70785334636e807f232a11846f1847b1dfd1bce92d83cb245e49b494282151e5a18bc02d80771d7e0b3c1dd835123ee1d24379875305260bdc17d866b19a148be79692850c5e4a44936849f00ee3afc1679295038a071c91782a91bda48b4728522f842a016c14987510ea61bbc379875b0e9248bc17e5295842a0a9c91852938b863a82942cea505fe2164942529185fe38ca947c753249e0c0292dc2ff1c42216417f864d0192075c345869706ea0eec94781c7039e1b7471f925b1da14a3e42c82ff0c9a0b9c05d868b0d2e0dd41dd83c503ae47749368f2d093e01dc75f82cf0dba3a4c31780071bb648b471f80f5251e458c7688573252203546d6804122ee3b3c2928d32a523085402d9231015a0a8c15287191cbe1bcc0258739013206ac0ca528f9e5a216417f864d05ce3a4c3178ebf0cda3b2c32f8c76a51b0a946e74bfd97fe2ff43208bf8a51700cc03652898dba071c0e78e391d0e496e92d9218a50b0b9c326c6970d16075c909837507850bfe42c864d05fd4a0674086131df90bfe17f926ca4e71fec38851efa3de0c02936c8591d15490606c80d11d0648146e84453a40a19b217fc45305fe1b7492091951e214906796920d8c263c1a904c35123ed0bfe42c82ff1d1545ee36e80d922c63a0a3e8d27922f50bfe79687d103c22c0c92384531d7e0a9c17f4cb19a7a1ef2489ceff244a3c5a17fc21500b618bc16782930ea21d4c37786f30eb61d248fb835107760f1417f864118f51f460f08b03248e114c7968ebf059e216436e8e751c76016c3098e99232a48944898e9b1d42127c0e58573015a1c5c38c871b0dde1bcc37b875b0e721e043a587d1196209641a883bb078a0c146abc6410c763592658c2a30dba184c74c91951d36127c004800d0422065422b84511cb206ac31d86430106359c4838dd50cda2bee07088fd809602623e8c05b093e0b3c05687190de61e0438b86ef0eb648c4180800d0c76115a229c1e116063cb475f82cf10b21b7447e9195244a114c3268e751d4238ec74d84a500ee244c02d81e1244a3a840e587d1015a47c438d83c50dee0eec3a5835104b9244e03080cd01aa03446d392091ba91f460f092251d4215cc0e5807700b62c0c15187d1015a033406a80d11b4e375493c927c8fa30a8c03b805b0e321c6c37986f70e721e043a5825d04b60d44004800d23ba0f0c0ca8451017606ac2338083013e3752326c1e100fa0b9c14e82a1078608cc1b0828488a7078447e922516063cb475f82cf10b2114c326862f11fe38e43e88e8691ff01d402d821524ca0a4c3a487fb0ea51f4679688591d7e23f40f084530c9a18bc36e86930d1615cc3128d5c8c9b01d40f092250dba465458180611c8e3a0478681cb042a129491880cd01aa03446dc92091bc916b6020806e88a701d491286dd232a2c0c16782a3054a0aa4489865f05f20bec2298e471d023c340e5805b24ca12948fe45a5a4821d2a229c6dd093e18bc22985a500b649b447f45a5893e18bc2298075241a169437b874b24ca3a2a2d2c0790dba1c6c3e880ad0c9a072c2d285ad1c6e39246ab8cb1009603840fe809888a701d46f48e6d1d0e3c5c03c804b00b6038404e926508ce120c3a48ef50de60f542294913a44a2c0c1678afb093e18bc32487d10dee1d2c4898e8724e3016c93249138cd61b744898d6324ca49b62b98e3895f70aa415282a300ea489436e919516060b3c6f28e471d0239a4786805b24ca012c25281cb0e921d2c37986f70e721c6c05680d915f63c2a912c4b510bd2bee03c86dd232a2c0c72380e10952026442f81ab1e1a072c0c980f3037a381a47ec8590d161a4c3168f2d1d7e23f43368afd18e12be631e8d6091fb23f457c88590d161a4c3168f2d240a3c443178c6e95f3078475f8f2d0dba2bec57c8499094a128c77f91631e052bee03080cd01aa03446cc817300de00540ac4af9a44a23f442c868b0d2618b475f8f2d24da19b457c82a91bce197c6384af995ee2bec31e8af8a4db49ac0f08b03059e1b748b1920d05522aea906c0751ba2372c6f4927124c923f642c926b0d161a4c31681e116063cb475f82cf0dba4a049368e751c763a646d384a301aa4a142188433085a3a7474f8e9722b63a6c0759163241a49cc750857311f948360f08b0300c21b7c0bb85e1041608141db920d03854a1e38b87f90e1d4a16942928110b249b46d38e9900f210c42168e9d1d2e0384241804d01394a1675f928110b249b46d380d51e5a3a642518e7524d60b3c9128079086210cc2168e9d1d3e3a5c070848324e60324941c5e109b949b603e82e7053a49b4912528180c23a9403e82e7053a0a84912801701b6481a93fc0d105620c0293ec07900820262539c63d14e549ee63a863d18dd49e6030920724ef1b7c0208043038548162539204a4eb127c2518efca4e707845818e3b248e01841e180cb06a212ac12e8ea124e31d2c0e5926f8dee1c6c056526d80f20784173829d07860ae41b08282a4d7016c02e8e7ea4d3096c933c20f0541)) (q (ReplayFast.packedGroup 6 0x7641bc8e7b1d0e0c0c47e85731d02465473f852917360ebc62448fd8dba4b9c1d78c568607076474392a3018a05143268e7b03a638e403981c5018e02e402b86dd25fe3a3432b865d11fa39d4150829d00560a8c2328e810ae64c0c18b8e7701aa0b3418153038dba302a47ec1d91d0e1b7447e8c19181616a460448fd818a05143268e7b05a6031c97f8e8d0cae19740ec8e87254607a447e8e7726030f3c73c48fd83a638e403981c5016602e402b80d506060a8c15482a51ba223f472a52ff83b23a1c06281450c9a39ec34b868b06f21b945d58c1903da25e40a48c48a5fb015c97e48b3818a02e410782151165107e1ec841ea5fb00d403652fb9d4e0ad473952f980ae47aa97bc2d305923aaa90ac05724294bd606380c50936127c7818f2925e7188432d52f18c5e3c320dcc031006637440dc8df4a5471b7495152ef85b63a9a732c0c70172019c36e8e69232a11941ed8e64a46f031c06280bf01721b7476e919508ca3b6c01583d30a5248dc13652ed8a523122975ce7304e23b5a905c05724aa1ebc3a682590012000c905525580ae1c343969254a5d312948f145a58b4a0972973c6dd1739485690a8716a5cb4b6c6e452e38dba12742508e2b232a38a2970ceab06aa387295cc2e12571492607a81c700ea0d540c992d124921cea96fc71f05221d663d78758856b086415a52dd84320b0296dc079056e0a7296cd28701594876056921d03254b5e1718668a5ab01f417242b580fa0ad414f52d382c637f2936d26d0e254b4607a814aa59f13ac2cf8578a59b077417083bea59701d414852c987422cb2963c2c505864b1616e82a0a5870e8460952c18eb21ebc38a52bba43638f2172c21b05ca0a8237dc759001e1ebc37d52b59c5e1b9471a52678cce195a381c7030f2d48e627185caa423200c3d2c7fd0f491fc63f987f0916b1c7c056485b9c822c0c71147919c421d465818e3e85eb1e843dd880884531ff43c841a584520bd445a81a51ca10996065865701c219c20d2c85b04ca2c0c71180591d561b740e981a9034a48b4013802901f206ac6ee8dff00e2034401c80850e221c3c3fd87f90e321d743a892110542032416382e908ca0c047748edd0cbe127c76f80ad22c6073c77152119bba01c47558e9505920a4c10a82131cf639841388ec291670a8474a42659606216c36e8265157a304c0e981a9034a48b401381fd05820a8406485bf0dba31ec6288c5d0b423c9a132c85b0d2e1a2c55e875506f20dcc132923911651d563aa8c7aa3970e041e8485b80fa01e4160885aa327016c8fb825924ce38ea738c1d7077d22d617a9210916709c415f431b879238fa17ac2290d2e1a2c63d8abd0622304c90d8e5116060bd41b992c285eb31ec34b868b04ea0de45d283af1dcd08a6114921b05e908a617a8c7b0d061a5c349831b1c8238fc13d8e370c16319c1148b2d23260df46098755875e2e9218dcc7b0d2e1a2c581875506e62e9418d92c118250c6e45a88b90dba314463d86df06160c7418d81d318ee069491680cb03fa31742d08ed1095612c42458ecb098e309a3aac6830d2609ec3058c670746304c1c58e7116590bd663d86830d2e1a4c34592111ca22c0c96282f51d561d5460983af174a0de41be8271165a3974305822918cd1d5615192b71d222c0c70e8eab258a0e045d281d3256a0d541388e7685eb4b1417a8c1307161c2e1d38b2c85eb4b145818c7b0d2e1a2c17c8c7705ea0ebc5d2837904d209948e542f585ee0bd415192b7160622dc4598e231d2a4aec15282a91cf639846ee821504fe06e414b8daf1bfe1d5495881630fd61c2c03652c5960631ec34b868b07a20dcc60992c3974a4b061d78ec2a57f0c1432e8652a4234abc90892131c7d484695781dd239a484475452bd8d6a168c37552bb84e209d473082a51d554ade03d92b6a57307741e152b7853e0a7401380c523ad39c61148e70a56b0a3c1e7922d1cb237641568e5ca567074c9164b0383b62c0a0dcc07b0dba06e2958c07b0dba00c40198ddd1bfe06e607c81b9034d4abe17792ad85c2001a8e6c1dd16061a5c34582f3000e0bbc90883c3077e47341ba41bd81ba06f28b4ce3b0c5e391a57fd1691b412bae36e8aff15d62ba456c852908963bf2955c6dd22c612e4950c6710cad4966179800705de479c950925905e6477c34b868b06ea0a2c14280e302e6011403752a98d261a2c953c6290cb54a9625680caa4b30bcc00382ef254a075c1e191cd84d2473432a523d80b23a8474c9259039e48f2952c3bb04d2473a951c4a1093a1bca1b0c1e106c20f0a907c0f9241d479605980b923c94a8695082ef24254a861798006a51b06141e580e30405396672c928d1ba94a7e36e8e9b232a3a62918c07d05ce0a7415082a3041e48c294ec3c506094a6e2d291f6a5331fac3a552959c3637dc6d3928b82c6052a944c0d501a2366272cc2b105523962936c7eb0e15490602d928a8def18bc74046f39d02465473f46ef80b202b4921814e85ff1b74944400790b23cb436e8ebf059e0bfc37992951d023864920807f232a016473f84a3000e49b473a80750dde0eec1a881d7242603242328029241e38e40e380f5015a1c6c37b8729029e4a2629485c31d0d1bbe94a88590de63a047968ebf05fe0f2c003c6dd232a39fc2518e1900b2490416786970d16) (q (ReplayFast.packedGroup 6 0x498497680ad266207640ea8e270e321fec3a98739094a4ccc6ef8e6504de3c548f282a30529479606380b301721b7c36e8099013e00640268465090d3c569758def0eea3722732c081035a4bac70987751be1377e0e2806b03a64b5492384a5261649849768057015a4cc40ea81d9266610b471387190ff61d4c06380b90dbe1b741378f15264a4ca414a82a323ca377c977848a852b074c03592d5248e0a4414a82131ce618bc7324f15818a01ac252926125aa09bc71380b301020b0c78a81f10cd20c8a78ac42d1c4e10cc2188f151dde05f428a8566a6673a9c70d87751d414cc693081d3018e02e436e932108ca4cbe21683db1c854cb62338460a657058c0a65329818e02cc05c86dd08c2026c6f285731bd14c960288049085a377a977c3db08c94bae7178e0d1bd203d40d681929c4f4984713932103a601ac96a92472616071402b92ed015a1c643fd87530e724bbc99292eb03aa07647178f0d01ea18bc0c9932787560a52992c6dd03aa4c8c3728e351e2614a42b98c3ca6471b7462b8c490ae614a4715532180d64b540e9931f834a45a4729531d9bca37bc2b9931b8c5e115a977ce2703a601ac96a92472616071402b926125da02b438e87d30f5a3a9c71d8e9b038a07540ec8e1b1d4214a437285730b6d4bb616992ee9c4f031c05c86dd08c211e47134e97885a3a5a713d261263610b477d86e503aa4bb4713531b83b210b477a530ba4c2128c25092eb83b23ca2930c4a5018e031432b8667246f10c478d51e383b2075c7714e338c5e0a5c14a80090756064a227c2d3001600340cc844f052d12962528ebe8eeb14a43728c48894b074c03592d5248e071406380c50172015c36e84a50cb6195c30886210cba19c425d91e3059a07540ec9237015a1c6c3f5877525d63c9c71992610a523c4420d83d308c94bae0e9806b25aa491c16681c500ae02b438c87fb0e72031c7228f031d3238a407a819923de15cc1548cd11df948de78384a11e4d478e0eb8ee6894b074c03592d5248e071402b8859261e478c0ec8e411dd23b8c0ea84a51c4602b407a8719246e1fec2b987390331478e985806b25aa216498791e325d6129624f84a4a5d70764035885925aa4c3c98591e303a6491c0e28057015a1c5c3fc875b25d61b947508ed104e24c6c73652eb83a601ac96a924710b24c3c0e28057015a1c743e9876d26160ed28f1c1d300d64b5492381c500ae3a9c0ec8f2923c602b438b87f90eb64bac98dc2a505f94c2e02b81d300d6216496a930f078e4c2a252c6dd094a128c0ec925ca6334654786530ba5aa491c0e281d91c823b8c0ea93071c4602b407a87190ff61ce491b8573261548de0e29307015a1c6c3f587750dba3b7491b919506a23b6c98bc5290ddd49d693a8f0909363c4a98acee303c6388a989c71701594c469028edca61f4bdc1668e94a3db47b4056406b83aa01aa986d2471c764c2610a91fca4af1b7424e84a124ad47b68f68304a60f1b7424e84a11dba465476d5305862a0a72973d2e705b20b6c73d52e79d1a0b5c774525da4ba3c32972c5731d654b8e31284248b4f1b7474a8e9b0dca15cc6b043038c264992035c1d900d6074c0e280c50172015c70a8e191c5e01cc18192e30b4e386c150802b25ce38d416c930523fa035406792e51c394c1606380bf0c22184c2108e28a5cf01ac0e98e1503b238bc05c80c7018a169c70d8e19053a4b8c1818073038a015c32d86570c224b448fe82cb062a38728fed1fd04b5169e03581d91c5e4b8c70c830303a6385403981c5018e031402b82d10b4e38d432d86570c22096c3a687af0e3e02b4968c0d501ae38743338e2c8b4f01ac0ec8e2f03a6385436e85a71c5615cc459c62f18a1169e06380b90dba46542328e2907b610b47134303818a02e410782150542386a035c6970d16051418185a711660eb41bc92e706aa4b4416b81d900d63b4475d83cf17294b9e18188b306aa051434b868b075a0de4968805701aa4c140ec807305ae1b745ce8bab25ce2e92982c2d706aa01ac968c1d31ca122ce9848ee68eef18bc74a45a7828a074c06285a703b21ddc3268e408eef03140a285a7260a0c0c06380b90d2e1a2c984837925a21ddc16582d105b24c1c9704777916603d402b930f04b61d343d7877726223b742b9930ca623031c05c86dd232a119476d83d30a52128420d530f818e031405f86110cb63ba430984251db54c3603981c50e7e4c2e1d281948fcf1ff43f3867ea5a322cc07a8073038a015c36e930b04b21d343d7871f0e5a4b440a781670a523b8476d91951dba12742b980ad17d2035c2d18edf0bc22f92985c0c7018a02e416582d105b23aac983ce951dd24c1c14e5309828a03143265307862a195a982c64d1dc5169e18181450d2e1a2c1d683790b4e4bfe0ec8f26a5cf071406380c50dba4b9c12e874d0f5e1c7c056844d0c8e3c34794919525514b9e06380c50c22190c32d8f28a32708541518290911b076472645a78eaa0d5497382d700d6169c2d48b9a8b4f074c0e280c50172015c4468be30a4a14a42d38e4b1c8a4bfc056871b0fd61d2c8c952ff8dba46540e980c70166031406a80cf01ae38f46e58e4925b617848b484e10cce394a035d2e701ea01cc0e28bab0b5616842d486ef173e07bc0358956860705140e980c50dba1a5c3458e390c9a) (ReplayFast.packedGroup 6 0x7c8c8d3370cad09961328f269df3194c32e82a723dd0a5e182919123ed099614b8265019202ec2b986dd1e22465423084791e0e10b477c533581aa033c6ec53338ae63a5c94f52b5854e0a42777c4311dbd0a5e13282ed05c60b1c06480bb0ae6072c03986dd052e4ad48ca846507b63bbc21884371dd93bbe77f842d1ddd4ad602b8f0b1d663a0406b8497042a02b48fe87170c221fe4329875b0cba0a9c180429784ca0ba40608573052d09962b981cb00e601ac02b92b504ca12b432b865b0cba199c30892ff26163b7474d8eb3077e035416483c5060a1d7c3b087eb0f5e1d2c38f9265015a3a0425092f31df94c2e36e933284cb01ac36f86dd26164cd403f8264a66b4c2c32b92b50ae63b7490d8670a6174ad499a8573039601cc0358491096e12cc77e8edd26163c2c1e192f501ae0d4407a85290dde0b2490d8eb2a66b15cc0e5807300d61b7499a8657267201fc97284651d2a007c1df830f0ce14ce60358edd1e163a6c1df80d7092e01f4172829d1d020c5c9188eb2a66b01cc03580bd092212cc76e8f0b1d360efc06b82e5053a3a0491883111d654ad62b9806b0dba4ad425686570cce4bfc7529329266701fc232801f266d4ca603584ad0cae199c97f80eb2652032c031806525514ca699c8eb2a5ff01f4150801d25fd4ad603586df0dba4ad403f84b304cb1184232801f04c94ad695a82d3266a15cc0e5807300ae4bd478580d7092e02b438d87eb0e964ccc32d861108623bf49798e8106aa085412f52b58ae6072c03986dd256a4ca403f84b3003e119299ac57300d6018499a84ad0cae199c97f93371d363acc07580cb267301e46f282c10552214299bc6dd00fe4c5423052ff80fa0a7415080cb04324bfa99ac06100d61b7c36e932905a64cd403f84b308c21194132c0cb07b6099424753358ae6072c03980571e16035c24b80ad0e361fac3a593350cb618442188efd25e6499474053358ae64cce78584b708623bf2998c16102b14ca62b981cb00e64ad49728297852e4a7a95ace9b00fa0b941508295041e4ad2992c65d06094c8e00f80caa64315cc788426581be0992985cedd05de4c2a98ac4d701954c4606e80caa6170d8476452ff81c20b12972c07d05d20a8401586dd0966119295ac0571dfa3c2c74084b701ae125c16b8d398cb61bee30891fc852f15cc03586df0dba0a5403f84b308c211941ed848f01ba10c406582e91d390a562188f0a828b12b4349868b00fa0b9417492a680d7031406381d3028a035406780d700d638f46e58e49240a499c990406b828a035c06780d500d6031c06286dd03b20a5c66886fb0eea34e414a8f0d11663ca214acd390df6051406780d7018e0a5c66881d70dba314462b92b50dca0a5295ac6fb0dba315c06280c700d6051406a80d7052e1dd40ea8e351e3a30f429285a31e4a17846254d3980d634ce96a8ea48eeb195c9798eb10cce3bfa37dc297018e051406780d719a23c442b992fe852f07640eb81d5028a035c067806b25aa1b7437d82971a7234cc6288c3d18ae3ba431786e525ca1dd47174ee99e5214a471a4d338dba3b8c7118ee91dbe37742949205052a34ca69cc6dd1d2a386c7508ea70a521b9469c42978df607640ea81d7028a035c06780d5256a4b443ba92e50ae60a5c75d4775a5d61dd46f492051e2d4bae6f792051e394b967898f0d0dca4c8a14bc06b25aa051406780d703b249840ea92b501ea1bec05281d3248e0f5c2b98f290c5e0a5c1378e6ca5a33b8c76f8ddd0ae64c4295ad2f51b92481471652619d42375474e8573240a3a6a37dc1d903aa051406b80d5018e031436e865725a21bec930866723e63aea930c6dd1e2e47ce2948c3c8df7051406a80c7018a195c0ec80cf0df6199c6ec8ebb240a4b9237dc145094b035c78d429780ae00d410986fb052d051603581d3018e031436e8145094a39148ca92f3264112960a284a503a601ac96a9247038a031c0628057256a07540eb81d924c247cc05687190ff61ce43a98781262a4bcc36e9315232a4c94993930b25d54c9e9858e34a64b4c2c70d53159c524c2e07a8198a5d7388c715844f26351c8639080aca56b051425281d300d64b5492381c5018e031402b86dd03aa075c0ec91e324c239948f980ad0e321c743fd87d30e721d4c3b692b525d6465497792f5261603d40c9530ba6163c3437283a507694c2e3179326a5eb38bc2b98e2aa5df3ca42b991e0a5d709d476352b580d60314063814525e63c1a930d26105a60b5476d92f31dd1498696a8e951d324bcc97646f58fd61bd278ad2ed1e2947ce06380c50dba47cc9748f0325ea4c628f9c65725e6199c78184971dfd478636e91e0a3c71b7476d8ee3232a15cc76e4e65a53e15cc7504145828a4cc214ac62f1db905160a2829524c201ac96a86dd03ae478c74a8ee91cca388c2948edd0c5e15cc6994f159d2a0b547744145852a4c2c93081d300d64b5492381c500ae05140f093151d2a3ba416a80ad0e321fec3c08e6523e63b72732c295018e02e436e84651bbf10b41ed8ed8852b4c2c93084a503a601ac96a9247038a015c97680ad0e321fec39c8753266207540ec8ddf052a064c999800901e603d41488df1054609bc0de8e17055a3722713c4311d39377e92386dd18ae066407a92b4852b06ac0e9806b25aa491c98581c500ae)))) (q (q (ReplayFast.packedGroup 6 0x1cc0e48057015a1c6c3f5874b0e2e1fe4383806b082e0b54740928104b60974107800306a20d54150806d1c5603046ef42d580e6015c056806b0dba0f5c16a92030fbf01f438c87fb0de21c5c3fc87410e0e01cc02b829d05420a8c00b8027041e086472a8035001e01b411780f302c20ce4219842d1bea3a143ef8e7c85ab01f402b806b0dba184c2e180c90542083c8fe419180fa01cc02b80ad04ca01ac16e82b505b20a7415082a3041e06449128efd0e321fec37887170ff21c3c03980571cce378c01a82d4832301cc02b80ad0e321fec37887170ff21c3c6e780351db23a046e883d703213b6602b8ed89b9f1c643fd86f10e2e1fe4387807300ae39a46e783d7006206460c88084a2c301ac36e9161265b474c74c516180d61b7421891611d394c86132922326414c8e9129274a64301ac36e932123a63c22990c06b0dba10cc2188f251e3a12ac2ea85bea6171c6c3f5874b0e2e1fe43838ea700fa0b9474683ad25ce01ac02b92fb05ba084497e82a104b2058400e802706a20d540ab8e34a5d70d5490552dba5a23bf474c8493028a3bfa968c4170936125474d81451e154ab616682d71ced49be174865725fe19c2934c0571cfe3a6403e82e924d1488e36e806b244548d636e92238972170a76cc61323f93ab625d865f0cda31fc74bc64318ed377e0b0815c8edb1b748ca8f03085a10c477a915b1e2d09961328f2688933a1c79486930d163c0c1dac62d0607184c63742d985ba4b6a16ad345010a11240c8c191001d0996132932105b20c0c1da82d5019e035c99c92d085ab0b64132932106060ed479682d500fe4ba40e5807300ae1b7405687170ff21c3c3b688591d56478c2188edf1d2e4b42461c2a91bbd1db613282d926420c0c1da806b05be0d843b686dd232a10c4985476d9dbe48d476543b5839601cc46182df269e01fc36e88c3019211941ed82df05a60a3c8ca92e900ae02b476c871d0e3e1b943e987af0eda1f5493783b5255a48141608ac32446192c75682f91d61488e63d863b0cd631fa756c64b05f210b475648c39186035c035807f00c6033406584a71e35230e169828f0dba4654974806b00ae02b438e87d30eda230c76c86e5076a49bc956920522b6488c1608c7f15860be4756842d1d614ab63368eb715fa31fa937c6dd232a12ec3368c7f0cbe10c47584ed9a5d20b4c02b80ad0e2e1fe438786dd232a3c24760843100fe1b749758f1d1d2f0aa42538ddfa65a4d12461d2e900ae02b438f87af0faa1b748ca806b06c2377c3728c7b118618ec3348c7e9187192c32e933a8607099499082d90606230c03f86dd019211941ed92ad1db2478a461c07f0dba032423283db232a0a3c1d682f10d161a4c31693470dca31d463d863b061a31fa181d32111860c0c06a80cf01ae4b4490d934c86070b6413288c30dba4c848ca8e9724de4ba403981cb1e5a0b5402b80ad0e361fac3a58303000e39ea937c0071db53a5e13292e900e6072c16c88c31e5a0b5402b80ad0e361fac3a586dd26424654035836124de3a5a985d21b1db549be36e919500d610c4930cedb077e0f247634e979d2e3bfa1b0c07f0dba0d8274bc2d500d6015c7418edf042a184c1e1835104bd230e132932105b2072c0398e970dca31ec34586dd232a1a4c3168c750c7631fc0359223118619b2911c4a72615230e3728c7b0d161b748ca86930c5a31d431d8c7f118601fc03586df2446118423280cb261648f61ed80df091d488e3728c7b0d161b748ca86930c5a31d431d8c7f094e19a274bce97019e035c9754e979d1a085416986dd232a01fc9748057015a1c643fd87530522377c760934705520f6c6f7847f08c5377e36e91951e1201fc03584311e3a0d8625380ed2646119216cc2651d2e0b6496a93391d290b6674b932100fe1b741b082d901920b9c2328ddf23c53b662168ed885b30d841328f2d264201ac930922325ce0b3c16c83bf1cee0f2473c52238dba01fc150802b08c6119c23284a7053a0a8c34591950d2618b497481cb00e6015c05687170ff21c3c3c6934526864b6c33693490b42488c63884cf1d06184c77f52238c8249ea1b0ce970dba4c848ca826525d2072c03980571d4e39d474a82d9244649849378360a4474c8403f86dd019211941ed933286c31ca403583c306a248f470d83611d253a5e990807f0dba488c064846507b64d0496a8e971cc94d0691180c926820b749a5534f81aa035c9a6d335240a3ada9a5c2650d161b7499091950d2618b403f846507b611849a386e5269231ec63a863b18fe1354631859f18914d263368c7b18ea18ec63f53479e1210b477d534184ca4d047535223a642099436e926124464b54732934722b63a5a9a3d2d51d4e1b9436e91950cd24cea930c07f00d6033406a80cf01ae4984150801d0196129c75b92db1bcd488e13283ad25ce1a2c36e9321232a1a4c316807f25d2072c0398057015a1c5c3fc870f24461b949a0829d05420a8c015846508c6129c2338c7b18ea18ec63f866d25b64d0c9a2c03101114d0e6f384311bc54d0637282650d161b7499091950d2618b47328e750c2631d2911c07f00e61b74753829d05420a8c015821908c639cc2339223006a02246f7533f81d6032a99ec3cf1d914cee63d86930d1631fc31d862318e94ce690d8858a66f01fc25986dd08ca) (ReplayFast.packedGroup 6 0x1b749ab42d5a5aa0b547505319852a4b540c8807300ae12e425b8d3908623b6c74c926785a602b438c87fb0e721d4c901c197033200249014d398392072c7714295a4360a522d2c5a501591dde36e807d0eee240237dc2e324cd0a567738295032201ac36e86fb0922170c69c4e7d8dba39f269cc6dd1a724ba479484a3093e4c649ac4d3989221b7495382e30cae46543338f17093a3c2a37dc6fb052a0b6c0c886dd0d261a2c25584b50972377c7798e830c5a4daa37dc1c9052a064403986dd0df634e49af81c900e6015c14a86fb1a724b9c056936926c54d5678b8ea101da4d529b4c06500e6072469c92e38d261a2c9715363a5ce064436e86930d1618b49ac936b0e321fec3a987390392064403993629a7301ac95382e30cae019433393671d063a7416b82151a711bee14a81910dba1bec973936926b612a478b93571e394da60e4807300ae02b438e87d30f5a064436e86930d16105c31693691d0e3a342dbc6e50b6e10646b0536983221b749b4936b8c26313a9b4c1c900e6015c05687190ff61d4c39c819126c74c2c10a9361a406065a37dc295095a3c6a14ac2950df601ac36e85c3096a3bb62188eda8ee71dcc3fd8780852b1bec0358eed0922125424c8493052a4782776c6fb00d61b7477685c2a6ab01f416e80caa32701fc2304eed8df612d425c92e71dda10c473f4eed80e6072402b80ad0e321fec3c087530e2e1fe438784b1096a032405e819108624c8477e8eed08aa1144317800523251bee218934f0df63b9a9a7c6dd092e124c92e46fba6aa10c40c886dd26c24b9c9ac86fb26bd3c9616e8ce981d2032a37dc6dd232a01cc0e48057015a1c643fd8781032210ec37d8ce918ae4d8c0e4807303221c643fd8739033203bc032806b264e4d3c7924ce98e3a1f4c3d687190ff61e040e4819100e633a498546fb80ca01cc0e4805707a6003437d8420a6c74c6c9b153618dba4a9c171865b00ca465430893611d1607240c8807300d6015c36e82d7015a1c643fd87811e2211442358ded114e037c0655361a6c23a2a9b3c07d053a0c64065536581d208129b0c00d039201cc02b82d723f94d56218819100e6015c36e849126aa3b8c76d81cb232a12dc76e92e71e5a02b438c87fb0e721e049b0800b03314d8698d84511d2a11ac16c8ddca6ab1244218819100e6015c36e81c926aa4b9c05687190e3a1fec3e987810f5a4d6c8ca935d26c233a498d8c5726c71b947864ce989761b7c36e93630dca16d4261845119d24a7c16c848aa6c73c34750845105b211ac6f453618862015c0c89355092201cc0e492e7015a4d6c9b0871b0fd61d2c06183d3001a108c308825aa6bb1c643fd87530e72072403991e12616113c9ae53618dba4d7e74393571d194d7638c87fb0f021ce40e48491016e02f40c8807323c21144233846908d6065c77d8def0356013404d45b78dca16da9adc19126b31b747818f0926af1b9462b53558392124406480bd00e612cc25b8efd1cfe0b5c05687170e321fe43fd870f0e721d4c3c08eed08a2001422791939d320b6414e8de305460222776c2d7016e02f4039846708d211ac7768de305b2013474c919301394d4e73a82d91ba14d466ee82d91d294d3e0bb8158a69b1b748b152a1815a490c0a6426585de4a820c8c2650dba01ac0c885c2a6931b748b18edea6671b748b1921b1dbd498636e91df80fe1192489d1df019506460c88265096a12e44898edb000e01ac064819104ca12d493089138322099425c84ab08623b7c003806b0192064413284ab08623b7c1df83c91d950ed636f808108d6122c6138c2d0c8630920c8c26500d61b740c880d7076a458c2ce89129de712ac25a8efe876b09940c880cf01ae4d2403c80d526864d04066806b0dba4ccc2df934b076a118423f85d71de54d2e03182df01954d2636e91631bcd0ed620b86dd254e458c7858f1d0c5e0ed29a1c6dd22c63ada9a0c6dd22c64cee6f382d91d394ce675382d91bdd4a9e349868b254d4cce0c88265095612921dac4170d261a2c1da8e82a5e70bb49504ef3886610b477941918dba09940359221032145ce03f86dd08ca0f6c00f846105be0d8406580df22e50646132806b0dba064424885c29c670bb497942958d261a2c171865b244a18a20c8c19105a60724132807300d6015c36e80ad0e321fec39c8753052a4ccc71991d31df94cce14a826500d61b74996d3210b854c8e02b86fa9a73015c69c5321896a12e4784429584ca01ac36e82950b85480e1d58290852b064416980730392015c05687190ff61ce43a992031c6609942558294a6134a049844e3385a607240398e32a54f0b8c953520384ca10c403586dd0b86377e25584b91e3906461328ddf0321389e36e8443253e12548b18e9c9bbf1b7403592208323099403592232646099403586dd03224b5499682d585aa0b6e035885e85ab4b542558e2683234c8416d81c904ca45840c882d504ca07240398dde9d0b01ac36e91d31cfd377e16d8057015a01ac36e92031bbd399e03e871b0fd61d2c38b87f90eb61c1c16d806b00ae3ac474282a3053e009c107821904b2399c1a8835525fa38a40b081569d0b0b6c36e83010cbe39f68b18efe9bbf01f403586dd053a0a84151820f0432474c38b87f90eb61d0416d8eb11cce00d46e7c22f07420bf216ac07d05b6)) (q (ReplayFast.packedGroup 6 0x49a636e936b1d4d357e0c88295089e051457d868b0d26105c3168e5500e6015c97380ad0e321fec3c08efb017a032425584a71abe48ee150923b0539357e753876d0c26169a57dc68b0d26105c31686dd1d0619b478e861315f2357a0a2c44f1caa0a540a2926925ee4c94773807300ae02b438c87fb0ea61ce422792031df6064436e8c57114e06640cb800903560a4415182a9054a2bec02b80ad0e361fac3a587170ff21d6c8fb9323075e4afa992c44f1caa01cc02b829524d24bdc056871b0fd61d2c38b87f90eb605149018efb03223a0c76f821523ee4c8c1a8865311fa4c92934c44f1caa0514901829527023a9272ac1c9269234e20a2c1451e360a5497b8efb032201cc02b86dd015a1c643fd87390ea649a44538199032e00240d5829105460aa41528afb9ba22bec72a52698e361fac3a587170ff21d6c256805723ee49941a886110ca6197418288fd1dcd3c6e2278f1a828b105c93481451d494a6e228846709bd49a677d844f1d063a7476f82d700fa0ba4150829d039248ee10782a326d1459617392fe8c97171405a91650cba192c30884249df70a5475f444f889e125424c8493269e488c8f04d6386aa2e72379c6dd2475113e14a86f3000e12ec14a86f30cda10c40c8806b0dba49a46b18efb25aa4dcc22792b526e1113e3798efb25aa3c540398057032210c425d82950cda49a49b981c9015a1c643fd87810ea61ce436e844e9df71bcc93484bb052a19b40c886dd26661bcc0c8843109760a543369269253601946b18437083e3bea6b1d26909760a54379866d086206446b192d51e2a4dcc0e49376a6e71b747968edb1d2a197c8ca9372a6ef01cc02b80ad0e321fec3c087530e724b5425d82950de619b421881910dba4ddc25a88b326be113a9bbc6dd1e124cce32f8c529ac749a425d82950de619b42188191253612d469c86dd032210c437984bb052a19b4934929b232a4b9c06480bd00e6015c9998f2d1dba197c6b191ef0c5e0a8c14e8e94a667064421886f309760a54336929b096a032405e933305420a7410782a326d23a3495a8e86a6d301cc02b80ad0e361fac3a5819123e209641a888fca66701cc02b80ad0e321fec3c087530e7212ec14a86f30cda10c40c886dd11664ad4227d1e11d4e113c62984c508a14ad636e865f0dca359a94dc6930d163c24316937ca4d312ec14a86f30cda064499946f3886212ec14a806b0de60bbc1e1926925e60d7c9b45269852a3984132806b05de0f0c1a8807300ae12e425b8e7f1e060b2c0e59231015a4a6c74c4e619d6212dc13246f3886212ec14a819100e6015c9bf86f325aa4bcc98784b9096e34e474c80ad0e321fec39c87530332002495a46f3897610c49bf806b0dba49a49bb843109764dfc9348295032201cc03580570de639ec93782cb1d2a02b410a871926461fec32d86530e7202ec05a865d23de0a8c15482a51bba39840258099270706ac0cb46f389760a5433886f2a70301ac93746f380e6015c25d843126fe0b3405687190ff61e0439c926903221b74329819918a6002c00484c5264611443795269832201cc02b80bd019212e425b8d391cfe3b6c16b80ad0e2e1c6c3fc87eb0eb61d2c93486110caa19748f78305054623f414e835123ee3a62934ce7f00ae4994934537f852a01cc0358eab1d62072425b926f1c663a4473b92ad042a4c8c338865295f32be46ae537d8cbe1dd29bdc4170d161a4c31686dd1d5639dc7608ebb26eb1b943098d60a6e73b743178d62a6671b747608c5118ae4c6631e8c5292033aec2948e1c8eeb1b746b38d630c86357a16aceab26be3b0214ac19100d61b74179829500c60b7c16a849126324ccc3ba92e91e5a127c8b980ed0196241c3238900a6af489473e5333a632124416f8417093612848b983610df649d28b9c6dd1e2e3c2c8b985bea633124436e84950932124c9a791e10b7e38cc8b98efc85ab4c6416a81c924364ccc69c42d5a4360b5498c829505be4b5403182f3032201ac779877526ea4d5c9b953759dbe3cb4076836126ea032a779cef324064dbc9bc935f11654de676f84a91db54dbe9018f1d09523c22985ce9d09523a62901c4ad096e3bfa16ad21b26320a5416f92d5032201cc035805705aa480c78a80ad0e321fec3c0930b26de0a5416f931905aa480c031819100d64d5e36e8c57114e1b9406580ed1e39480e37d8f1a85ab4c6414a92d500e6015c90192671e2a02b438c87fb0f024c64933829525aa064403982d50eda12ac2588ddf26c63c2a933c4b9095a3c5a901d319052a0b7c96a819100e601ac02b92671e2a02b438c87fb0f02480c985ce951dbe3cb41b093631db9480e0398057015a1c643fd87530e72064490181910dba4d5c985526780e612b476f92671d394dde2e18d38a6eb1ddc76e5373a5aa064403586dd26e3170c459c6dd1e063a84794919511663c329b7c7190ff61e0414a92d500d61b749b6c5c30edb06440398f291d421db49b18f0ca6334c6414a82df00c6064403586dd01d2229c06548d588d6235298cd21b26314da625b8ec6a6c70f5c98d535d8dba315c62585a318794c662189319039234e425a8edaa63310c414a92d52632064436e935d1d2a3b6c796919511663b729aec29525aa4c6478a807300ae02b421884bb03221b749ae8c5118ae18f43348c52a6bf) (q (ReplayFast.packedGroup 6 0x1a4c3458eb71dbe3c7499d935f18a2315c78b862f0c863c2c6279195096245cc316400d801a12b437d800b01aa01ac066933500f21b740c88eab1146032c1768e77014a128c5ce83d1032e4b82052c06b001a12b437d800b01ae03540a281910dba033499a80791146032c1768e770146029403980570d2e1a2c1a8837906e247dc1c081750eda1d32006c4a500170a5405480070152002c248844f052a01ac17783bf0786196c32b83c506a2197400681cb266e09a4055934d04ca0a5c9518e86852f015c14b42659d66127475d41cb852a002c054849104c90036177849100d605140e5800d266e3a6c24e934d1d4102a600581910dba02a4974845518a2315c32391f881530b6c0058f1b0152018c17684910cae01ac99b81910dba4ca462888a7088e032c26b8c1e8153002c248806b0dba02a498385af8b863b8a054cf1b0dba458c2d786dd03220b6c4518f1b00160a540358e8701522e74251835507a238bc0cbc39702b902a60c88e87015202ac039806b00ae1a5c345835106e247dc1c083870e9a1ebc39f819701d606ac10145af83221b7462b800b0b5e30f23b6c7af04061cfc9c1474785522ad2251c8fd26050b6e005844f00d60b6c97484550c96128c24f93570def1b7492e464b8dba47e222ac00b25d2113c36e8f1d1e2e128c24f8e7d232a3c2a16dc00b052a01ac0e582db253e12749118ea085b712849688e271d41072e248926e828b3adc74882e925fd002e14a800b028a001a006ce9d05ce00320a2c00b1df6113c14a806b05de0f0c0a282c905b61154256865b04d2002c1778295089e01ac1e18efb028a0b2416d8455095a195c32e83bf078a01cc02b934d1d0e072c8f6445586a201cc741836925e638b4901926701ea071c98b42db9df60514164806b00160bbc1e18351077e0f14227807300ae47dc3a687470f5e1fe438f875b015a0c140e5865d24ce195a0a2c06b00160bbc77d844f052a003425691651d49003603583c306a20efc1e280571d3a01f417291fb05423a0c151820f059648aa005cefb089e0a540c8807300d6015c36e8e55028a4b5498780ad0e321fec39c87530f020b6c325876d0dee3b7c7968edb232a3b743bb862f26361154005800d08ce065414981ab05460aa46ee80e1013d1bde779930f1caa01cc36e8c51114e06640cb86f7001203cc0d5829105460aa41528cd10faa4d7c31788b3244a3bf23b6c64b05b6113c72a807300ae3bec14a814525aa4c3c05687190ff61e0438b87f90e1e064436e876d1dbe3cb49b18edd00fe481425388c31bb91db632582db089e395403980571df60a540a292d5261e02b438c87fb0f021d4c39c819100d61b744538199032e002c00480f303560a4415182a9054a1bdc3b687d526be4db23eace131bde39cc02787de8edb1b740c888a718ae01cc05b84ab094e1db498e86e50132384c0278e728def1b7462b8c510cda4c6478e464b9a66051216dc44f1caa01cc02b8efb052a051496a930f015a1c643fd87530e7234cc1768063089e0a540c8807300d61b744538199032e002407981ab05220a8c15482a505b612b406580e11bd90b6e7048de71cd64bcc02780b7013105162278e551df601cc02b814525ce02b438b87190e361fe43fd87eb0e0e1ce43a9874b05b6192c0c8844f051e3bcc9738e5500e61b74628819900120a441548cd10faa1bdc74647d5889e395403981910332000407786dd1146315c035805723ee49940368351247605840ab93268c970b6c2278e5500e6015c0a292e71df60a540c8806b0dba192c76f8edb26f239ec74a8065232a4bfc76e80b5084a01f405687190ff61e0430891fd041e003414f84510546119c8f7865d09bd192e16d844f1caa01cc02b814525ce02b438f87af0faa1c743e987ad052a06440358af91d1a39fc73a8e851d0601942548e8725fe1b9432585b495f30b6c2278e5500e6015c0a292e7015a3bec14a81910dba355c6af807d15f22bec06080b5019218448b08e672476359431d91ef05461084015829ea4771b743218c509ccf1c743e987ad0e2e1fe43ad806b0dba1a5c3458e671e061b946b285b50c76171418283c511fa0de41b88175041545862128f089abf0b6c0a2844f052a064403586dd05e23a9c74c8ef300ca458445986e5120e4cfa6abc6dd1d3a19b478e8afb0c22355c3ba4afb80fa02b438b87f90eb616948fe8351041e23f414f82a305f92be603e923b1df50b6e2278e5500e6015c0a292e7015a1c643fd87530e723bec14a8191082e2bec16d868b0d2618b40c880730dba314462b88a70332065c627800901e606ac32182911c264d1c15182a900a237bc3efc0e101310b6e34581450d26105c31692e7089e395477d819100e6015c36e82db1cf63a54796807d0c2635748fe8d61041e18f42dbc29f054647ba16dc191052a113c0a28afb0d161a4c20b862d1caa01cc02b92e7015a1c743e987ad0dba2be47468e750fbe0b6c2db8e868fbf032425387df07ae3a0257cc191052a113c0a28afb0d161a4c20b862d1caa01cc02b92e7015a1c6c3f5874b0e2e1fe43ad8efb00d6357c934807d25fe02d457c865d23de0c1415188fd053e0d44107825895f31a2c34984170c5a064436e929b0c262be43ba529b83220a542278afb082e01cc02b80ad0e321fec3c086dd268e456c78983d72535) (ReplayFast.packedGroup 6 0x46542328e45005206a247dc7df032e4b9c0c8806b0dba1a5c34588fb1606111c1bc85c3189d334602b8e351d4e3a340e683552402230a627c2dd1606002c006844f15f61bdc7408e2b0dca0d545d54afb8dba01ec03581a901f203bc581800b034a015c03b849f0c5e39d46fb8e1b02c60d540a5872b0fa61c7405680cf15f348b46ea444f8016003436e807b00d606a407c80ef1606015c7538f29118601d4974872b0fa61c7422780ac91f7002c0358e450c8e019403e8f248fbf064403586dd0b860644005806b0dba1f7c03f846500520f6c8eb842d1c851f7e34581970d26105c31692e70322002c0d2806b0d2e49d421887df1606111c1bc82dd05b601d4489862f25023c3471586e511f5244e36e807b00d606a40778b030016003471a8ee91d1a0d54377844f819e113a3efc68b0d26105c316800b00d639247298e391c9a191c07686e50c2601f416e89110195111e36e84468c8f002c98f41918016069403586dd019206443ef92d50c8e4dbc985862f15f63bf42548f0a8c8f0324061819725aa0d8458186dd017a01ac0d480270c8e1a4c34584170c450d8600581a500d63924729836122d11f7e0058191120a003406480bd032e069403586dd25ce1f7c9b78913160606a401380ef01f20a84985862f15f22bee8ca83611dfd2be645184a509523bf2489ce4909523912482c0c9017a002c0d2806b0dba12ac6ef84b11c923c2c0d4862f004e0a8474e47df8d16065c34984170c5a0644064800b00d61f7c1b08f1d1c923a0c78b861316061b9471688fb8a5235323efc00b001a065c97380c9017a069403586dd0d2e1a2c3ef8b0303520de401380ef01f20a8445180cf05b6113c317922d1bc90b6e3458693082e18b4750830f05b51f7e24880c9017a002c0d28e531c72391c8b4807705b20a846e5820f019e3b620c8c0c9018602f40cb800b00d61b74349868b0862064400688fb25aa4bb43ef8b030352009c3238905232a188a482d2d5001606947528f2d0c5e3c4247dc00b08620644006819725ce23ea0c8c0c9017a002c0d2806b2642489425881910c5e3bf247dc0d70922032405e806b00ae1b743ef8b030352009c07780f90542228c2219195253e39fc7148e0500ea0d540b191869147124400581a500ae228c03a80ad0e361fac39488c30c5e3a04715876d1c0d230e02b8e351c261db474648a38922032405e805700ce02ac73a8e1b00ee0d54056924325291f7e06b8491019202f400581a500ae1b747228e53232a45a472382b505b20a7403b8e371b960a8c056803508d64a1c04447d5839a38d471587818c5e386a3b6c3552515113e9168dee861f3a9c3098e7485b73a9c73a8e1b052b1b941aa8bfa832f002c03586dd05c6072c14a81cb05c6002c03586dd05b6113c16d81970396002c03587770f021db4953830f244a4d3a3b6c2e30eda195a187c2e305b6195c32d8611032e072c252800b00d6015c34b868b254e01949129367061e00342518379160638e416b930c8f030b8c32b84170eda4a9a3bbc6df0dba01ec03c807f1b96122c46a8e468edb01ac18f934a85b7065c0e5800b0dba0b6c2188e4924ce2c0c8f98e2c85b7002c25c800d096e124405e81cb094a0b8c02b819100ea0b4c05687170ff21c1c16d46fb8a524caa323c6970d1609b413a837288ab0b5c73a419783960b8c005806b0dba065c14ace411dbe01ec0d4801b19d212dc776419783961294171800b00d61b740cb8295089f3924223c07b0352006c6744295839612940cb800b00d610c42238e331c8a01ec14a4447839612940cb800b034a1b7c36e92a7232a111c03d80791c8e122c2258898888f072c2528197254e0194171806b19d1065e00584b9001a12dc24880bd032e0b4c03a81cb00d6015c36e80ad0e2e1c6c3fc87eb0e0e1ca416d84311c92499c58181a91c5a03bc07c82e58a524cac70442db801601ac02b86dd1c8a2c0c0d48e2901f2381416ac03304cb058c036419783960b8c005806b032e4b5474e8e3b00f6099414ac0e9269509960058e3b00f612dc2188190839712b437d40a5801601ac36e8e411d2a01ec052419785c601ac0cb92a70cae01949b38ea4832f0b8c05e84b7246e0646005806b0dba39140528e988157002c03586dd1c8e3a6c052d25f035100360e681d11c5e2c0c726400b80d6002c06680d501ae003405293351d6e01e400380a985de12b49098912814b486c006c00b01ae03540c8800d014a4d0c16a8eba814b3b9c03581910016035406780d7001a029405582df06c202a406686dd18a2229c9a584ab032e4d7c9784197801a3cb20a2ce7b1e5a1b74349868b0c5a3b6c3098d5c81571b74035800b019a064445388a301ae003406a80cf014a02ac065830706162ad41d18c0a81571b7462b8c510d261a2c254862d189e190c79640a980d6064400580d5019e035c00680a50dba02a499a93431d563b0474880791d760b94372937b120a3ac4254842500160354054800d266a01e474882e5077902a600580cf26a234cc00580cf26a6035c9a0800d267201ac0c880cd0dba1a4c34580a901564d6403293550dca359448380cb061a359c31d86251ac102ae36e86930d16105c309862d11f635843729354815301ac0c8800b01aa033c06b800d014a1b74349868b095218b49ad86131ac21b9479340a58dba))))) (q (q (q (ReplayFast.packedGroup 6 0x6e473d92d51d2a11843178f2d04ba4be40e78ee304cb12e48b192f284bb124424d8e331db506e603b800b0006216c72086dd00f601ac0d480f91bfe058c90c81ab032223ec95892410e121fec38881b9039e3b8c9a4922d1bba11ac04341b98322000c755800b10b6390436e807b00d606a407c8dff02c623ec92087070ff21c5c165807700ae02b4248849d0b5d000e0c8800b00d61b74001826525aa118416a82b90dba465403f8443001601ac02b81b923c21bcc722929f01aa06a403a802908ca118c24884a70962119c0568eff0cda1bdc38b865f256a1b943fc8d510f1a167c26741b98dba01fc0358057037209740d488fb005203bc07c84650922129c25882e5015a01d40388af885cb015c38d87eb0e5210c471682e51e2d0bfe2188eb68373002c58181b885ab018c25982ed23224bca132c6dd0006002c035826505734884006426583224ab436e8003232a01fc221800b00d609943798e451cfe035458181a901f233a2132c003005e1b7403f806b0d2e1a2c12e8b0303520de401484650862129c2588e2d1d063c7478b83550dca14a45f1425d801606e60dc932f24c106e600584a708623922017c6dd232a002c03584b324c200a41ed91d71c8610b47224003801606941b0800325aa191c58187d506c2000c96a86470dba01ec03581a901f2064447d8b0325da015c0178e2b1c0e3a6c019816300ea4854056849125d2170c786402f86c2000c96a86470dba01ec03581a901f2064447d8b0325da015c03b802f015a124424e849f23e900be00581a525aa113c02b87170ff21c1c017862f05aa37da017c7170ff21c1c02b82d51c25000e17f83610322002c03586dd25ce00bc5818003039a00348e98e28800706441b082ff25ce00bc36e807b00d606a407c88fb1606357c1b092e703220bfc0178b030d2e1a2c1bc84210006127424f84930c963c72001d2b700ee1b7403d806b035203e407788fb1606015c05687170e361fe43f587070e52230c2238003037238641328df4800701dc02b80ad0e361fac3a587170ff21d6c38782a30016069418091f10c7623f48fe825d0896000c10883550112385c15c8dc8888f015c70e8df90eda39da210c6dd00f601ac0d480f901de2c0c57d8cd0805f002c0358e530c8e38f47238e451c7201dc24f802f244a0032017c0d500fa002c0d28057015a1c5c38d87f90fd61c1c3ad874b005e38541aa85a504b218ec10785b6805f035403e800b00d600bc01380f7053e0a846f982a3016a490418082fd02c205a432f83c51c96496c724402f80ca01f4005805708424bf40368e37005e00dc10c802d07b2390a210c06b00ca4cc217fc3610322002c0d282ff25aa191c58188fb0faa4bb422386dd00d610842e144478c8e1b7403d806b035203e40778b03082e49d400581a500ae111c03b80ad0e361fac394844f094a18bc774932b1c25129602b8df70df63a82227c7811c69111e02b8e9b1c56381c786807502c614a495042ff80160bfc0068421189d0bfe0c8836125ce1f7c36e807b00d606a407c80ef004e2c0c47d84a50b860d8497381910fbe01ec58188fb0dba01ac0d4802701de03e4252841724ea015c47880ad0e361fac39482ff06c2064497387df160623c436e807b00d606a407786970d160de447d841724ea111c22792b70546228a478c68b082e1a4c31680771e2638ac78692810a5223c2451c4170d161a4c3168057122647bc309927a889f3acc9708e1d120201dc37744478fbe01ec58188fb0dba01ac0d4802701de03e4252841724ea015c22382db089e01d498444a581920a844514421886224121b0c191001601ac1b084a50842018c97982ed1c66391403d933e88430d84627836100d61b742e1819106c2359c03d8b0300d623ec36e81a9003603e46f882e9255a015c2108e75037238646fa8e8700ea058c95191ea884306441b084a51ace01ec581806b11f61b740d4801b01f237c41748029255a379c67484211aae085403a80570c224c8c932849d0e9a38bc70687af06aa058c92a4df180d6195c0658ded81d619c2674ce2919d238126f3cdf719d2386a6b3d2ad001601ac36e8e471c72170c005806b24de38ec10a80771c7a035402b800d1c9a495c9918ef8894b0d840c8806b0dba1f7c03d81a90036129497982ed267d12961b087df1606313c0c888fb0dba01ec03581a901f24ab425282e9088e357e7408d579c56381c674c35502c6482a627c00b00d61b742e1800c91f701ac9169334888f0f5c24d8077255a1b7403d806b035203e40778b0300ae02b438b87190e361fe43fd87eb0e0e1bc4394874b088e23ec17fce191bea0bfc99548fb8dba01ec03581a901f203bc5818057042a003c0198df106aa47da223c6dd00f601ac0d480f9160637dc70d84471ce91f7e0058e50894b105c95443618322002c03580570dba02f40648491095a12e425b84a5001a0d8458181a9004e03e415084610fbe3bf47148e0500ee00cc0b191ea8fbf12b491b4461a5ee4c3c748444782c649021b0c00b032f12b425b8e49086239120c8c00b034a01ac36e819703223904796807b035200a41b0862f1dba46542328edb094e3bba1b0c191014a0b7474a4191832e01ac36f86dd03221f7c96a82df088e0d8432384bb00fe1184232923d26951f7e0c8800b00d61b743ef88fb00fe) (ReplayFast.packedGroup 6 0x1a5c34581cb09160ae425c84b7037239347228e411c8e368471c8e491b960f2423583791c2a0d542948bbe837302ac15c84b709721b7c16c81cb091601f416e82a1051e000c36e81b91b5e3b7476f93511dc63b6c1e4846b0ae6388c2948ce0857301f416e82a1003a4d9c32b41b980e60ae40e580ab00fa0b7414e82a305420b6415a828f24d606e496d8447079212947408e2b1dfa3c2c6f28f0d05ae0d5407a85a58a52034c37744a583721a2c34b837924d601cc16c81cb00fa0b74150820f053a0a8c15a845501ea12942b984cf8622128a252cf171e0639b46f4846587ae00ec23580d30112003c37a871288ab1b7c24586dd25ea38b46e4844988d6307a223c00305ca36e21e4c027003a1a5c345830385020dc40af42e5800636946dd8da31b320b5c01d846b01a60b1e96c808881571a4c34580ab05724c7c0e48d391dba39ec74a8f2d244a18bc31683031db50ae61638e4105720032163cd39057348940dc40ab800602ac15c931f05ca0b1c17f86970d160de436e83c91d0238ac789835517561b948e98f0c829f1ebc396814e8793105c34b868b06f21b741e4844708923144227862f06aa3a32224c41707921b742e18420888f1a5c3458379082e12d421088b309464d7c1e78ed6884315cc97a83551d0d0f2636e8b9d174a15cc317932d1e510b1e00182c705ff0bfc6d742c78d160ae4349862d0d2e02ac1bc82c706d33a047158f1325020d861aa8ba2858f0b9415c86970d1602ac1bc82c68637280c1d78a18858f0b1c34586930c5a0c6c746862f0eaa39e41e78c1286370d547148e35089e0c0a163c2c717490b9615c931f0d2e1a2c05583790dba3a5473a8e1b1d4e0d54172841723a61b747508e65061f1b945f442e58d261a2c74c862d061e2e8a15cc6970d1602ac1bc80030dbe0b8c0e582e5034a39047238da11c723854724805f01ca0d5418d84b7019601e415c8776863738e470a83550372391418d8e4c85cb02ac1728065082e12dc91281cb05c61a5c34583790dbe1b7416a80e5019601e424583611dba478c76f88d51bb90d8636e887d114e22e444c92f508960d5474042e58d2e1a2c1bc81b905aa0b9417fc2811d850b960dc81cb05ca4bd417f8e811dfa3c341aa831b8a522e6a172c6dd09462e7461e82e5079e07fc4b581491c410bfe36f92f50ae63a1c7818355174a2e6c2258527172e3c7c245804122f10b9636e8b9d26ba3a1c1aa8e2e85ab1a5c345837900061b746d28d9f1b5e2bfc6b142b98916112c43f4265861a032a0cbc1970c5e31ec3728448832f3ca42b982b88157065c055826504b905160a28f290c5e11220a2c57305720514163c62f1e590ae69af8f2c84bb000c36e86930d1636946dc8dc70c5e314457f92250c5a0c0c6db419780c20b8c0748197254e032c912801304ba03a4931425d80061b7457f88a6832f03a417180030d261a2c25b81971b420ae412e4197897203a400182c7032e370412e83cf1da10b1e07480031b724cf412ed27922fd065e25b926b092202ac0359247032e1fec38c8749015a099412e42b9863a0a5e314865484cb05cc03086970d160574140837084bb15cc25b926b0972072c03080030dbe1b746d28dbb0996312c2f18177241205720cbc4b900131d4c39c857300124d820c8c6dd0e3a1f4c3d692930006369c74d8ea7093e38ec74a86e50ae616d42e287d08157000c6d382811d25029675386930d163a64316830f0b4d01ae03582d305a239ea035c4551d2900be6d082811c7d002e1488009801208540cc8e810ae63a1a001c003243600bc00180a5239a002c00182b910b201ac052807b05d6018c90c83bf078607e406584b906d202ac70e81cf1d750296001800b00d60bac1e1836925aa02ac36e924b0c8e486c13240a389724bca005c1910016029400180a3000d029e3e987248147000c58182ef0c99002e05280ab0146029c001800b00d6015c71c8e3d032e01f48fd82e705420a8c1df83c3041e48ca0cbc00b0156028c053800300d6191c71d82ef077e0f0c1e28351052e19740cb8656837312e495340ab800601ac05581b905720b5442c41b981560646052802f800600bc00340ab800602ac0dc921b11f502ae001819100d60bac1df92d50156097403d9219057221640fc80a9239a000c17f8e6084bb000c0058e3b05924aea055c003032201ac17583bf00c6015c36e825d00f648640d4920f01de07e40658491058e02b403a807701550b1e001806b05d60f0c1af835100ae1c6c3f58729058e4b4c0a542c7800601ac17583c306be002c3c842b9a436000a12ec003032201ac17583c306be002c71f419180061a5c345819103722c0c47d92cd25720f241ba41b981aa000c00592ba8323000c0c882c703722c0c32641b9800601ac16383bf001638e4165831b1c7906460018191255e2c0c3268002832302940058e3d1c8e38e40c8849d092639349a68e488323002c7238077000601ac02b80ad24621c6c3238e3b0fd60bbc3a5920907850296001800b00d61a5c34582e1077e0f0c1e4875106e9000e005806b00ae1b740c880031c82216c03d8b03035223ec013802901de03e40dc8edd232a119476d80c9092212cc25384b1014a0a8478a8ee300ea073c17280ac8373002c001885b1c821b7403d806b035203e46ff8163032223ec95881a500ee)) (q (ReplayFast.packedGroup 6 0x31432b80b3017e00bc34b868b03aa07641bc800905aa010433891770da601bc0f684a30ae6108478f8ba90a862e6a004c02f0012097c16a83030371002616086970d160de400186dd1b4e3a4473a8ea11c3615cc1aa820f154a09fc72c4001805e4ab40e4807300023a0474d805b042a00240018db9008206640dec1851d91066607180ab80be01ba004ce9b1d661b7c36e82c11bca0aa40688ab505222b0c3a987fb0e3202b42d58f0d22c63c2c24584bd155d000601786dd0156458c07580010606097c004805f00820714005c041060603ac36e9163255a072403985731d0e016c00587fb0e321d243b58199015a06f417b8ed105b247da0dec05f01d61b748b181c90766481c2104199808245dc36e91631e3e1b7c3418695089a1114613848323123bd428f8e0d09fe30d2005c0730e721d4c0de800a801303ac36e9163005e4ab40e480730006369416a8aff1b82016c10a820f001205d43fd87490ed6066490484a28333018403c81c900e6000c3418693078a0ecc1a88157004e005407781990e7a1f4c3ab829105460a9404e8da309060e2c304825284bf00bc95681c900e61b74160830f04be0aa40688ab5109a2af42b9844d1d0e02b410a92de861f000c36e8aff0e8e3662181c0eb0dba458c0018da91d76017c2b9820f030a09fc15f8e5d156a0ab42d68dd8800303ac36e9163255a07240018da71d2239d4750805f00b612742b9820f030a16b40018da7030a017c36e91631d4203ac0398dd501a202b438b87190e3a1fe43fd87d30e1e1ce43d68001040a17142f085b31d3e14942918e1b1d32056401491588003034403981ab032a09fc0008e5901090b661d78ac304fe0afa055c02f0dba02ac1818295097216fc18782d9057e09fc73c430f9cee39d474186df0582122c6e8846b05522aba14ac2951d0d0c0e01780ab246a0ad2172c493252d0b6602080e300be49f40fb806e856b016c95681c903720ad410a82951e2e124c16c429583720104071805f05290b6607180731d76036405687190ff61ce43a98291037b0a8c93e81bd035638340798192856b0104071805f1d420a562b981c5841e061403741b98dbe1b74160848b0372097c0e28eb71e2e0aa42b98ab484bf0b0436e8dd91bd215cc55a8e5904fe083e34b868b06e20f4425141c58dba11ac5578c1f055215cc75d41b98dba37547508e9d0ae61122055d2ad039201cc0018da51b76369c6d4805b01b2124c10a80ad0e321fec39c875305220a8c15482a51b32368c03c804b037a03746ce809901e606ac0c9402f80061a5c345802f0172031405980c7038a02ac7208e471b4238e403b805b05ae06e498f8e53056a0b6414e82a1093e38dc6e582a3002e00ec10782c701a6392444686e503aa45dc1bc8e151c960d542928be2841f119c2358e49062a137a0dcce3905ae016c7238077038a031c06280b90396196c7248611092606e416c82a11b96083c12f41b99c8e072c7248493018a031c32d86111c72000c6d081c5016602fc0dc80d31b960104172829483730b5c02d930c815702ac0dc42e583ce01ba14ac0c7018a195c0e5829484bf034c8fe419780b649220a7c0030dba36946cf8dc715fe37041aa830e815702ac0cb802f018e02fc97140ab805e071406380c501721a5c345865b0cae18440558e8103aa0de4715814f01ea0764786414fa60a3a6a07ac35501ea0b5c02d86dd042a2e745d5825f0b52053c3a640ab805e07640554295862a4792055c6970d160a541bc81cb032e00bc06380bf0dbe02ac17284a308420ae420f848685cb031c0628657039607a418b91e481571b7c22a848b057210841aa80aa85731b745d28b9d08962e5a0cbc1970373000c17f41978d1600bc06392a70d2618b434b81971d023c4c94081d50371065e01781d90d2e1a2c14a8379005e031c95380c50172065c052844705390a560ea802e83730de41b08e2a81574c0425140a5814a3a82017c0ab000600ba055cee700e606e4055807d05ba0a8400e829d05460b6415a828f0d2e1a2c0e48295082e489418182b905ca0de41de8f110cd21b7c245845506d20ed41aa8e8a876b12945fe86430c7630021b4ce8d06aa1b7478e933925de11ac5e042b980060ae46dc430381da12a406542e5815601f416e83c9054105ce0b981568573000c6e3849f1b4a016c1724295839201cc0dc80ab00fa0b74150801d0d2e1a4c345862d06060de414a85a706d21b7c16c848b00fa0ad416e829d05460a8400e807303920ae434586930c5a49ac107828f08ca133c1da82811cf10ed61aa8e2d076a3722267c2d9051e12942d79353099e3a0a252c6dd094a2f9a2d7c6131dfe378c267c46b178a190c5e444a597f2112c5e1446580e638d478e933925f63c2407a8464852b1a5c345807303920c0c1bc81b90d2618b42528e811c563c4c94082951e191296055807d05ba0a740dc807303921a2c181869706f2111e2238421099d111e34586930c5a3a2c36e844717ce2f549068ee91e11111e2b98f29241a2e8a15cd27524d6000c6dc82e50b4e0ae2181c68b037249d493580ab00fa0b741508027003a0a7415182d9056a1a5c25285a70606111a2d3c0ed0956032a252c1b9015601f416e82a107920ae634586930c5a000c36e8da51b8e36dc57f93751b8106e6055807d05ba0a8416c80030dbe) (q (ReplayFast.packedGroup 6 0x1a9429044238d4a1472210c6a50a31107e352851e86931a9c1a4434f8d4e0d3a1a3c6a7068d0f2635086d6834701ec0d141a180f606820d3c07b034d0ef636e8586876b019421143b380ca10921b4c44300190d8635f86d2861f0f848c14305808e45e2181c06322790bfe0018dc685ef000c6e042e5800636fa16dc0031b750b660018db885ab000c6db42c7800636ca15cc0031b510ad60018da4852f000c6cf429580063672148c0031b41097e0018dae84bb000c6e2417182e2096e07b815b80c2056a107c0d5248106f60ea815d80c205720b9c06103aa05ca0d4d24f0ea50646020805f23b5053e2f08206815b177437140a583b2175c10240a380ca109a037c0eb09c101ae0ec85c0807b463c2e0402f8ede1e0a006d21b000301bc764800100de3b0a000c00103a648640d9922d00ee063c34b868b160601bc1b981a500d60f4405284a3089a112c00692d508c2388402c81cd005e09cc72c8e5f1bfa376c01e80d1058d00be035806f1d510036000818f0d2e1a2c581806f06e6069403583d10946113405286dd00f6074c0d480ef002a486491680770dbe1a0c01780a3255a0ae4245848d22c645dc004800d0dae05840fb8e2102961cac3e9871d015a053c0688dda829f3aec75c852517ae2f82037c06b00022c0c001806f1b723b747598e2b04f209fc95680591d0239a41aa821104b21d343d7871503a648b490c8de50356051603880d1056200ec042406f80f61b740a2805f03a6038c0c281a9002a01ba0a2c0031b5e029603b81d3243206cc0d5922d1606000c36e8da91b3e4a246cc8d9d059a01640e68039014a021438887fb0e320b940568dbb093a458c6e040a580060a8c15492b71b4d01ae001806b04ea09dc6d6406b80022c0c03d80030dba1a5c345837903a606a401392c500d60bfc03d86dd03a606a401392c50052005490c81b301d248b40c781a516061b7c34186930d161a540c88195014609f4963860b037a18940a7916322ee457c28d8145039612340528f131c5637947348f0d055a1b9457541cb80520054208414f8dbe122c0a74191850206420dec6dd00f606a4077801b031e2c0c36f82e30396032c2458491097212dc00682b91d3638ac7858de51e1a3bf403a85a48147028c7104195800636b20c8c0030dbe36946dc8d9f1b4e0d5431782b91b8e072c245414f814a3b220a2c2db1d31029622782b906aa39d43178e8c81470d5473c402f80b2016c70c4001800600040178da104f238fa017c001000600bc00092d5028a0644051827904e60afc76480a5029e3afc36e91630ce207643458693244a188c76b8ecb1d5a4a120a7c2ed2555029636e8ea91da215cc55a82a51cbd028e0c8814500024b5400180a50146053c1388dac829f000c6d486dd1b460afc16c40a380062bfc8ba80a2814b000c6d48db90dba371c0a791630cda02920c8cd33000105160008277000609d46d6402f9b5e09e4761400b82a60422000ce5100023b9a004c04722b90006039802f00061b740e492ad000200240ec9163001636e47408eb31e263c2c02d849901b2197c05687170ff21d6c0c881bd01c6017c0a24191a53a3aca005c001005e1b7400491630cda076400581951d7e06441e38c150cbe3b2a0c8c02f000200240ec800b0006083c0c88da4841f00bc00086dd0012458c336800b03b20654349868b0c4a489494841959dae000c6e3819181c6017c0c28145840649dc037400b8dba458c33681d9255a072403986930d160f141e8800b1d7e189457e814522f63a0c18287610f5e1c7c14882e4828b07640a28d8f244a48320a2ce97250902960018da7249a36ea005c3c50dba458c0ec80031b8e3b047468f1d01c609fc24980d91ce6029414b8def05460a9493e8ea703fa096c2df40099e220024000802f028a002a0a7c00315fe4d7c6e0400ba55a072403980030d2e1a2c6e38e8d1e52017c02d8573041e128c0c2827f06a20de473981d522fe08440d582590e9a1ebc39f819501de0562004cf11005e0f44000800900160516349868b0cd6189479386dd0ae61b943ba8d650c763582005c00b078a4ab40e480730006371c794818504fe4ba40528def0082000c0cc8dc6814b39cc06882b1052d002e03e80031b52038c0c2827f0016005c02092c7053d002e00180ab1b51002601783d10002000c16a82f7001202946d28e751d0e0a5412f800b26bd002601783d100021a5c34580b303aa07a41bc8009029e09fc15f927c814b00bc00082d505ee127c17886970d16064403c80dd04ba0de40a7805f056a032c25481450149097624f819101ba01e4000802f05e21b7403080cb014a097431782b500163142052c0031b4e029425482b48323016c01782d500024ab40e480730006002412f8dd51b4e029406880e3056a12a40c880ac85ef000c36e8dc71d4e3ca413f8573057e39cc16cc2a515690b560018da91cee3a4418182b4852f3a3402d91f085234894935425b80b601f40648ddf053a0a8c8f441c580b6096a07ac07d244e0a72000c02f000201f4174829d0542007410c82c501ba0714017800100fa0ba4150802b003a1a4c34580c70cb603d432b41c5819606e625b84ad0d261a2c338829681eb19c48ac86288003072434b868b00020314063865b0c2206e47408e9b03aa07641bc8e2b01ea3c320dcc001018e) (ReplayFast.packedGroup 6 0x1afc1de85b9114222c446388f91172196c32190e09033190c819479b8b3a167c6e588a688af21f422b807f0042004c03d81fd106a22846ef855d0ac6227409d881909ce043c0a4879b1fbe3f9c2ce85730bba113c4534ddf9b6e1b6a6eec07f00f245f26edc10f1b51376626286609ba30f0c1e84dcb80fe01ec2c7844e921f243c7df84691f75243e235846d207d241e35f91ba91f3243c47c85a3120d243e2cf85a9121d0ef605e80b900fe01ec34785c1077936ce2c98db29b9334f43744dc78a4237162da85009b83112c89d4dbf8b36122a6dcc31d0ce136de6db8db910a136ee03c807d062e0b026dcc07900fa0f3c1604db787160e9c4324db380fe01e426a848a9b5f13a42814dad8d7a46ba6d4c4e70a76140a3cdc6bd029214ec087852d0f36140a6d3c5850bfd36962f486008ee708fc16146ff8dfe201222bc0210172057a10fc04d0139087610e821f0d3d106e24d83d708361dcc22b4da380ee12743234da1871a367e095834e9b3b1acc3744d9983ae032a6c7c0e903b2032a6b3c4b7076500e67e680391ff52bc61d18af09acb17a48a84d638c0a357e8a786ca9aaf17a43014d5186060a1a699c46b08d23eaa674c7b90c652c5e33186778e021fd22bccb1707422ee21aed2110af10d5e1ab867706b90a4e32f862f05250216154808490ab013c09f4085810a4b04965484b90aa0e84425476ba4da02123adc0cf00621d6c2ec84dd03561daa173c07d05ce032a670c05300592416361869e83530b2417e81a925951ea625789048c13182440487a90b5618f431886730dcd0b8617083c299a30e541a44c7b9a7a1b9a627c3a1166530f659983a715852ff65938bf9874e2ada5e2c39b17892fa650e83a5180d2f5e2f3860097ab139c29a8502978b158c36d4bc18b464af4581c5cb0f33182c404460d8f3218340b54aff87321b6a57ec12706912bee11f834695f3049c1c8834895d704bc1c68348954b164437141438b22108209ec143002a04f2489c63d0dd124161f080a2920317fc20ac67f0f99102e2058019082923fe34986e291fb038404e48fb809a11fc478c3db0819235634d8426918716842e548b38b1613c423048a384521efc2ff86790a012266278841e911b09341a6487f871a0d3a42dc403083d216618e866a9003091c1a743dd8d321194223805307ba10323fec403084d1fee35386e28c6b18f431a47f98452168c3f9c7b50b91138e27186cc8fd717dc016457b8b4215ea3f4c07300ee1eb427487e5a36e1e9a3f0c7ef0d991f7e35186e28faf04cc20f47d58bee17d401647d38a9614041f6848f097617323e8c4f108911f3e03b80750c691f260fd81eb01951f1e09a834c8f8704a423047c1848e0d1a239c07700e211ca3ddc07700ea1eba3dcc7f10f991ec618883d088e7131c23947af8bd218da3d6c4e90af91eae03c93108f431634226479f809a026a3adc0eb0eb51e5e020809a829707341aa814a8f2303e40e981b303410a4e152821305251e360eb820a8f1707840ac47898bb61b8a30ec4ab0b81186e30d861d0d3d1e162cb87838d4a1b8a3c0c5990dc51dfe1f283e30d3d1df603a82d324391dee2c984868eef1c7420641c183821b8a3bac32d068d1dc638384970c8d1dbe1ec84a48edb1764105476b88ce021a3b4c0cf006201b23b0d16d09b91d6e2ec8208832707240c9475781ca02aa07dc13b028603ec1a3475581ee057a3a9c71d08211d4625a80a28e9b12d41d9474b895213723a3c3d923151d161ec840c814f1a84371400f814e003a3a1c1e102b91cfe2cb86e28e7b12dc2de4739808a02aa39bc4a901450a4e164928f05251cce01381010692094a396c5b70a411cae1ec840e8e530384241809c8e4b0f64208471f8b26082238ec3df07ba1a7a38dc60b0b911c66068803b05621c5238bc0eb09b90dde06882cb0076084415882590e9248a4939875b010a0bf40d583c522fd0dbe1b7869106ed1c5603892528e23016c8fe46fb808602aa054c1d701511be62cd91988def16648cb41b9819206e237ac07126891bce16888fe8de3000c57f46ef88764632036c05700d9064e039819284b3016c12c408980e20222045c07101150a4e03a8292810b01c4042441b80ba106a0a6c0590299052e02c814a88a301dc228408780e2021a22bc07708ad1bb63f987c68db31fcc3cf46d78fe61da2341c7f30e6519fe3f987c08c9b1ff43c2464b8fd61d12323c7f92625146e3fc851a8c1f1fe43bf460d8ee21cda305c7bb0f7118263dd87aa8b6f1eec3d045b58f761e5a2d7c7bb0f1516b63dd877c8b571f843e745a78fc21f222d2c7e10f11161e3f0877a8b0b1f843e1451f9002147a2c1c76f0fad16063b787b08a3b1fec28e457f8ff61d0a290c7e90cfd147e3f2867e801f1be4007451d8de2003a28dc6ed001d146617382a089ff075c94644cf80fa469214cc07d053112f635086d8894b01948ac445d80fe1172050c0790141027603c809c88cb1a8c305434b8d4e0d2a1a6c6a70699117e03f845e88c701fc231426d80c609b2150c07d05410a6e03e829a853b01f414e429f80fa0a7a230c6a50a35115636e8580889f1b742c1444d8dba1612224c6dd0afd055e030815682bf01840af409b80f2026a04cc0790131027e03c809e82b301840ac44478d461822222c6a30c1d109e351860c884b)))) (q (q (ReplayFast.packedGroup 6 0x19489381190782242c1808559104a04a4097883f075221ca315d1230876449a180c62b00be0a5406180b1060210c421684330dfa405c80a900920321754716430180be3d2c18087230782238c2b68f488e47017c391473f8a3e1fb2391c5d70bb216fe7a4842f1e8d0c0602f8f4b00c23cf479f811903123d2421785271e8e1764475411980be1714180811910ea3d2a08cc5c50782209c08c8301108e38fc72485bf078223d439f45138a261c8a39fc0c30162017c00d8f9f1b7a3d9426e83450e7e2152724ce3f07820c0402f856d1ee938fe180805f1ef20c0402f818310ea3e92423c301108d38ae2f98464908f211c06180b109ba088c031805f051216fc02f8e2b1b861b8a715c01b0022165c2cd8e2b1c7b006c008813f027638ce353915290ef16b43fb484780be04647d148278aa615242aa88e5104e04bc09488770752211a717c43310ea44ca700c3c1030623d62b78513078215bc391c6a51c650c06391830111ea3802716c82b09b938ae1c881409c030f0471f8e4891eb1c8c18081190b7e0f0406180b1085a10cc47a91171dee444c0c184dd0e7e15ba47ac43307820c043918e2f018602c408c912f09ba12047908e328e47046406180b10c5610b437e9015201213742408e328c57019480746278c561a34313470d817e02c471546fd803e004435286a3082238022ddc03123d50c067fd85bb02fa0c022ddc1190b7e030c05880650b763b3486190d1085a137441590b88b770f0471f44cba1b610cc863430187820194180856e897f1594180c515041342ec21690c6838f10b485b41198782019402f8e2d0b763dbc21d8909218604647f985150ac904662dd80651c5a017c7b7843b2186242486280612052018c83984bf0986132c26483c1017e042c0b1803301e223d438387090e1a1c9c93987230dfa052c8558e3d1f92071c10481ab023213f42b241c780c20194814806320e602c402a801121360b2c18082a3013a026423f90bf00ee191c0e381b520a138f602f80651ede00cc08580bf00c2007404386f503560a8c14c820921160aa484d48f580be01947b7803300c240a40b1806c8b7738b471e85bb031210ec40ec065224d16ee7258e3d086e10ec71683c1018602fc03280610ada23d4821900d0b76058c4598827103e20743678703233d392e71e843b1c5a39261e0806502f615b48934e439c1a1b3a42dc59710b5390635586e69c7b0f0471e8e3f8aa614f44794e3d9c5a017c0328f9303120194716805f1f260f042b64e37812e123a71ac3c10ac938b621883c100be38b47bc4e338b7e1b8a717c1830a2a15ba716c05f086210bc7d381890ad938ae0c4820a9c53060c2b64e2787ae1142711c0bf0036454c0d14e218b161b8a2dfc0c3017e017c36e85bf05ed38764848f6e99a3017c7bc48d180be3d3240dc3891c350f0605f8cd1016223441e0481180c2017c7ac43c187820e74668881b07262042668c399078131ee2f385fe9223139c8e04909886210dc85a43c18782017c43a8e1d08623ea247ac06500be3e94218912491df152429b88ea91c7238c2a2855511d5238e412853d103d222e032806100be3e947ab85271f290f061e08399111523460b0820a91170f0405f80b1073a082a1e0c05f10ea3ddc1e0887500ca436421990c487830f0443ac0c3017e1702422c16320550f061e08161017e02c44228874910f144c371487590ea017c17b86a1018602c4869873f09b921d61e081610acd21161cc820a902b3ddc81781631ff10f0640a839d07811ece63d87b2878315842998e1b120e0f04443888a8783241c70d80bf0186170429980c11c3a21141e090af10ea1aec20c88ee90eb23441d78910908b02fc06185c11c3a158429991bb0d221aa435f88ef0832242447185c90f6a08a40fa817d17aa2114668811510e923be05f80c30b82018c47a88eb11de17243d98d3d0dce184c8434e1d80ca4312375c6eb0e371c6c4044e1b8d8246ea408c3a11021386605f80b1041520ae24086e2901b20ac4064e178b1e1b8a70ac24d11aa0d1a444c39d2375221e444888714c6220a709c5f30c5137ce6f987f294c7139c8e085c906421eca527ca590a7e298a434c4b701451d3e05b80b50cb5082607483cd0412080c2eb818c810b0b2404246f387d21a7a324c051081d160e081815e85f7184c03b862f042a1c440e286f30e9e0bec2c18648906f20dc43489210226293a434c10d022a266241bc94d13ee043c5b0480d901a207408a8810905721a44158113106d21a6087810d10d138363f787bf0bfd3826279840e9c0f19ec19f4e0587f237fe2f485fe9bf30dfc8df4df787ee17fa6fac5a11bea19e433a863123fe1b9a6fac5a10c12379a6f9c5491be30fe445145af8b5e1f12478c465088e014c47849018c7a17a448086309bdf0cc4092834c9bd300b489f84610246047c1014de78b4215da6f1c63b0bda18c26efc097058137462af88b29b6f013405048f9a17a3dec21690c88fbb19fc3ee43bd877a36dc05d80b906223742463c10b067d228645083bc916301e403e824d0585228603c807d0622227611f82bc90fb08fc1a748358ac20f223cdc3ed08450ef61de88c110fa1ac43658851075620d40fe88a90fee182c2a9889d0f36228244ec1fd0b9622a222bd08f1f9a0aa484f43bd9b6e115c8dd80bd0176) (q (ReplayFast.packedGroup 6 0x7f41c5880c90ab030c05f80b103121784423c20522a613723c1c20d0f0520ae884843722451e0e032810b018602c400f80110f0620ac31585d109ba103420785df08c21a6413d846490570f3c38685dd1c991e0e1e78e4d0e3f02fc058859b0e3d19de31584830ba11756056870c841b019478241bf80ea085428e4183888e046634c841e810f030c058806500be046404381bf0f06083426e882b0cee211c7a2806500be060c16a85d4908f1bf433b80c30162137402f8f4d03061752415c1bf19a1083610681bf00ca017c7cb88259f1e10a47d14783837e0834043872380ca017c7cb805f1f1e178421488468dfb167406180bf00c2017c00f801b0dba0a5c93091d70a521bc4474467780be006c00886a70d4a366c0c1813e8bb719dc33041bf837e000c04380650dfa1c8c2ed87831d8a1b8a3c1c5db000601943c18e030dc51e0e00181830f051c8e37e81bf041a021c032820900ca403c06180b109ba000c0c188550ba91bf637e8437037e1c8a40ec2b101111bf60df820d00ca44222eac8871c79171e2f9844687831fd436741bf886210b41069113010e17841e08161085a000c10685c7201221540df86e28b8f019410443c1841a01941048087041a10b41e0818320110f0608c820d085a0f04294881e87830184820420d810e030c058801f00220f04106840d0a2a171c21892832029171e00f8011081a1454468420d841a021c00f801b0022171c28a8183082204fc1a2846503061a4c41245c78b8e017c14a8827105640522e3c3c100be10c47a643c180ca403c032805f05aa0834043801f00220f022dfc641075e367223ec87708790836413820d00be0c060ca86e2841b017c0ca808700ca144423e820d06023fca23ec05f032a144479f830182fa1bf2106c05f032a007c00880870a221034413858d1c4611f4240811900c210c481590cb20a614a42b988e8810f030c058801f0022021c2df820d0602171c240840d0b2213722e3c06500be171c7b784392169171e219842b1ed90c0610685bf010e019402f8ff71eea430c2ea842d21710836043801f0036004410685930b2a164420685c706022072381c6af0d99197638185008b8f006c00885c7028204ec1ca88e511ba153447945c780ca017c2e38f45087240022e3c43308563d0a106c5bf010e030c05884dd0902165c2cd865d103a238c2e3839b04192076032805f1e92403421690068cbb06fc04345c791de239446e45bf810e23842df85c7037f02fc05881bf02f608122e3c01b002216542c8830182f604ea043c119010e0c0442f806500be16740308f911f263d542e385250bc623aa180ce351b61021e08c830110ea000c47a80870cba10b42198e3f22d919760328061208a0464180887511ea021c00180650cba059c780916c8cbb046447a881d0a4a207c1cb839111960e8443740879cb2030c05884dd08ce018c030805f00aa006c008865d097e405c8549085209a11e424180d50596073c8968fdd1b4600c4143870f0e0e021c1a2806d0356058409c465d9cb2030c05884dd08ce138432e806500c6018402a801b00224034852904320fe174406a81cf059611e4241911d1fb201dc24e8da3006247bc3878707010e0ac403681ab20de05848c04e5980ca10cc471817b201d23d647a88749cab36f417286e290eb017c7d3805f10ea209c728c25d0dc53936032805f05aa1b8a725c0c30182007c9308e49a42600026dac67723a116fe03285bf1b6a403421d900a9b6b10cc485c431202516fe032805f0b7e3d1247ac0650995238603288e111ea10cc21890d091eb430c21d90c090bf017c71a890a8ba3442421c912686030194180882710be173e25f8f0108723baa25fc42d0866445a1b4c52911d50c061b486e282330c0408c84bf0b9e36d4218842d0866392447a91150ba2443a724c5cf1b6a12fc700c42d0866380471fc8271de138d62198431225d36d625f85cf00ca36d43154e2985a249c2700c0030dc536d62e781191b6a174400180651e0a1b8a472c5430a6e23926dac065225136c6032862a9b57073497545cf897e019402f85cf1f2e017c485cfa700be10bc7d146fd803e004437e48f5803e004428b859308192386032805f1ede3dd42178f72911715fc3ae487390e63e5a2e7c4bf00be3e9c2e7887580ca017c7cb805f10e710ac7c7485f80ca017c6de8db5085636c22e7c1190b9e217c413916a90bf030c05f885e904f007c00886a50d4610422eac01f0022120428b840c8b9f017c7d444bf8232017c25f85cf0baa3ea2412c5151c79173e25f830100be007c00888270b9e0bdc7d08f770852060c4128f8c8b9f0c0408c84bf00be173c4398183032a36ac371487380be09743c148558036004435388548f071fec00d80110f0604fa42ac6a5027d0da6061805f003e498416cc36905b1211e02f8fa2907f3e642368f38904f12fc289c05f00ca3e5a25fc119097e10b421b80650a261754894451380ca175c89044bf860204642eb8003003e004425f84310a2605f4412c5150dfb38f420645138bc2444225fc065003e004488390c50783145420681831c7904661808119097e0f0402f8e291ef112fe1e080651c0212fa08cc5131c5e046406180bf11d61704445451382320f0448580650a2623842a68e35224d144e18085130df91c8e03291228dfb) (ReplayFast.packedGroup 6 0x1f4c3674a3b94762c8271ec6a322a538ee1d08c0a9c73088c4714e3789aa178a71ac315058938be25d880c9c5b1adc1d786e89c4b19cc36447d38b361fbc3fb82290c161f4a008c5ed0d5a0042711c5b50f89387e1f483db088d3836150802b23bd1cbe356872f1bc5380e4fc83a51681234e46988049c0319043824df58cfa140a51fc3a9074228fa6f3c9ff074a2d1a51eca3d11b91f361d48a528ed71aac3b587cc90df1fbc367482b905621ba6dec7db0cc1220e18888829a4b1acc32086e69a3b34746924db18d7e188a51ec3a9074228f268ec6411a3936ae31e86431ae9347e31e86431a3d24ae08a81131255368e31e86431711366e2748de69a47140429584290b913486029841099f70ea45024cf9896619b23ffc7ff0a1133461d08c1697ab044c4b94a3b8742301a519c0c5041523d631d8d2291e7106430a48ef8b46172a475c11517a923a61fc919e91cb20d459648e386220b12470c63d0e0923764fe83a51689201e2d588070dd1093e203824f084d234e3f891d091a319046ce48cb83a6032a20ac4150c01221e1fc8d569107090c162481f905e207a43bcb3f074a27da43ac87507520e84519487593de0e9459b486f93f60e945a1486186260b1242fcb2710ab0ea45114847964221161d48a1c90772e243218b90906b0ea4514482f87420ea450c482b87420ea451d482785d2195a412c6ab0d622c6a40fcb1d103b0e944f442fb85920bea3bec1c90ef91cce07b87328e2b034438a405f80be1f7a042c0d10109204607386fa8e1b1abc38646538976194a2e8c03b103906fe02d81be897f12fc2e844938c7a37d2054c0eb01510f5624983d4901b166c71b4801873620d237ec3af23691bd61c588008c5b033c37a42f780e61b7403b8e47232a391403a8e3b25aa38e49728e530d261a2c31640658dba069c0149217018e477c0ee800080bf02fc02f806505aa1b7406186fd0b860bda405c1271bf11e5e8c9845f09e20f6c20f478389720ba4065462d8c2618b445747718742223a3b5c7f10d951d860898da88eb713242e6473f8d7e1b52397c7b90d991c8e34d86288e3f0fec6ab470d8a72139c29746ef87520eac54c46778b22118232ec6b90d5e1ad46c8465597ae18042f48cf88ca710c4415462b8baa3e8c3778fa68bab38d431545b39a420fec67d44cb8062132a2c0c0db0f2d144e2788454899f17ec01643d587aa11a4228421b8436133a265c0cf0ed601b21cac39523750a5e2ca86e2841b085c136414b8ca6032432a4099809a0262043c53b0a82151c68a401d808e02aa00dc6ad0bce383436540118e7e1b2a001c0610296000c008881108664132008c003003a052c408842d0036018402f829710aa004200dc061104e3892008c06108624122001c14b041a10b421880112226083400180870036007442a83838bc21a94350856e86d3165c20f420d8296007400d808700221c8c106420f836a026a106c56d1c96017c3508855104902b62748500803f1a2c3714011810e006c00e80ad104e02fc058801f0022392c102820d081a1444371420d9c96209c8a940ad8036007441380871c9602b40fe85d484131d240e241ad8d421592043c01b03120072019c4e90cb9006e0a5885f0066177c0a58e01003500ce043801b02c6052c00e81ad041214a401942098412052a0d6c14b035a0da4104ce2f003506b60a5801b086610c4044c6cf00ab1fdc30585cc806723cc1ce881e8037021c00d81650296149c00e881f006607fc0fb88cb074a20ea019c8eb0aa60e74479401b8296217c019805f1b7a018c7b382e5003a052c04380c30162006c26e808907963e0402a86e306aa0e0c1c681f50b2e220c417811510c1022602f814b0162021c019801b0186137438f8e54803703c405f80b100be006c00885c50bb23e940e784a10a52083440f872f03ee160441d85b30ae2068c7ae81ad0ae63cec7cd847b013500ce02f8dbd05ca00740a58087021602fc058816100663e2c2148f9f0112082c10185df0bb210947d2852911ba0fd48a988d28113042c02a85df084a203202ac0c3017e02c442340338296217c02f8dbd05ca45b406180b11c590076043805f003a00cc02a816302ca3dd202ac0330296018402f8f51086640b2019c087003a017c0ca814b00c201547a88e1f085a10c481380331089015600e808702c63342019c0c301621784716401d80be3de40a580c301620194218801d019e082426590d51f9a120c941401d810e00cc036814b0862021c01980c3018202c4032806300c2015400e870924e608242659077206243542f080f109ba119c23c8483219e3f341eb8089037e0a8c14d908e841b073c294814c829701948638513010e01943c190a70e1a083441380870a26052c032805f05aa030c05886770ec218aa0a5c86f01e2058c06a810b018602fc058806500c601543158fdb1016420488f82cb041e1c1c384872724e6052c87983cb0eb61dc4894480b803e004423c915b116610323b8c1cf1b451c361068827010e144c032805f05aa215438640ad817e02c405682048e1b06243c1886f02c6202c43a83cb0e1a175c0b1806500c601548409123214e44a416580d7041e073c3b8487590de019403190812246429c87982cb01ae36aa437c06500c24112106c51300ca017c16a820d0ba22154415480d83fe))) (q (ReplayFast.packedGroup 6 0x37da883c6ab0d623002867c28f088618da85cc3d9076942de2f48630a16b0a2c39c8284a15f3cec3644f1f829240b2569cf1f15a542ae8208346a14f18f458b91b8827f004c09f8f16a14b18ec4794dbd8f7e36f2296c6b50a5a1b9a84dc6b50d6e2f821aec6b50b5213ac1ae86e6855f18ec157508b8b321182843c53f1a0542062798ef4899f17e42674b778bf62dda77ec3ed1df941fe2a18d40a0e70ff420f46fd8d6a052437e852d85ea14b2837c63d055d0f061e08600a0930b3406c91f0a08715b42305041846a0914016471f87f639f438f503f8d5e1ac45ec502787422c4a387c0d90351183e307870e878316141e04f7b848a0d32157c2af0fb61efc3e58da505564002777c0d90cbe0b3c8f74ec58d623b126f9c6c9229e369220ac7bf0452369420a85029b930c843f645218d7a0c9c29047d99b921f626d5c803045236a259eceef167935ee6d58f7b1af51f162a48df28b5b16b43e250198b36029a809c13506911056085822306990abe2f48663054e0abc20a90009e3f0e8478f4ad395a62d123d9c7b30b95402e35a86b7161d327e2d08c9e900f201c800c5e90c652b4e1d38ad29be713246f94ae387462b8a7fcc4b30de6477a54ace8715292bce1d18af29fe7042c2844fe78e3a103a7efc5491d952b1656283a716693f6e5e689990292340a7ecc59f0b953bb6275859f1dda4b3a042c21501093f261fa910f221611ac7ea4fbf864e3eee35c84e71b8d3d163578f449e4f3c9c2264e8b9d1644ea258c4b123253eae12384269df718f477d4fa588860fb424349a78a6e153c4d34fa18a7a15544ca4f9f826209441a647f98ff2467a280c5490a013e6e2b386da9f330fd42618549236602b23c9c7a70f2602b27cac63d11e91f8e30587e29f2701340e14f9189d6167c8d44f8d8d2246ea17cc2f90cc53dee31d8d76865702dc2e043298962117a08bc3f5233d003e1958329001e045a5bbc2630c511fce2f984268a0313a41fa84c30a0202b4225822916ee1fca2d2c4e908961524280c3f50986140423885a50f293dbe0e180dd01393d9e2638f658c7a19827aec01700561032482c6a30be6241224fc24908890bee86690dd093e0bea674c3ff084d2d1e67486ca95ab2b545a34f5989923be27abc5ed0c8618ca7aac63d228d32562a98c9496ff3d545bf854916cd3d562a9854d16bd3d362558459090d3d162f6863b1d553d0e7a285490aa63d0a043cf450a92154c4d080871a153d167a6854d1e893d3668085431a293d1e0758e989e8b14dc69f42fba1b2437481690c320ea427484690cd039e0bea7a1c53d1a153cee35586b10d5a2fea5c6c5f7046e109a59dc44b16752dde5c685a116ed3ce62cc812903e6087c0e14f2d8bda18ec3194f2995160e8c59c4f2789621702792c6290c46099c32b45db898a176a304c44b0c113c7e54b83a316893c7605780b904153c6e2ac8543134d3c5e03d807903853c5635886af17613b8e2cc8ee308413c4e0e180dd0415396672c848c9e23129c8ef4f0d85ba0a6a785c3db08bd3c2631e8e408927112c2494f0384e246ea780c5db23713bfe36182690be6189264fc5a3193d3bf627284209df72c5c8e84ef98c82198277ac6290c4a3bce25b918a8c1313ac2d486090aed3bc62d486e69ddf0e9c1d08aca8afb063c2be4eed8f4e1b648d44ec982920e648174e8b8db21e9a743c3a11d0d27ee7648e8b13f53ba61d58a8a9d830ebc95e4b479d822d1a773c5a90b4234fa771c41f025215b276fc4c30b913b761d38ace9db704a40c14ed98dde27fa76bc3a713b93a468a786c88c930f6c324476b8ed63a424eac3a713a93b462fb823708c9357e70f84629687357c6ff4a9596862a52765c3f91b8b3814542cdc50f89274e54283a10752274a746c3a91d193a662cd91c6950b2a1474c4931874224c2764c3a70752277a75dcb4107462a4a75cc4a71d712b561d08ad4967b3aec59e4ec5864e1f9c3f04ec387f6228a56ac3a715a93b061d18a989d770e8c5474b3b96760e8c5464ad79d760e841d38ad69d772a6c1d18b489d7313548c94ae995562ba40a489449d6f043c4aa4eb38d021a143114e378b2638da758c1131cfb39f43e24ead8b461b9a4fbc3ab13ed3aae20c85430d9a1fd42d386149d530c9c35d851e8fd7111423284070fd53a9e18e83d09d4b4b5c3384d238c1616dc2da86b509ce168c6914ea1818a080a74fc3a113ed2d0e1d18b429d3b0c74336460d8292183274dc4d50cd1099618f826493a70e9c4e94e99939a0e8c4f54e97897618e43364e95874e278a749c53913b11bce1f386f29d2317b432186308c97192c1174a85874a2a12746c3a713b53a2e1d58a949d0f0e9c5684a8587562a12742c4e714693a0e18a8e689d030e844fa4e7f857e0b04338824101c2026a73ec5b50a1139ee1468581058928e61d08a389cf327b41d28b349cef129c67c4e75894e117a739c3150ce139b61fd919c9cd712cc32d4e6984860afa419c3a9106520e61d488389ccf04543f44e65a5862cb2730c4a709c1397e1888285050e0e5c0554e5d8d2a1b8a6f3c123005928fe51f8de69cb3477c253848e9cab154c2ac89bc89c7138c2e54e538b3e47223ebc597080a1f5a726c38106dd03e607c81389c97009c01482a10192477a706c0c5018e3832723c1dd077d391604b8e3f8a96) (q (ReplayFast.packedGroup 6 0x37a4182830082eb1a8c0ba827d04f6065414b8175046e092418e80330b32000c0f984470d3217d420f812302520f7678e802c83e705d418e800304f608dc124831f006610040f983dd0a663c748cb43dd8b32085c28a90da842f3dbc0e9820a83e71a8c019831d02ea092411b827d04f6065400184010c0e1b149058f39005a44fc8d64175861a0c7c18e8033088a119420486990bee09b40ba839f01560a220bac599025211848bb8305051100ce01985c702ea1a8c22381978d260a5c82f41758066127c18e84470bea1a4c5c683dd0d460a5c001817523ea47cc8c2802d01721702019c6a30066065c691866b0ce2134c10b81f323f2000414b42178066065c33884d30cd6348c8cd83dd0d46140400481fd07760e7c000828b051a085c1768607066e196c30f869e8a0307dc01944cb89d2141a0cbc0330d46065c303827d11e20b6414b419780661a8c2328693052d00ce0cb803320be07ce71585f304d2087c1248744832f0f743518033241e0eec0f982490c0e103447883d90002326c2658565238e33e456b81970c72189c13891f6899700cc0f9860711e20f74351920f077600048cd8237066e46020f9c6a3241e38ac23286930d361a342fb8777008e0a34143839f04da07cc06482ed22bd00ce18e803304f6326c2b290da82eb2b5c7cc83a3158900ce01980b18d4623fc232403387ba1b7c01981752306417c05780b11c5617cc4828269043e09241ec806282eb05d413d81b6843f1b0c31441b78aca3d0c86d4175863e087c186803324221b7c3518e2b08ca1a6c34685f50bee1ddc14d804702ea199c43485650c5505d60d5866909ba45ec2b28161070e3d0c7e584cb211a0ab48334033a422163c36f86a3006619ac82f86391c5609247a1819715ad00ce908858f0dbe466c3518033081a00ac2fa83d9066e11943bb826f19362b5c0cb863902e9065e8cd840d00560cdc3bb86a907da2b548db91b882eb189c3624033863e0c3400b8249008e0a6c715826d240e0a24908839f02c2163c71583bb035606dc0c481751e86065c3b5850100651dae69b8ac70a021daa908c31d241f07e48c14c9b96fe0e8464d40c188120302906c4f109ea4752905c5991e2e04a478e423b8bee08ec23241e18d361a340f05209816a28ca773c1d323a9356e26893149a6f3b9c69b8d5aa40f12ac33484b90cb547a68c98000a2bf137433740bfa3aa02fc0164f99981a302c2d08f988cbb19748af51c385860b1418482a09b3709448f447938f26366a892c54d2249463692c82b896771004279841e958b0e84541476b952a0e9c75d876b152a2b141d38b3a958f46e43f68d3d0fee2b1c565918d2385480e03f92029a47118c70f832919f30f748b98e772105118e70f846323be134467c4acb875e2a72563cac71596348c5645205861e189a280c3a10a022cf28b0c19f22c10a7616e829ca12f170422750839c3e117a82fd1830e9e19aa0edc1db02b1412e10c829e832f43f4825908320be065c84b415783b603fc0ab520387b600b2900c4630bea0f6c213414d81e205328ffc317058914065908b250a022c7a8fed261000147ee1ba878b06e147e6177865aa31b2adc2d18ab28067463401951f58b1e47d28fbd0ad21b21b9486e51f589f2067c8f98329089947ce2c7917308aa117c0cf9184833b067422a51cd9cee464a8c1c671239a19aa7ffd1831ffd464636687ed1a7a47bc64fd191193d47be1d18c18a3d3455c19a91e8a3db1b0c031869ea3d745fc60b51e982420d2278dc5531e3547962789172a3c7040c34f51e1816a02cc1df51db88ca1a6c1a351b588ca1a6c2fa85f7069a4696090802c866b0cbc198802c818310048da406386660cd2030c06301820182394c04d0e512bb6576854915bd45968d2865b018e46140a99164a34b030417791a50059474e2dc84f1238d473e89a90ff0dca44ca8e6c4ad09b90cd619a802c895712ac26e51c9852e19ac8e78000a38f16e42c7844d033a170425c84ab0cdd46de3f787ed045234f48c88c07015a302a8dac135235d46ce26185cc9a6f168c69b41e186e20dd40f083bea35f37bc1a6832f005946a663c864318e546960a9836ea33304d41a74987a23a261a64fcc9f0dcd46468c886e6a32f166489f802d024611820f3c1c303ce47528c8ce2d173e16845ce518d99220fd464e4dbf812e36fa265cf7509963f2a66ac127069d32fe1d78b9a996b152c5cc4c9b992a326c2a48cbe992b153464a403399aa333c64e8cb5006647128c1d183206d461e2629136a307058c7c04fa18a923e828c0c6c50d3d45fe1d78ba8a1371aac84d517b816e031c10551778b32062423051758b3612328b9c58f089145ae1938b9e9f33302c6028f99180d327e64f8c0ca2d34064053858f08b94566261915880c3018405f9165877e0dba8b0c4f908a9457e3568d4ca2bb130c5ab515987ea152488748d391a639024c3c9871935447688e8539223a15444bf4cad8a8632b2890c547133d4476649854712f932ae890854f2239261e655853b130d3d561d78f54929715644a5499d8a9a26728a7c54d132b15644ca513d8a86156449b413f804204fa683cd070a72154449b4d0795b6151c49a499d9a0e151c4ce51258a86324a890cd0b0a8a268288ec537135d445656f8ae70a76250a888cbb913060524653510b8bd2) (ReplayFast.packedGroup 6 0x1de611487608eef04bc1a7476b87522a1a3a8c05304a51d3e1c982471f1a0d1a39dc335005a04741a44711821e142237fc135237d1b1636e858f014d193e68391148c3f19843ee85fe8ba31fbc8e845ab8c7a2d0c85b851388d2198224bc49703a24122280c4c51df111f623e86c8876307441d8840689f70c7471586710cd61114256865b0e9e0bb41428287072e007224fc8d119622f5a24ec73f07320e141818284892b0dec8df446386f61dd2203c0d9092e47c210bc5e90b0a16ac10b860087bb014c90143bf8c26431a0e7c1d300f603ac91f414d839e14940a6437f8b16144a1b7c2290ef10d8e35a86ff2579095e12b8616863f16643e1430d89ce14aa180c42d22250bee2a584e285e31a6c346837485a70c9428f4217a002088c14782be83e70c5c33541e18232109a0e4c21d0541067e1bf83488337025c8ba4197874220720c9c0d10ba105d62c7916082bf01448cd813a82ab1a942b58ecc82a7057c09fc3310691042607592a4820f157c33b410394260e945dc40fd85c6363a077c54d0aa6344206dcff71eea058c81640cd816a02dc32b405f818a031c32b40338d4600cc12391db08ca0e2c1c886930d360a5c7cf8f1d00bb000c8da40338066017404b82431c690176019859b00ba036c02f84030199036e26a8ea50cd2171c7358486819b00cc2cd805d09aa36cc338831f019a07dc2b540cd8bc607ac27d405d8066036c2cd8ed100ba100c05f84470d32107c091808f0153000c016408f80f201fc246405d811e00cc0548e19011e15bc01980a901b6166c768805d088a111c34c869b0d1a17d40668f4301de00b48b08f4d0b82078c08291bd02a103be03d807f08990336019859b00ba171c22385f5019a023c72c856f03223d0c069c4bf1f4d03363d48737090d017601986a300ba1a4c8a9405d9da2023c066829f0066166c76880db01520ffc1ee84f9033e113422c847911f6458407781ab01a6030c187805c81a71194077875100ba17048de80c502aa196c09f866e80bb15bc1cf83bb1936434482a908d1f96430c856849500e607240c982d301a6017490f40cd806602a464d8ed1053e0334232803301b602a404783ff07ba03bc2b781ab01fa18442dc80c3073e0eec82a908d21b242b40c9873b253238a483a826f04e6118c84e8f75219a015c06a81e081fb3b44066803301b602a404783ff07ba15bc2cd86a301fa040c07b81010212055478940fd80660ffc76880cd08ca036c054808f07ba00842b7859b020a018c083868f01fa054473880c51e2505461b9827106f1041e232856f0d46041c8f0873905ca1a7c1b190da820f2b5c08381510e9e28ca0a8c10722f6196a083c5b90ade473a082c39f21b5033601980a919363b4401980db0152023c1ff83dd020e041407f819b004215bc56b85b91da20a7c35181510c22030c1cf83bb211a42b481690d91d9e47dc03a82d3039a1a7c77986510c3e193c86190750196128410a80cd0e2105462dc8ed1053e1194351810902a605448f08e4705d60c3495790b506c61a7a0a8c13f02a1054e3a7820a82a319bc1788d5a827f09ec0f94109873e1b14767869e811f00cc2cd808f08063b6a047c0030066036c768813f088e1a6434d85f5011e05d40169185017217046e5408f827e111c2fa869b0d323b4401980a901b6166c72c8079011e00b408d8f43042e04240a981510aca2b5c2dc83bb088e17d472c8079088a171c768829f032e3cec8dc87ed1a7a0bec24384d101960c341788639193d0bc68fb827105e10bee223868d0d361a4c22286a308c63fe413d91f6842f111c2fa859b036a39620bac59b023645840cf8109089a054422c85c0827f00cc09f86931c7904fe01980a90b361a8c0ba80b900fe02ec1df813e832f34dc60b917f21f905d601980db1da20ffc016811b0b3605d427c819f0f4223ec0e141758066036c76883ff005a046c232829f0152166c35185651e8616e40cb8175070e054c061818d076a09cc13e916505f5078624e877c832f046c47d8463038609f413d80ff031905d62cd83bb027f000437140db880e127a054c59b0d460c7442c91a70dc619c42238479080600040fa813f015100ce351803304860c54715819708c9030e36182691de9027606d809c817f17d4200844680c3111423285f5081900ce351803300c205d406180bf0cd619c4327865109b2420c0fb80ab052e39240ca40bf818600cc2e3840102ea0184768920f017e482c0019196817f00cc06185c7080205d40308ed10a1607843279083017e474c8f940bf8186078432790830ca218e42e380330a2a142c2998061241e10040ba8ed10be61664351920b1ede391c00080bf020a1a7c48286a915aa46445628aac83c3018433540c380c20784061867109a61a8c8e482971c3e49820f0c06120bd05d6204849e818707f4907406180c238ac13e827b032a00cc2cc87de80c30c7418681750186018435182970dba357c00640c3888a111c137827b03c101860ba829d063e00cc20084090186028c26e806102521454055862a81871024200830d063a02f406180c700c60efc18080c30802102405e9185232e15b41c3815303e70dbc13784650d361a341b940618812100414e831f063a16649058217070e018403181f3060317dc11b8261044107ce2cc84091ede074c90584010d46)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x192e32587129f4312b46cc4f1f8a8e3c7a783c55d15fd39a62f386149b2b1a8478386e29b270c447344d91822a14226c6c40b082201348be4d8b9b1636343218d929b1718f43208d8a8b7736446cb863b1b29033e0388057019e16ea3afc2110562034401d875e9b7b12b475380eb1b3134361c991ea936334342a889b09a0318f46de8dfe8fb31f64330461f8c82187a4d3c543229d03f607e8670932f3e844d389970a8a34027dac59708413ece80d8fb31f690856175826c837f08540df503d868e1a441e44f898aba1b6a2a4c5490a7a2b6a66ec3f907ee337250cc9d1074628627c3c3ab158106860d081a703be1122235cf8908d63e1a80fc90f2079406e0408fb320360ac480f4f5d8efe462a750c0b51d411fae013802b1eba1fac208494f80a21d4a495c92b23ee043c08a894ea3ef266c0868b62a3eb037404f50018c7a40021a5c3910b2204bc230869d09e613d41a551f38faa093421351af849a46ba8f5cf8d06913f6636c87b71fb123563bf83b48a2f093428b88d506991ece2d087b29afb34dc6be4e919d22181266ac39119a92c0e35a8b031d59381e26386608c031efc3b18e070c01478e27980c2a3c30c5c33851db866a0d328e9c3fb0bfd473e20283689feb1b3c0b587350fed3f16085888c8eeb08fc3ba4fc3874a288209cc029003204e27e0cfc1021e044c4fe4fc194a604345b2447b894e11ec8c946678cce3f147e082a51f852e3e53d810d171d3cfe8158ff502c63dca2bbc1150aed036e06d8f3f1fc205a47a84f3f82ce059479f43738d1e1a741b9461f8bce187a28bc4010812145c8d751c78c7619828dec1f5181946de29c8e6c803f1a0400f508983ca1702832c24b026e0d32831c69b0d1a0dc273ac2431c5536661778d9892af255c4bc83af12c5199e3339089055a4192333c2b10552418a191c2e30cce0c8a47ec47b11fa006473a51b5810e3fda8d6c17702b146ae1aa8258a34f477c22f858d08a9466e20b8626a32f00640554ce18b22107a627c0470331040608091e28e3b1c7467048f188f223c209dc347237e013c09d4c19989e30628c8c5510aae343a8c0c3151df145fe7d683a3163945de60783af1741407660883af17452b2e5568acb15854046106828ca00b47ac6404fb78bce18627d9cfb3055a0a947db4fb39f660aa480e4a898fca268a4e6d0051512275c08989cc951304340878a88a00b24d448b8115125906762c7819c9f5f18846b34fad87420e9c5564d8192c60e844a44d339a664012236cd81202211b47d74d8188de11a47d645b38b663602309cf2b1e0a184c7444eb7809a38f2495c92314a2044c4fc47e592563adc500457789d21f942bb5175875e2e7a8b2c4eb0a550d2e820834aa2c310c42148f8ea2bf435421490baa23b005c0158410a22b0c741465083826a420a866c2690515425e1f68446a107166478b5075824e3c5a433c0130046094c4338f62a0bf131c2e6505589ce14e4281504980f201f43b94ff9848e38aa432c5970806023a428c865074e2142425c84b1fe301e403e82c290cf004c0118ff09097212c1d383a310cd06a606c81a89a0f341c1d1911c9fe30c5412940b9817a02e403f807b212d3fb615682a91fd93e6618a866a9eeb0e4c4834f698d221a6c3114f6380f201f41604f3382c63fc2798c7890ce13cbe7988f631e5e0a947994f6385520ab47b14f038be61afc3148f031c551c8e34887229ec302bc00980aa9e633cc47b082b11ed10cde0158029066d3dbe0c882c4903b08fc66a41198b2e100c08c87fc8f4300a427b87a1103a11227a6ce911bfd2406247848b07da110c4804f398dba3142789c0df01353be611f82be9de70fec6ff40d79b86035c78c4edba4da18b2768c443216d391e0718738928f10c421b8e469237251c4ad811512353ad635086a50ad607fc2b24e479da23c1206bc4311e09035606b80d51d6938d63df86048b5f11dc2d78604932b26547238e350226153435089ae9c6b153471a49959c8e1a8435289951a150dde75e8e6f1bd60ddc7444ed19dee014c71e4ecd88723bda752c2cb03891e7e241879e9cd7179c7544e479c8207fc72086a10d4e39ac5b881f71c8d39ae7528e6b1c921a948928cbf1dc93a9635086a51aa615346864e6b877639261c38ed29c8f1a843528d0b022a2982720c6a10d4a3d0a71ec6a30d4a1c9271ac6a10d4e153c4a94e2194aa044c4ff40fd81fa19a25a3c5ed0c762d1a70fc1d326c938661c58ea69bc70e643d845138c76144c6f14de985e6085a3c0c6a50f01373e45187e09b97090c2324d8f81c6081207ec4b901f9357e35286dd1c41356e2d08e40813b1abc2cf91a08083010404e4d23a3fa0f6c0004d119c0a15347484cf980a21082658d19d09ce46aa64fc63d0c652f5e0d490008ebf1d2494c857f0ebe373a5dcc599083d1dd61be87748ef713543bd410980fa0ba40844b8d85d20a8256bc4a907652b1e1c08ac584d20a1236bc59708490d6636b86d906b22a1e33e852e946715743694a1385de195a482c6a51549068e2b881a291ff0aa416482fc91f703b426f48f1894e3c2a3eec0150fb920760ef81a085a3078c0ae41a984260a940d441bf85a206fa3eec029081d076e0ea8f1281ff03fc0ed420b81c6082a104c15d02b602cc00a80aa837f06fc10447c383220a0a3bec3971d4d) (ReplayFast.packedGroup 6 0xbcc6ef4de98c723b42542c6a7065a3d723f8c3fb0fe219cc33a8a850bfd1f8676187e09b6f0fb471785cc90df1544437457d812e066c0e184430af9369e0fe85669aaf025c1614c2b8e0237a43314b9b847e0c441c5834f23120a32437cec310dd028688c910d0ae64162024c0a11b6e012420f4b17800642aa3f1c7e31c0d2bae0e981b304051166001813123490c2600180970f6e0c2418c859b038601ec2688dbf08b2470c0138ee68bb7176c364410182020562235c46b1e692a5e2f690a4912b22541a647c7826a1f1c34e8bb8952304d43e3869d08c127864f0834c93ef14ec8ce49e18d3a19da44cc58b113122f6519855d0d1e19da17cc63b05f111762b8845c912b1a7420f487f847e1f1a43dc5472035200609a921c8d5b1ab431d8b1689f313e481c47038a7e1c0a3dbc09705891e1e3ca85e71b4d19fe09a8bb90d3a0d22329c5910bc514ae27c903689c701447c944239d1a27dc548430193c20ea454b409d8c7e3e8c18091228107168c271404b8b764412016c1ff15d61a44400869d025e21fc1c6804b005a107c5dc83690b1621f41238245014202746358c2b145a311c62a8ac107ee130c2cf80831fa6458c7eb409d825e21fc1c68aeb005a012c8df83bd04461a740978369084614cc20f858b048e194c198809d112a30742959040813b130c04e4653989a307c26186528a571abc36487ef0f4a1a6c34e852b2276105c22183ea813b194c626809d1881194e3298b9b183a1ac490f46538d5e027490f8c1e8c7f194c8b08f968b5f130c2648c28805b0e34097887d025e21fc029838d237e0ef457583310c7e00b4054840103ea079e55c83ab144900b6097887f00a60fb4025838d237e0ef457586911002088c198869d0c7e079c56088bd005a3bbc0fa8c2b145a130c04184770f0e19fc6ab8c7883cf0e34097887f0c7e46fc575869d06620ef402983ed0446154c43d83dd005a3bbc91284c30f6e488c2d7859d0b32479404081e690f73a4443d5225972e3a463588e90a447154c7488fc78d622a741d58a0280970e3409791bf077a2bac348880110fe088c198869d0c7e000c5cf8c6100961ac41f68053005a100462c8fc71d222adc299831f0756288a7e3c12f071a21f2025c38d15d61a740978331000646fc1de887f173e1a444008c61009600b47778c210d62088c21185331f8e385462c921f87ee3a427e3c12f15d61a745dc8a2307562ada025d1cf04a2092c029804b1842316455b8bb907ee288c0418fc68c7f0cbc57541838806165c0c144c18c7e1304330521d8b32109287bc10f20a9425688290f70c5e4252465d2d5057d01ee03d88ca96a72d841fa8b52a08f1b842f1501f8d4a3d0c7904fbda22e449c214912e97c71abc5f145278b221092292d13f083d13e627c85290a4a43ba27cd0f10a4e43f227bc6dd0d3e13e427b802c921f243c80f8fbd08de411a73cc1d90bc518ce36587ef0f962c5c1528632968f1ab45a34a319cf20e8451851c587522e12799cf331ed5033e0b180cea24314e4890445f8966117a3c1c07d0f0533be66c83f919dd451605980c709c10c6e18d8a2e9c5b450c8a28e2c8f7347143dc8f2c95db2bb42a4c54d0a913fb68dd856a877f438c1df907692a33f04493811512a13e1e1d489d89b170eac5584be19f0e28b24b0c3ab123d25766c58be112c214e44ae4be18a7615445f04d8b92b62f2c2a38bd295bb3fb47d840ed81da13822a4c54915b916ee6c585ba8133164c26a86710916037c04c521b8d3a13cc27a90410f8d148e291852520694866348869b0c4902662458099090d485e04b8e58a42b179c6fb52138326494493f51f7895a13827f1c243062a111433880e105892a267a081671fc501e603c82bc8fcb1f945448a57021a2da2710c233048200b24a9c95323ee25224a9c10d021e2c82494c9291c42043c0868b6692532684494811512a5483e1d78b06971f2e3c4e452079836152c61051f989aa19c28fbd1f7143a044c48e51f7822a04344b34a31875228c28d6c2cb04221d7c47f4d918b9a46c46c85177a2ee31b28d5cc0f074a28928bfc6910d121a5c34e81c8a2fb2cbc1d48a2aa1371a6c34886970d3a087496a8b8d0c49372659183a9143d14ae35784eb0b3e1b246e4852a97c71ac43558be29807426c35e8c029ad334dc6b44ce5899213146724fa1823e04b40164ead81d63e8247fc2d723551e8635a8eac88b7116c3d040d181a223fa7dbc6ad1f6d1db60ec876c9c4f126c71346fb83021bea8a7c2a322fd0c8e0768322a0e707548d64eef8b2e41ca40ec39110393afe18b82be829b05940a6465d8d8e19723e8c58b0fa11e7e90d92591d7d0386070879e8933126477750c18d5e3aaa399c0150e651976355865c9957269c655501187b20f8c20f4e25861e1dbc245420fa0220a2a06ec0dd041d05fe0bf881085cf01341ed847f081d07760ee82e69c3b38748604dcf8266048c26747f187f6152c6e747b78aa63b7c3da87b70f7e1fc47128df69c2f1b7470b47d389ce1f4a89cc6391dfd16b62d691388dd7168c3754de7880602fc22386990bee2ee43eb8de6a03705247fa4dbd83e636f48f04703a4721c0a17dc6af05f500f60ec803c8eab48e48dc45838b061d542304ff38abe0c7a58bcb170d9539a62148e689c9b0fb47f9471384d2393209cc139081d)) (q (ReplayFast.packedGroup 6 0x47447d987f480b31dd473a86c7047e0a8c19c8cab0ad641c4842821102e2445c02c803f069a08bc12d8741209a48a447f83bb21fd05c63638cab0ad608fc3ba8e7507da2f8c4d48355002a00a40b88fd681e30fe41fb898a80b300fc35383390662426c1a0815b2132405c8268075042603c402c822f0e82146c1f783f11fb5186e2cb8789090e0c3c04e450da4ca41242cb823f1ede1dd43638def0d4e0eec4d58895026e0d04267850d1f6a1a3c840450d8b2e14342b6861b240a00043c48486a4cb08fc96a8275057d186e06680ab04ba1e2430d809c9357412411f8def0eea39d41f683fd080a02a47eb82630a2a26a60ad8be306aa15642a189a9168626aa1aac3bb209a421487f835522ee3d345d24f6f862a3dbc4654df5847e37d444e4fe78d4e41947f352639956497e2b590da9bdb37b41024f7b87f20fdc60d497f8a8625fa4a7cc3b180e0ebc5cc47538d4e253c7bd8752853b0a74142525d8d8e07fc7a1525b848a01441a752599dde487a0e2c4ef038940e68419038a43f0cbc8d791cf0669429635886c90fea1c043f787cb1be617a431e90a7214a327a543c149150e36b2128c391066a094276ec38b0d3a13d42798b169d772c841d38ab08bdf487c76e8eba8afb0fb42be44ed94560eac55f435b874a297a16bc63d0f4107163b281491b5a0d6c10882d7038a1d2428e85ef09da147a716c63d1c59094639d8027162d08f609a87c71772094411e483b90762cb26d0c2451b4106c60d88474a243448468485511359492e92589e89aa316046a852578216226292acb110a962c32701c3a914bd28e670183a914713dae34786991e49059e81281671ed547168e28ca8a4a72db41d08ca2a23312b432b501d809e1092608c3a118213a7e88c8e9e9197232c1434c75a03a31d290ed21d18212ab62a68aaca3230ea45c54a6596f60ea45324999a3222662928c31d051a0a2c10682eb07a140e609a903888b304c4122823508b115261d1854882630d1c1a781310669116622c83350691493e91c8b28a49b2e541d18a9c9f5b3eb48a78a82a4970eac5415249874e245a923d181047e0c5418182c5050e0a141c88190a48748c4595423d847a3b4279ac599026a2cec548846109ea3cd2572cae50756297a920c24719a948ce3fd918125ca000272fc39f1beb06441464aaba5aa397a4b0c961126d17061d38aaa83bf077c2e04c15982a0e8c55f4301860248cc6fa49d1a47e2a0c1d489d0a47f0eac1d389e8a47b2c1c1d38a9c8ca3194470c4cf387ea33ca91dc0b504ce42d255cd23b157119461dd81ed0786194442c523b8746303a553c3a3154d48e61d38ab8a44f409c5da46078d46181c9135063a0c6040291bc3ff088d48d6023862a9c2709a43f985f31c260f6477a435f851a0d7c143523386720e9c180423789ea08da7f9cff31dc548c61d38aba8d9b1b345974df5875627f2366c3a7157d08de12482370151067e196812f033d0cfe36687ef04521d8c6fa833ea45b130c4d851f7819a47da80dd1af20350b6616c800084d71b0c328826b0c4929362a68a4ca45712b438b52278a161a7a26bc67109a3135c26880caa44b12043ef51c9862a0a5c36e86711d724722566c9db1599488e8ab8c0ea43f0e8475d49db874a0e8c4ed4a4f874a293a711c3a514b126f64058a18933326f42a589988c07388c301521d87462aea90dc3a11715480e2c486e2865702cc1955087874a287a16cc2d92319343e1f6919c955b421c6874a1994320e941d58aaca3e70e8c55b51af826e46ba7d0c59709e63b447d08405084947b62cc86991b9e11828f2c4d30195363626a8d8d0ef533e667c846093631aac2d091a0929715344a549a3936214e42a389a2a3c70e944f84acd946e0eac566437b86f61bfa17dc5a305f5476e60a83a1165d47161d08b6ea35f049405451a5874a29b2886c3a9170d28968868a24a2c7446451b5161874221da8afc3b902b1455e1d08b28a27f088c3db4e9f9d3e28da88cc3a507522cfa886c3a9165142ae8e28a6c94d30e945344b7f874e2dfa852c1a90cc141668419036a08304d484190370ced0d8e0a483629ba304bc6e85039a06e1182271c3110f86238a235c4e3012e11aa7d9c63d18553d762c987fa8afb166c2be421d843a0a7a1a5c55f06953cbe7d981671e5d3cde76884608497107c44a84f509e6092c11c80a886270c1c18980ca907f457c863446f816e031c101446b8b3222cc23084f51dcd11a6235883f08d211bc79b4ee79dce070a271c5991166118421284f509e63b9c2714e098b3204d4548921d0cee014c70444e389c6103a0edc2890eae0a120abc15703b5149619b8f5c81bf1a648f1409f81be027a001c0030a491e0e001878280f7000c03d44f7800613da81bc003243538860018e209f43000c7d04dcf8006373a756c0031d59077600181dc81fb000c07e4de78006379a6dec0031b79099600182648697000c1a5501b800646ba28bc0030a2d3f5e00191da9fa7000c8f947eb80061faa267c003099d1c76001871c87bb000c1ee4d99800636627cbc00323d91f5600187d48213000c08441cf8006073a39dc0030e753e4e00192029b37000c6cd433580060cd2060c0030181018e00180628f57000c3d547c980061f2279ac00322ad032e00180ca9da3000c89f474b8c4e1d2c3374e91851e) (q (ReplayFast.packedGroup 6 0x108427284f30fce0ed41a980d304f242124e1cdef02b641342c88c450292270c20c801b224e0fb4534c3b507c610824c9cf3b0d921fd42d38c67095f12bc43dccc3198e232465144af9e761b243fa85a71c4646944648a6886b7164411f816f1e761b243fa85a70fde1efc2578dff22160fb444a810b0c360d6c6428c8f1192322a1adc6c90fde1efc8858ab110f60d6a30dc591047e225409b86a510c202ac12e861a90f721ec4c94ab18d921fbc3df8dff0fea1c042d38e2d0cf6353443d89c48cf718ec73491c6895f16446f7815b1e761b243f787bf0cf6329c66591110832006c90a904507da32341d984af15ae121a54fc69d243d1fc62a587f0953b1abc6014a978d12426a3f5c0230fd50306060823da10608f2548d0831e6929362cc8a9088b7163422d476d81d61db24fec5f5246d27ae2798eee8ebf0b2c3af413b865a04ea1acc6bd06b11fae00b87ea934749848b4498790ca379a28bc8b10a2d25ee4588fd291931ae454b41319b3604c21bac5e91bfe36948858d1107da088c2f58b4a82af096c0ab416f8d4a0dd4363816f073e436c2b68ed5052d08b61d083a7153d07161d08f150fde1f2c3df87ed0bd237fc6d2910b0f7608b47d683ed04460cec2f587e7175a25ec64288c9038917ae6ab90cf03350fc61f885eb0bfd0dd60b783750f171b1c1cf925e86eb05bc1ba89d28deb27ac4fe8e2d14010dd60b786c7073e39d43c58ed5120909465ab8b35161638b45ad416f90160e2c10e82510d860cb413491bf02de0dd2155ca4d0a9614fc525425184a2202c10e802d24b9094610e880b03ea08744058da1114209442fc802d130e3f1c4ce89a30d921cd43f781e704523eac72686f4843b087419686c310160e2c07bc26906ea46fc07b915f06e10876405821d0a66261c1c5813f055628d60fe8f1a843b202c1c5821d0d8e497a10ec21d10161b1c09a90830b323b7423089a983fa15b210ec9871016087407d81e713461cd44ce40fb871617cc1238fab0dea014407d49a39b16287209fc25b027e056a155c2ab075624745018f1f143d0aae4978ab31e3e2a7210ec80b0556228410e42ab87161b0c1968269237e0dc41ba812522bd08764c3899d17c61b243f787bf043a088c1238da503cd08764058edd130e0e2c3538347069e1a5c19286910d360cbc8d7821d0556079c2008faa85572f8c4c3899d10160e2c30882ab1be5267655e83ab14510aae4ce82ab211d26765f186c90fde1f2c3f68abd1e9a17a43dd803f0fce2a74426892f038a2aca4c3cb9b1015146e1c5887d026e0c4428d92d51be9202e02c880b0a66261c50c8af90d3a0c7c2a68414930f0e4411f881d0eee25fe2a68be892c7421c604480b80b2258c50c87892482202c66a8ab9249a088c3588df292c701641c88e75047e20743bb8a4517d246ac39acd110cea3b2a20acc0707462ac2090c963074a247202cc0590e6a28643c48121082a14cc683920b026a40dc845495d940a0eac54f489d95920eac51a473580b23c6c4ae80591cea1dd444e8be30d921fdc30587ed06421fbc114873518b230cc4b78ba11882467427381490a5e10a42e6473597c61b243fb860b0e6a1fb43f787bf12fe261c6ff82d31862259c5cc81490b9a10dc0b642d38bd20b4a4c3cc5d186a1fc44518db7184d25fe3df8c45185e30fc6ff8ec307da17347178c1c92bb016473a8775113a2f8c36487ef235637c45f4489d8d8e1e2c09a856d08d51e2e5f186c90fda0c843f787bf235629146ff83ed0f1630246068963172a3e4443d925718151e2e1d28a231406287c48e8f911f86495c43d405980b228643c4812113561052090c6c3065a09a41be91bf06e20dd4090878a882b28645f186c90fde08a420a8ab90be6091c7d583ed01822274603919d181122761d18ab1233a2aca060d083018110565f186c90fda1fbc50c8f4d1be617a41f682230f8e105460382d31811105650c8be31e9a0fb46f982230f8e17a436487ed0fde0e8c5588ab305a7139c16984148f13304c1d18abc8a1b15644bf4059847e3dbc02c44179352301202cc7751cea105c286878900b22272286d1210a1a26723c4cbe30d921fb469e895d0f123dec7a6495d97c611f636487ef0452309c61a8df1022e351220bc47d0eea2f8c11f8e75233221fc82090830f8e192c29983ed0d961fb469e841716861e266349177122631b220bcbe31cea31dc613841718cd11f63ba8be31cea46ac522847d1a222fa2286c6c7134625747aa898688fb08fc7b7847d0a1a1e22522c67b182511f623e89ab8ab2150c4b4467b874a28a223ed1410b2239d48d5877517c608fc33d834d112a0fb47a6841708f919ee3ba8be30d921fbc3df8e75021626ac33d447d9352323220bc6c90fea1c041fb8dd9098a11f431c84171ed126ae8a08e7523561dd488589a9192242945d649a9874a286a33dcbe30d921fb43b287ef0f7e26a433d8102935329ac1d28cc48cf719ec4c191111fe919ee1d28a45124a29e452e8df7075e19ec6d6498b84ce0c1c14148618122218244ec23f10fa2bec19788ff01f60254161c2c5113a0b0a47fcd570f6e227618382a08f132bec34b87848c971a741a092588a372bec11f8283032202ac44e80b522fd022e23382a30356025c7ee803b0c96022a1f7c08721b50d565c6862680b34124932805882e3) (ReplayFast.packedGroup 6 0xbe2008c4e70d62004217cd1430fea169c1d1835b182a232455d408b811614c412382f90d62459c23283ed0d363f143ff405d9162119434d805c811714c402c82fd05f202fc8a187f50b4e1ac400d86c70ad634442bc8ab921b60ce48a187f5047e022c1a98231073d15e6205857919e6445a045d0710f6e022c13a8211210915e6205911707ea33bc4648ce285fb0be405f91430fde08a436385310af20bf48b383ed00660e941d1919d13b10bf62bc82f90d62344455c42f9817e450c3fa870100361b1c2b5853100b217bc17c823105f9185675087aa8bdf15e400d84148af314c402c92468a63006c3c544a39be617a47a682df84460fb42f5426d85be09b21cfc3a514be296c52c863b18550d6e1d18ab285f3342468282f9168e1ab412b8ada86a7450c3fa87010d620e94493892312420be45a386ad1be6245c14782f304460afa17ec99b133e0be45a386ad126a095e14782f31df104161d283a313ad02fe78a801b0d8e1b243f787bf045215ac05f8baf12b22ec487b8e05140a2ed40828bb11e2a1b243fa85a70d8e2edc4648033177502fe00d86c70ad602fc082c80b020902fe00d86c71e2a1b243f7856b0fea1c042d387bf04ae324c6528e0519460bf419c824706a632a405f907086a7091c4668465248e1a6c02e889c85fb1b1c082425780363c5436487ed06421fd42d3825712fa260427380118bda004420c861906a61c3212bc01b0d8e15ac118c149037a413202ecf9f00b902fe2f680bf168e18ec35691c7042618cc06c82fd111608c2125c6a7052d08b61d28a02838b0e941d189ce82df0e841d289e682af24841d4894c817f17b432282568037006c1ad816f0d8e055c1cf81c5049608b425180bf1761128e00d81c5049605bc363835b02ae0e7c11683a1161e02fe20c80bf076a431a116c4a3045a2c1a251c5ed0d8e0e7c79d86c90fde1efc35284a30af214c41d08eab0c862ef22bcc3ed217237fc5ec84191d8e430c14b856c8a631f2c3df8bd91b4a442c11185eb177d128e3e587bf162636946ff910b04460fb42f58b0a8497006c0ab8578838b006c0ab816f162a0e845db415786b605bc79d86c90fea169c3f787bf0d8e416409a80c117720fb45d28dff176a21844bd8aa68037055c1ad816f1e76006c3258fad0d921fbc3df9059026a03045dc83ed1bfe330c65185ed1d56190c664401b8036055c7d6401b803607142f6815706b605bc79d86c90fde1efc82c813501822ee41f68dff15c643043218c6c838b006c0ab835b02de3cec36485ef0fde1efc82c813501822ee41f68dff15e1006e0ab835b02de2a5482c813517720fb4637801b0183091c060401b80362bca0abc35b0b3205bc79d86c90fde1efc3f686a50d8e128c325824b073e14c418a8033038a17b430a84191d56055c32189888c2b328c6d2910b04461edc64241c59e761b245a081c5198514c6363816f1e761b241ad84a30c96092c1cf87ed06421fd42d387c3064e20ac00884e50c2a232420c84eb130a32cc0a485310b3a45cc0ce8175061e056481446159952185c30a482b82de3cec36487f50b4e0d6c251864b0d8e092c60887c2849716643fa85a70fde1efc8418135047e25ec12580c107da37fc43d464b9e761b243f683210eca260c8888ca719961064543852f0a6219e475586e519a5128e1ad859902de3cec36487ed0fea1c042d387ef0f7e1a94363882b0c960e7c41d8315006621fc2f683a113861064860864312aa055e19087650d8e05242978a8709d6128c14b815693872db44c9913f1b49264e5b6910b1699055e2b681571e3d20ee4c986c702de3cec36487ef0f7e1fd42d3870106b620ac325839f1076471430b89c290770e842f687f50b4e232441d90c0938718548e24617968e3a4435646158bda1b243fa87010b4e18ec8e386170c2a176c11182430852358c671499382de1b1c79d86c90fde1efc3fa85a70e020d6c415864b10ff0e84595464ba106416409a887f047e25ec5dc887d01820fb43258dff18ca264c4648c689327351c671863b1bb120ae1ad86c710564b244bdc59920b204d4229904290570d6c0b78f3b0d924b243fa858702de420c82c813510fe08fc5dc887d01820fb43258c6f003633c46a291871b091f0e59c8b4111922d1233dcde90cd912be50a8a0b119228421adca1902de1b1c1ad8315095e090c16292471cbd12be10386c706b612bc1cf816f1e7620ac33d82231be6488a33dc315058a24140c88194895f0d6c0b7924688a708fc18a82c50b2224141dd80012466114a1adc6c7095e0e7c1ad816f1e7620ac51e82430d921fd42d38a390c2f17b45a3863b0d5a0a3c30b82f3057a09543e144af86b6090c257461b9bde25ec213869b20c912be45880bf04761114204901a86b705bc79d86c90fea169c1ad861b095e29ac1d48b2c8c371b1c0b7835b073e3cec36487f50b4e1fbc3df882b1b4a088c30d8a39238a10647db90c704aa0ed400c81da8c371b243f787bf1bfe1fd438085a70cf628e21adc16f1e761b243fa85a706b6218430d820690c32fd45f88bf311922f6230dc591047e3cec36487f50e02169c3f787bf174a37fc88583ed112a04dc4c988610c3602ac0a180d309e60ed24c9cbc70cf62f0a1adc207047e37bc0ad816f1e761b243f787bf0b22264c1ad90db209a270c2f48dff07da)))) (q (q (ReplayFast.packedGroup 6 0x22411e8197001e145c7d683098612185c73a846b16f50c265be8b6f16ca139c72240899f5a08f40cb800f0a2e39d435883750d961fbc1148089022e0c22044cb6b169a02245b7437596be2d2c0448b64847b3eb411e8fe3001d0c2635886cb0fda0c843fa85a716962d340088b54846f0e9437a419780b208dc0cb801a846f145c007805900360c241f883750806219436381291dc604644f582368113131c0444375964e16bc04443098a2e003c02c8309130e0e9435886cb0fda34f44fa89f11d822802184c51700b208f41d286b10d961fbc3d289f513e227b46af8dc113e508f6007803f8d8e00ca007c059003608f418483a1001e2db429c8b60801f1ac436587ef0f961efc0b085e9168645443dd83ed007e088c1ba853923a62d3400785eb1e510dd62a18b5c861308f402c801b02c20c2428b88770d621b2c3f787cb0bd23d346f987bb007e003e35886cb0fde08a43f683a510ea20a400789f086130c24911400f89ce0fcc82a800f0a3d0c2611e86b100b21b2c3f783a10f961efc1ba8fac847b006c02c823d0612065e0fb819686130c2429986b10252166421282f987da2d0c1e0423d85f208f400d805903ee458217cc23d0b22006c2af86b100b23d341f684250252065a11ecfad047a016400d82f90a2e2de42358b848a2f0e8402c42f987420be41f8c8dd07e211ae264808885f31ac46f982230d961fbc7a683a107da17a43e587bf025217ac44c82f92216264c5ab8e53169d0f062a185531a7508f611e819700b10c261d083a507e214fc4f8423d80b2006c7d683090a661ac411e82231be6455a184c12908d508f635886cb0fde04a418487bf0742455c0d8d10b163d016611e83c100b217bc0d8801b0d621b2c3f7912514320e4428b44058c7a37621a5d05507da042c2bc84268363006c448834a8133026474d91f9096607bc132405980b2328c0d88c97047a1ac429c86c90fde08a482a810b0a3a006c30c8acc80b308f450c86b10d961fbc3e587f5168606c41e080590a6234442028c988a630fb433d44059f6632720d8c51d078208f400d855f025e164423084251ba21ac41f684f309ca04bc3658b430fde233c51b8caf036210147d08acd04723f5a0d8c7a50c9a322422581b12291147630d823d0d621b2c3f787bf22c617a4298851d1c0a2cda33dc3150ef6135433d451d8d621474365453184521ac42988b3920aa2cda30dc3c1003608f430d464b8bd217fc77e851e8c371ac42c8855f22c62d0c1f684210d2a241228bc229049a38541a783ed021614245f443c1847a286411e8963078217bc11e86b10a2e093465086c90fde08a430d888d0d362fa468784268c37328436487ef0452042c82a8be88af31a6c4464517803610260978a19066b145c458824d0c36223459d840906690f063588ca107821b243f787bf0af2328c7028c928af308f41e085ef0d6232843258cb70af21c0a325c6c90fda1fbc1698be887831ac42f7823d003604bc650864507822b32322c01b082f04bc30c43c18d921fbc3df85e916860f041f68223112a165c88584168c330e4443e44ef89de088c192834c8bdf08f44178b1c8af3168c6644531864e0ea43f38e8510e914763f787bf0a1b0cf46d244ef8bd21efc3f38dff09ca1e6a1ffc3ff066908f611e835383ee006a02cd12500b108f660683530d6208f464a86c90fee182c363850d0a3a00cc27780971c7e139c3ad8ca889df13bc00d451d80360d4c92086b1047a325436487f70c160d4c2868fad18121ac436487ed06421fd42d387ef0452045c0088e751915143636380330eb63262277d2411f59128e920801a86a71ac411e8c95181a0d4c36487ef00b308a402c8c971946045c64440598f7e1cd402c4353992a1b243f687ef06a63eb455c841505a630221a9c6c90fde1f2c2518097192e328c2738e3e847b328411e431984460fb43e3423d803604a435886c706a60c6411e8033190e32f42ed863d198108f62cc8b3b080608f444c921716790c6618c8cb686a71664352801b0d8e13bc0198353080639747f944ef80361ac436487f70c160c6465188ef19910d4e35886c90fee182c8d9875b191d0c6635886c90fde1efc2cc81290d8e17a46f98b432216088c1f68ff30f8e226427284f31f5a3b1490b8b34803713bc18c835300360e9424b44ef8a1a006a257c5431319125e2a1891e87e30e9474043538d8e006c299835319560e7e2cc903886a7360418cc559003504c633f9083080204c2091c13302461f5217ec0b5063245fc15f42f9a2162d420e2c1c512b909660b78cfb1611095e31e90a711c23c2424b8660846325447e0899e8457131423b4225829643720a3cc0507462aba05fc63b1c0d022e003800080b3442c641401b803601645d2401b80b2311400d80590d8e15ac118897280b3022c92680bf0a62016479d86c90fea169c3f787cb0452022c00d924705f208945ef814717b50896123822512be43dc02e84ae844b17b486088c90c8630020a3c6ad04ae3cb205fc0bf0a62016479d86c90fea169c3f787bf0116006c17e9247028e381455341479e761b243f683210fea169c3f787bf12b622044428bcb179a2f3c5508df30bd20fc4860841904560894322861904b21d2428e84ef028e14ba17ecf3b10c2344417ccbcb179e3d145e8408b817e0bf429880590116) (ReplayFast.packedGroup 6 0x4fe89a90a90cbe44ba07dc13f01f505d629490c8827f157409740fb871e1b6c09f80fa82a33de486a8431218d04fe39f814b005a0e3c1c2813f0e7e463c1d991bb0d220d1c1a482450a2a45e411c40fb805a146c572802d0e7e0e3c0ba83d1231e03a41d9820503aa03ec231832d0d8205420bac73f071e0e14016813f03ca0ecc07dc0fb12e9041e34d83ea81f72e9c0a49029083231c207bc10701ee14cc0978caa81ef0e2c0e2856b02ea03ec0f3832d0d8603da0f3c13f205a08b40f38d0b02922f4a116c22d1341079e11b814903cd08de50b823717ed079e53082371a9107160f381c4847323e4818863b0c7a35344e2814917f508b6116896883cf0e3c39f874f02962e6c126823d03ce438c11c863b1a8509360a58f9521c5079e2738ecb03cd08f611689608473287c11bc10f046d08b62738ecb12dd07161c281c5045a297c4d6810f0e9e351c11bc3f91cfa3812116c385038a0e3c09f822d046e28540a4873f14fa052c40c8a70846f0e140e2822d1bb61e542c2838f0e9e46ec34883470446221c634422d89ce1d3c76589c0838b3424695899f071e04fc5e881490e7e052c68f9032820f07fc1c681c5045a3d0c0838d151a7e139c7658ff91add041e08385651e86132486891f721ba18f47fc8d2d1aa608dc6c441078aca3d0c6cb8d7914f6353c69485a321b20cac8b890d1098633fc11b8d87020e0eac580423789ce3f7a116c38d0aca3d0c0ba41c5871a071436d42258c7629ca10cc90908523db20f2c0c9245d07161c6817d23d5065e0f2908901920f0a0bac5bb044904b60968c1282df463c037412f871e1b6a096cb9b133904ae2c98e3709aa1dec73c922082071efc3e58dff1f4a42da00dc7b71bbe20346df821907ba05d4725400f8036003c081810586a6006c0078bdd17d614fc357808317fd026e17e809b2385006e082800f003607dc116411f90ca04643fe811f025a1f52083c1071162093470a834702560ffa082c16f025e003c00d8105249a041c093822c820b05bc097800f003649343228105032e152c0e24105820a07165d983a5103a28320cbcbaf074a207450441058d9e1fb43f78197020a07141d28a0f14161abc16941c5976a3c541698bb0820b025c72287d30cea04145ec4197975e2f345e583a50d5e0414504416f832e0714097800f1f5a08dc0b7823d176105be11c86c702de0e840198308847b2c245d783a909ce391450241c58036003c09781970806165c0e28fad0252066c4068b3b11323c420cbc197001e154c11b4197825e003c36787ef0f961efc9138fad0bd237fc6d283ed044617ac12c412f801e08b40cb84a3025d08e611b92550a960e845d7423797660e845884197801e065c5ca41c5838a08dc12c422d845a2e52097c239001e08f409781c4847b08f41d28a0d140e283c3f88a08847b2ecc5d68bb50fe22eba097c645025d08e6007924d00362074097c12f001e065e1d08b06825f003c5d68bb517662ec478a853f07ee3d32007c00f0f12003c0978a448263152c2e6412f80362074097800f259104be007801b194e07dc0078cbb19a61ac429f8082822f36bc056810b0af9041e126834d020e1a6c6744107849a22c41a68fd70d36093a082c6cb0fde1f2c3df80998bd22d0c16f8da480b347cc60640118d46385a007c01b00b2003c08b853300220264083812f24820412097c533020e20744bf40998036016400781170022026409781f7074a2fa429c8a1e825f026429986b1025e1b5c1f68b43026214cc33b84f50d3a1a5434786d70d4e278411c871d0a8623b204cc5330d8e02647a18107825e100c36b4099813215243588099155a17a48a8822316860fb436587ef0f9617ac1d282aa813314cc358812f05f21b5a008c059022e004400d809903ee041a082c3a507463a4c0824107874a0e8c2a189d88133004408b80590a92026408b8533001e006c54884088133004408b8533001e1ac402c86cb0fde006c04c810703ee04143df83a5047902662a485330d621b2c3f7812f0132293c2f484ef22a1026629986b1078209445264011803601640078117032e207411b880b01320e940084237825e0cd20cbc00f022e14cc35880590d961fbc3df801b046e065c08383a5143a08f629c823d1485041e09789e1020e09461118d64847b3bcc52c4237822e003c02c801b032e0e9420b82aa822f045c007823d04a22864358823680231ac436587ed06421fd42d38a1f0022289a128d1ab0d621b2c3f687ef17d20b4c4b1423d801e006c920801b00b2003c08b881d0d621b2c3f687ef082a2ae4169835a846f1b2c3f78229049a2fa44b1834b233904c60fb89da820f04bc083869d0d2a1a3c2c8855f084a04c47f389da8263157c70441178036003c08b8131081106fe3038460826304c40c48a90822f045c007801b025e186450c419780362074007411780361ac40078117103a2ae208bcf4d063237ca007c517001e016400d80f303ee0e942a189f081e7154c2a18b6a8133150c617408981e606fa007c00f00b2006c0448117032e145c11b8db31fc602620cbc3530111045e0cb86b100b21b2c3f78229047a145c1288a31074a045c4f84251874a27ba11ec059001e065c28b803f0d621b2c3f7822904a208f47168b73022e2da211ecb6f022e2d92044c059047a022428b83f08113)) (q (ReplayFast.packedGroup 6 0x49c7ba88c083bf41d478e40d381a6077c25b8f750765077e01d80d307b219fc1f18245005a0eec082900503be0942122c07f07c21162069c02d07760914000803b1c66034a122c0d30076091480c868b2375091601d807f08b200b408283db0cfe0eec8028245248230e41a983f921d5091601d802d01a601fc22c810507b619fc80283bb0ade021c7708e3281a700b401d80d30e9e1b6c8dd85330d222bec1a383490446042c09a830683bf163c8b9844d0972077a117d177129e31d410984e70bce180c282412788b2461405d865a81a700b401d80d3024e041480283bb005a041492080010d4e084433f834b21d5088626d82210171084610886e281a700ec2b6822f073e00cc20580d305be02e2117c56d09b618ac066824e824f00ec1178245024e3432122c03b00fe11641ed84b3048a00ec03f845907b619fc2b24307957210543c4871f028d084e1098c4885cb0064015807f09ee464a117c03b00fe116411783db0966091605c84dd01ce034a117c03b00fe11641ed867f0acd084e65f8c08839343ec18c90f282f334ac47a8d2681733ef405c9113085e442205cc4350856448a01dc2c715f61a6c6e5803a81373e1487d843121e500ee1638afb0d2246ec163809b15f61a5c7ae82c7047e00ec18a8e7a80770b1c43e810b05ca08fc3bb802d0776102c144800f069600ec2dd814b223500ee57d832f0d221a5c34e887d047e09140b086a70672184405c803b20d502e60bc80b9039105e60bc898a80770a8c1838f1305423f3c848803b042608bc3a0857f24521c24714876920f209dc7be40b98b020a3204dc2c715f6026c01682e5048a0cbc05c823f0eee21f408583bb0512003c128c5651e8616e412890fc851345dc802894f05120fe428487950b6a16143fb86c90ce617fa04dc2e5058e08fc3bb8afb065e21f401683bb048a003c04d90050816136c1a590e702fa03da1a9c00f18d50a26802854d129d09161228d9e84db0a341368288817302e422d80210e750d3e874834b869630cc1fa83f919e90d2e1fb83f919bd059e0b390ac863310a487542e5805a0eec1728319058e08fc81e8335195642b219ac00f20090cb60078be0865743d4849862f22010c6617282c715f61a447f643098dba480a17ec5e71ef617fa17cd0050b7642ca172c2c715f61a5c17282ef8b221fea172c02d040d0b7e073824e85b71afc2b640b58d4e093c0c880e5016a0722169c73302b50b1e0168a188173116c2c680b9015109667938454843308644e442519a6e35f46b4859f1aa5093e39c80ab00860d3a0e4c1c9057909367999024846b33cc68c421d9a2e0fd467841b78dbe1b740008d23036d0816205809c82bf14540af41378ae63e72097c62b0e8a0472069c24d01a504b62368d3320050476102811d087210d47d1411d9f1e10ec889404f9c8e0472016c12d071600b4027834f03ea391a096d189005b013c0fe804f005a07d41c7812f0ace04b433f402d825e013c0fe8565005a15b2097c12f009e04dc0fa81fd03da0b947194137843a013c1108a91026e0e2c0fe925b058d088610890390815087602781fd009e20040fa8cab040a013c40081f5195604dc03784a901a5081688b912f086e3e9a09bc205009e07d409b821d1b4e0e3c0964137825e04da108c5990b36102a09bc205009e08840198211026a293409b84608423013c0fa82108443081402785990b3600cc2054205840a013c0fa821d071e19fc6d3421d9352013a102c205009e07d4097838b0cfe084665582e50ff5081602785950b364842027c38b009d04de34a84f300a61e1420740fb8bf6189c11082e92231013e027802d01f6038c09b413ba3ce0f42096d1bb0db61a4428a8348824b17840a140fb809e03ec2c8825d0ff503ee02780fb005a38640eb831d1bd903ee027802d027604b407d81ed024a08147d390b90ba904ee027802d043a04ea096c04f005a15b407dc04f078a03ec096420585a607b678d822c82a7165c246413b878a084409640f799da33fc69491591af1013e02780f7071604768c4834e809f013c72380f78716047402780f71c320c7414582eb027619bc7d7862a8277075c075820509a6032c1e180210275047602780f70ad60e3c483838524a1013e07b838d009e09641c6827d02f20f448df81ed1142047433782ef078504767568858809f0e3407b911501ee054c08e838d009e0d0c8ec81ff0efa0c7411a817d0516463436d8f4305b6093c1b582510ea6034a16dc38d063a43343284153871a0d24348839503da07fc2b2815285ab36ec6de4153a37e054a0c6c1e5076503de5cd80f71339054e0a9818c836f123c8c940f781ee1b1c0db8cab0ad60e2c86d42d3a22e3e9c069843715ae44ba163c40d09b60f6431542ab816a0314102425982f20d3a0dbc38d01ee1b1c0ff81b681db12a40764251865a1a9c542877f2309093e1458215842a0f42126c4bf10e508f64a1854515cd084607b80fb0716084211cc2db058e10a416a4237a1aa3de421b90ba842308442c8802d040204dc0ca87fa826f1ce40558137069d08664d789cb153a18f43ec41c79c3a08640e38f72842300b4108822d845a155429e89ae845b26fc2a28d3e824b136c09280af017a1382092c5971dba3ed423083fd024a2a7c58b4211871600b40f3c56d21b50716108875f1d49) (q (ReplayFast.packedGroup 6 0x15a41f7405d81c201743639262824309bc33540fb804a104404740d380ba034a070c0b5005a26f2069c6ff058d023665a8b9e80bb00b41be800e80971ac43f0403b805a00ec1c9800f028e01740258ff9248d017601d8393005a0cd4025805d005a0eec01d83910d4e034c11f8315058a114c046819117d246ac090825f07f2153c8a5840b1e6243a2069c02d00760e4c069408d8d4e092c70b800104be3ae4140867080bb012c01d8393005a003c8028c79028e08fc18a9181058a0a3c96a805d074a2ea46358c81145a1adc04b808d100e18e43a5812680bb00b401d8393001e305a027cc6322ea3032025c02d009e091c01d839300960174069404b805a0eec01d8393001e4014070814b00950386027803b072600b473a832c81a7003c0a340cda5aa0d5202cc12d08d2058c487404f80760e4c016804f00b1017e25488fa809f034c01d8391072600b4027828104fe09e402f8105019a0d340fd86910d3602ac00c8ef4819b0644021817f026a02ac0668627240a1c94655856b091204fc67f8fc91a51017e016803b0722013c13f827901c20d3490c805f019a080a070d189009f034c027859500760e4c01681050776401412f87fa809f086409280e1009e08fc3b980fb152e0d3207dc03b04320494070804f0ee608fc1a0876f25aa03ec161404f8432013c069821d02b6178433b415b824a086405a804f0ede00ec1c980e111e212ec0168391068a145412d821104c609d413391190776401463c81db02b5049610c80d3009e049410ec68f0d3213cc2528f6b095a188a10cc0b500760e441c9802d043a0eec80282190135087602780d3005a027418783bb00020bba10cc3d908de462a05ac02d001d013e016803b07260e441dd804f0169084614383230c4d077e2b5811c83b70a7c1958f2f0479034e01d83930722034c0ed802d00760e4410340d380760e4c01683910776081c082900501a503de07b834b221d076e2b6839e828f051c56041d59ace2b5c33441c98e7209f426c867082cf07542c140598296003c1dd805882b708644e3404f8636253c027828882572e5c1d78c04820f398424640d38ade021c87f4059a00a012a027c10f12ad00ee01d802d00b21a9c02781f70776034c8a58db306121a2c34b800108b246ec1a483db026a15ac09540d3805a016401d815b048e08fc0fb82d302ce041c7c491bb0d220d24111810b01a5041e1dd8105020d059e0ad8247047e016401d81f705a600b41dd81051eea041e8028107026a19fc7048305049a25da0adc02d077600ec02c85950d4e04140fb834723321a5c348914b0fbe46ec8028107881615ac655834e809f016401d81f7020e47ac083874f005a013c01d810b026a056c1a3822301a7034c1dd90b082b73e34083c04f029600ec016810507760be2069c94f22ee0fe4083404f805a3dd401d8105200a013c1a4813515fa034a0a3c3a3182d034e1dd80b5995615ac87f404f80b200ec0fb8f75007600b40278459017a02ec08286570169013e198815b00b23dd401d8595005a059c0a39011195615ac069804f01b5059e00c802500b200ec1a18147083a076c13387c8828f3da439182ed00763dd488c80cd049e00b408290050776026a069c3bb12ae43fa060ccdd046902d603f807d07762454802909480b300ec016805908b2077c082859b0b1e482c05a89151206236c48685a511cd016602c80c115f6460454b9246818300b401d81c901a60414802802b07760a7c0a383db07b20f7c0b380c12209059e01486271ed2188c1a38afd05b609cc116815b02ce0cac4e341c9a37602d43489012828f00b408283bb0cfe459c05a900518d63d0c2b2814721d102d636d91bb016a159a0a3c3f918710306060921c824f46a464040c18f12190c8f78b0480b3034c02c803b0056051c0608127005a0eec0e490b282f305e468f8d1c824f00b401d8059020a40143a7802b028e03040934147847e23fa093d17718ea2b2c60a82af0f110306069803b005a04141dd8f75200a03041ec867f1e86159487f40c19ed22bf4116856d21fd02d63488afc80b3049c06083e507b23eac01d867f005a0eec122800107c600ac0698059028e2bec11f881d0169051e1dd829f21d6441484a821d07f234740bc4059805a016443e881d0216051a093c0c107b200ec33f802d0776136c0828f751e8615940934147929e255c2a7825080b3051c2c7894f22ee051c2248c1500b216743e241c9982a1e2431d921c828f2b2c8f783a3182a01643c481470926302a093d00501ee43e2083c94f0426255c29d822e818300b41dd81c9000200ec08280d3020e049c10880c10e9e490480285bb0441084601d802d0776072400081070d4e0842093c6a71ed21f0410841078392034c01d802d0cfe041c57d83470692088c123810b024e09b416f83c90d1e1a341f542df8a660c1a093c5f91b62049a136c02d020a16ec80283bb020e43b41a385b318fa31ac111849f1901041e34e8106844315bc04391008393034c1f482211b621d3c01d83db0cfe0f9c015802d0d4e072457d823f103a1a5c05ac691016a09b20e4c4db0776072405c84430a66385c8bb894f15960fe41d191ef00b21e4c6054251a2ee253c63a83f91cfa0bf2110c3db007619fc26d85650171049e2b2822081a700ec01680d308b2008c0098021020a) (ReplayFast.packedGroup 6 0x47443f787bf1b4a17a43fa87010f962afc541863d1df6327c113870f0cc10b6e8e887ef0f7e0e9c59685e91b4a2cbc355863d0c6508f631c8e9c836300ec0d8415b87f2056a0d8c1b1049608f41d4804b0446209416d423d8096088c16f823d0d620b6a16fc9e70d62012c11182db8d960b4e3f787bf07ee1812025c03b0096207a157c3fb0a0d012e00882b300960abc093404b8076012c169885f0aae08fe11f894885a700ec36788e50fde17a43df8df704962c7a159c03b14490abe1cb83111cf50a2632687bf02c508665c08b690fe22d6a025c1ff00960864025846313a108661c083110f62080414683110b0202ac15e80170a3106ee18e8ac6809707fc01d8289078a00440258423215640fc15186cb0fea1fb43808d3d04320ea4490884310822964535854704ae06ea10cc03b1651012e02582d3075216445f186cb0fde1fb43df821917c61b2c3f68d3d0fea1c0414482d305660e9c1e282ae85670ea48838a470d961fbc1598a7485a700ec0d8c8250d961fbc3df81b116590b1e54583ab13e10ace3df910a809707fc01d8011144a0acc1d4823d058e21140258a1a856700ec58f894910de2c8210cc53304320acc6d242c7908a154411f42b38676192a157c3a9048e20cc41a883104ad0a7e1d48a7c85130c7409391ff03fe0644465413988c233e409c842085071af4543426d80762cba12fc6a1203d094635a86ea849f06ac4a9421d843a288a123c3a9145d08fe1d4891c843324942a38a5c8423356c74b89b082370e9c08d4163a42a058a0ddd10d14dd058e2a98edf09860fdc88585a10b4611c420d843c82372bbc56c87f115c102fe1fd8604811b1b1c10c4031866e1bca008c031047e002e05f816300161e04008920100024abc738400b817e1b1c0468163006600ec00580871f5a476c1368c18801702fc363808d02c600cc018803b1f5a004412386cf0fde1fd47f882290e02476c60c81bb07da109c12f86990d261a6c2fb811b001506ee355821102f2190431e80ad1ab9002e00587df03760b0a123c6c7193502360b1825103ee02fc01d824f183200ec05f865d0d961fd48ed870104da02341238405259109b632e86cb0fea1c0405f803b1cca429c31e82f3057e0a3c3dc8dd91849097e21385f70faa024c161425b8b2a1f7a128c03f02c5093e05f824c848f32b42a1824684970ea450d4247995232942808c8482c702fc0b1422b870e436a110c4f111321e4412c40bf817e091c1158311044108ae11580bf048f07d451a422b806208ac110c0bf048e3c6c11080be848f02fc01d81ff03f504ce2a9907e820b166400a81331dcd02fe0828311006208fc05f4235848e2cb205fc6c7017e08d211fc6c31c2508d60828311024f00ec4e84105806204140938ac4820b00c4082822f020a1b1c05fc1fd017d0416018822b024e00ec27d8104845f0afc162838103ea06440f140bf806600ec36787f50e0202fc366422b857e0b142c0838103c74b541414127870200c2082c301046a492a077c1e306fd02362ac84ae806300c436380ef011a0414019812704562e945d38b97173e2eac6da8f66845700cc117408d81de00c411f822b024e00445d38e75011a2e8a115c03f0061049e0778123807648f2077c0310d8e1ac411f824f020a092c07780330d961fbc3268e751b26238c1de828f0102048c1f6812704a22d1c1158c2484a308ac61341278d621b2c3f68d3d18ee31c46298c5f18fe190c6ad40ef849600c408283c5049e0a8c11f86b1007639d46c984fb11c60a3c04086cb0fde1f2c1288127084e17940778b47193e18dc12d844b1ac103be59680ef1d8a30d42748c50824f39d415183ed0fde08a4326825f024d0946689825084bf2d1c12d847508ee112c2638d5484b722bc3f68d3d0fea1c0446b8cfd19d633642a58256824f03bc115812719b5094663f8c2918a648b462f424f847e00c412581050d6200ec36587f50e0213ec12786cd074e2fe455e8ab5155e124c61e424f8062041427d803b165e093c61e40bf84a20e9c5fc9231157a02fc5574251965a2c9c58f80bf1655093e5968b271ece2c7a126c03b1f59001e1888006849700440184247874e2af2122c03b0d9908fe01881e183fa0412091c599084e048c0f0423d8752280a072c0e5058908d64fd83a9074e0f444f283ad11c100c60b1803111c6364c73a83111aa108be1888e750d462a9418492010296022a018c16309f600c40b1803b044207ea116c22d07524922116c92d07562462110c22103fe156424b4221875607fc89e421d87560ea4547403180760c047158163078a00ec85787f50e02169c3f787cb1e7608740188221045a0e9c4ec89dd1192277a116cb2d0a2627e2110c3ab07522cb42898a92843b08744ea89ec843b0eac3b540318d921fd438085870fde19342ed84c50882199423b8031059e0acc38a83a9165a471c549421996fe2bb2108c6610bb6339426480ad19ad07ee2a9885e83b73b6c3b441638076207a0adc54d0159051e35e8146811b2e745cb808d174a112c39741478e5a3e4209fc591167504d62ab853f126d049e0568ce681a71f8c82f405d8b36485a01dc05d0726386c01d405d80ba00b4069803a824b1e7429740f78816136c043856f01ed034e3ba814680bb00b402e8775001d02d656e8fea80bb017406980b481c3))))) (q (q (q (ReplayFast.packedGroup 6 0xc4440f421f843e3d221a6c16103b506fe17881be8687025c11d824305850bc63498dca84cb38348eb4183a3d21b8a0bac6b50c7a3bc2097d0e102ea40ca096c03b0027178c2ca8e370026012c0c18653025a014c097412d9c6e178c2ca80130096060c08e4013802604b4338827b0db5060e13e8670825b178c2ca8a3f23c20bc2030c1830a55004e3298e37002611140308e2b0e7a48d2009c6531c6e102c33880130db60a0408e40138bc6165471b8671062a47d4329840b0b120d2c05c84b722de004c13281ef027a24a480440138026008442488db10f2239c0a0811502590cbe2a291c08657168c38d87a0816b0cac05a431f8ade46d2178c32f1db10b6e1d68de2853b0c44121834c84d70e6416a426995fe061c928412982520e7416d421f92164032094c68f1466081c2cc84f509e23b9a06fc11b0d86046c3638269053a09ac10f8625096e0bc409480df0f923b8a06fc0df023504a6094811b04d20a7410f85990d4a17f439580471ca10bc608d803b0bfa219c0dd884a853b00ec08d85fd053a219c0dd85fd10ce212a14ec6990b32373c20f83ed23da14cc2f28e428433373c5dc41298d8e046c094869904d2086418f838702ee0bc210cc6c7023604a410c829d1b66482a14ec69323da24142b6412982520ff40614219870204ce76a87808253037c3eb8bb9025204cc3eb8269043e166404786a51f2e0f843bd821884c33dc47bb85731eb5092643487370cd108c629a85a31605079e1878ad72172121a0e4c525231506fe351914a8307148c27c4169927224cc225894082cb45ec38b413f9ffe2a240b481651ea501be8bd806e816f0ecc1da80b7232d046670d81e680c7412c14e40498702012407d838500c60d5409f830b023215ac65581fd027a0d6c49587e5046238041d68370827f13ec18e81c90515046607d83550b221f7a024c0fb009209cc1348385070206449318883070a002c17e404980920e141c08119027a07f4070411987020e1448281e68017002c067c4030889018e07d8381068e0d0a024c3850702498c134826101f60e041aa813f0b220ed41a381bf023209241378ed10006018c0c184610c0e0db41b585d703fa012406741198232002a0dfc38101f60d542c8826904c20e141b991cb06ce0dac14682491da206fc0014373863a052c2dd90e286e31ec44e8435b934e3fda0f6c2c90e31033e858909f1ef2431c86f8fcd20623fec16684a103a2033a07dc1ed01f609a41aa8381079a080485a40fb83da0d541c08201079a42d41aa8201070a0e0407d91890156011c00c83b506b6149c65590da86b70e041a2c5e1107d03ee13081ed06aa0f340fe838507020d1407d423783fa274207dd0db19560a342c8823704821e1407d434583da0dac1b383550702178475a88d502a107b61aa81ed07020e1486d8cab1da62a9211bd0db19560a341298751203907b61c2856b0d4a0d54100838103e2178411b81ed0d8609a48318712846f46240558305002a0d120f6c3811ef2435421890c7217208da0f3c1ed03cd0d561c281ed0ada0e0486d43538992298a1a7c8c3236236ba1a6c7b700210d266688b30868f090c6c992d509c50d16839837319c10d0e40d82fc823f047c008430b8be63bfc134821f096e0d0c1858656868709a42f98eff043e12dc50983d0866f168419b43418b460cde2e487991a490cd632091a2866729bc5c381151a350cc67c9848a865f1bbc74a432d9d6231ea083c10709b50cae7d88add05623fba16fc2cb0e2903be07f80ef05bd0c8e1fc8b4a86330fdc2d69214840b47e4102430796620ea451642fd96620e9c56042f98832168c65842ef861e389424642df8b16096216dc561097909662788258844f368c5964105812604120f1c51925aa0dc207dced1027101f600980fa80f301f403c41b1804e0ccc13091fa834b078c15f418f98222caa08dc00f011b00ec045811b044e063c0fe808c831f0c5c6ef81e9021102360d887ef05b60fb43df8dff0116046c2cd808d0d4a089c04b82df0386063c0d286e285bf042c16f42db8116046c113819b05b6203216fc097165a38e43004227811a022c08d86c703fa07d40fc82270f0a45543eb8ee3015606541e583cf000239dc69142db894e01ba113c3c5044e08d2099c25d026602aa10cc3fd1dc50236045811b043202340fa809711c6088c0d882db0fdd06c68e886cf0d961ac40d842db8f7e3694596860117aa30d2084d1e1021207ca113cc3d05b6089a144c63d187904ce0738e98811b022c08d82190b361b1c0fa808d0ade3c8c79086e2823708641448133051230b408d828918fe1b3c3fb860b20be08641448c6284ab09548cd428985be015408d8c2923a21fbc16f87f70c161fd42c3828885bf0864610811b0432317c62e91d10fea1c043f787cb0d5616aa08dc11b01160c746af8781239a091e00092af23cd046e10c808b023607e418b91828237022c0fa821902361b1c04386ab0bfa11f47bd8b42843307f4045411b823608620d8c55317dd022e01d881f0076022c1238b32811700ec16f812723a21fd47d9917d05de47443f787bf05be3694111812703621f2c3fa83171d7e085c14786390f5e110c70282f901161e1217cc3a916410bbe16f812723a21fd47d98a2b062e085c31c81f285bf00ec47240558aa6132402a91d0844f) (ReplayFast.packedGroup 6 0x2aa0a3c2bd25aa0a1a079c0f3135607fc0a380f31356003c0cf854303ee37220a3c543028e15345258157005a21145ae4157874a44920a3c0f303ee26aa09ac2c7074e3e1a079c03b135603cc0fa81fa81e700ec07983a1194104b60fe8fac82433bb413d8575028d040e6d28b2c818b35ec6b9408390ae023442e406d847a06d4237402f800a25e401786bf12e225cc32185ed000a00bc03686bf12e202144bc89690d521e8440286ed11e500be017812d12e204844b2813512f21acc041853300da02142cd815712d6168437388031012182c2e484bb018a25bc0818972818b01b4042897902ae25ac2d089710242259409a80830a661acc37388090c16172425d8803045203144ba8005130e19c48dd89fd0492259c14080ad07da18fa0abc6c5000904d64bc813512e104864b88979024204d63218972824301b404284c300da02144bc80830a660cac4b440c580da02144bc80c512f201b404286b309920cd2062c5a312d1020e01d8d8115fe0012036c135007607f411f402f80760314002c1210fda34f43fa87010b0e020c4ba896912ee25e435588171026150c4b98f0912261014260817505da429c2d884cd059a191c3908707005e055c71383d508a210fc002806c82af205c09087f50e02020c4ba8973098225e43f68d3d12ee1aac48989690a86429c1668f090b62204c17684cd116a1d6431e87ef0f9618c431a85f1054e4b2a041c97912ee020c0068085003625ca041c96912ee25e43558157010a3c6c041415792de25cc1b181210fde1efc18a91f92216259209ac03b1b0104864bc91d112ed006e00d85d10f7e048408d91d11b4a1fd41118363026a0c5c10b81bb0c8625c209ac5d10f9604843df86ab06c604b404c8da5044617a42ff83ed1b021f1c4b287f112cd04b601d823e824304b40ab893d0d46048470b81d502690486090815782ae0dc44b74157807625bc1a1823e80370b5c01d91d10fea1fb43808d3d12ea18f477d8f671e121984179859d0976060c1b389910036055a1b3c975007647443fa8fb303050b5e01d8975129247443f68d3d0fea1c047b382d70752060c48e8343131904d609a875486c700ec0c141d58b4225aa0b4c73f10360eea078c36301e224dc0b4893f03aa10646ca416986c61afc36a893081e30ce42c985950b2216240788933122e273449a893909961e542c29215127e0d84299894502d224dc2d4857686c70d8c2c8801f14650d8e13582e3103617f420580f112ae0eec87542e3862a47e2170c5a30a6a172a168c4c9068109962da8520847b074c1e6423b8dba0992110c0eb072507761b1867d0df9065e1218367002104be11d8f99171a3a0a088c36703e648ac8f041058622364c121849c81630414768408581623184042803b164e0ea451181dd181a0a745fe40ef814642e42fa8446816300ec0cb80b115fe0e640888f9a816302c4042c03b164e02144b6885f074246f2042c03b164e04bc168803b164e2fe401d8c5901de31841108381010a22a43d88c6303ae0eb41db84d1047a451a168c0ef18c2156401d8c59164e317c36783a70fea2adc6318fb318b903be62c881b01dd021601d8b2705a2318404282d110363182168cc5918420fdc63186ab1686317212ccc7b0f7e1f6c3de8d3d0c82234430f8d250b7e0ec43314221964e023409740ef81de00ec593808584420e6457f8111010a159a110cc0d03bb00ec0cec3a1164d03be08d8c60810b25b404280ee832f2c9c097c3a1181902c601d8b270752288c2cc80b104862ff2088cc3f0ac230c40168b2707360e1448391bb173e316c34681110f1e23a48cf909718b1044661f8c3109ce3aa42f68c5c81df0584077803d01de16e42c58b9f187e05240b082d1204a013c0f4822100d6096430e84b5036640ac81488b3060a10c47a840ef987e2e7c0a4816110aa318c61f80ef189616a40de902e81df03bc1bf87d1204a40bc187804f0dca04bc25983d105c60df2042d16b12da2e7c61f814911520eb43a18dad0ece1de41d48c311446065c8178c6323ba07942d48c4b09e20dfc0ce81b303ba032c1708fe120420bac81181b5022241dc0428fb887c3370c1efcf05085a3bda1e7c9431532044c56f408b9252022c41b43cd836a18521e4c1fd024d0f0e31e832a84f73a2c7c8422d8ffa0042096c3a70259060e4a483a7125d04b601d8948824300ec11640fd8c862cb2062c73f1b0100260048739088901fe40d81208027090c4e8400d801a178433880130bba09ec13e8182801b1a8c06285d90ba603f4338807f001a1b8a062c12d0d4645b43cf80c4825b04b4334409b8776084c04d4183832a1f7a009c6a308ca1a4c8b6803b0cd2004c05840c7888a19c4004828c818b1a8c18484d509a6177c0c140bb817602f432d40138bba174c00940b3818e02cc06281d900f6469a1e0c03b161d0ef6087810d16190eae1a18370873f2d0c59642ed8c7a3c0208bc4e9022d094e015801904a508360eb8d8e824308341768120872b0e9c32743938bb212aa1c8c60f08a10e3e2b891de871b15c48ad415d807601240ae438b88ce012a1c3ce111c1e1b8a185c38106150df60fc807a86eb1cfc1358de30296001a1b9c03b16c10dc6121801086db189431484b7104d0dae35f856a86cf1a8c1788243088a08ec371848505850d6e29b891086ab)) (q (ReplayFast.packedGroup 6 0x18b201bced31b863b347908189070500d635186a507b611e42094025854e370c37086850d02027c01b81e7006a009413a8624804b017c21c809f0dc200dc1778eb7061e0204012848709520c4c18a80ed03de02ba01ac09f061e1b8401b82ef1d6e121c25280290d0e02040cd82b703420aec01a86a500321a9c0a083d303ce18443108e89070e393c0448ea28103027c18786e1006e0bbc75b8487010202f202fc09f0dc200dc1778eb71ded00de35186a50816027c01b805f023900de01b86a10d4e0c5418e828515a904761338f18815f1a840aa409f80ce027c35186a10d4a0f7c20584671e0a035c21984831e4237ac1a6856a813f1a8c34286810d4a1a9c151809f04a609f4690826f1dea0ed41f0409f854602bc04f82a71b8602f605e876f0d421a9476682991e4100de35086a5195615ac7904035806e00d473140bd854e37ac39483e0813f02bc6f582a3054e035c37086a10d4a0c3c75b8487013e077c35086a503ee159408e40af815e0a8c05e82a91e0a0b74252802b05350aa605e80810dc21a8c35086a51e323c14177840b1dee10dc21a8dc300fa3c8205ec2a9085a02f477b42a99b860a9e1408ed2853317842b240bd8d4a1fac78640af9cde0ab4751407d830e15aa012c0250d4e2142012c0bd004a462c35286a30dc201f405783151fe2137c13e80d68517320463e863d18f10a16724800e84f73c646e180d70e7a099e21b8ef684c70514593407783ea01da12cc381063d095e01d9222847f00ec11f41bb8a9a06ea11fcb1f0742301211ec59f06a508ee3c3919c833f44b4899857320c104be690819e81df023415940e78076493a03fc78500210026004831d025d0026006867100fe039c004918311121a2c3469225088d01fe03f86710cd612b43b785c701dd01fe781807f073204ba03fc28b00fe0a32097c12f049908560198fe2841b3d3c7a086e51e9508261cc803883db132461841e58d3a0c94463841e8377154c618406580ca095a0ccc065080d064e032849882bf01948f841458992457209dc3f70645047e01d8b248233041c592411182260cfa083c3a71569037e121811e81a3136c81540bb81760ab41588e8e8177395c1548e5a80ef00ec07d407394f629dc31e8a7e80e30964032c10707420194063807100e61fbc06f88aa80e71a8c3f787a500e601dc45d800d010a00ec43188c50af602ec4524075801a0442038c88f00ea019404688ab0232041c3f7864d106601c40684119909e0e9c083c03b10c501d63f7807501bf1f2c3dd88b680eb1fbc4558075116d03463518343052e225c239808480eb1f2c0328075168e1f3c89c88ae818f03cc367406580ca00ec3b8886280e301dc03880750dba0bdc0638dd501a23792063d2b305ed019606381fd00c90346725823a80cb031c45f8aff005a158c29980d100ca037c4a4882d014e043c2c487e910e1037e57f85630a66037a032c06505ed037e350830901be203c733882281bf044c3f483a91079034606388bf15fe1574016883910d5031e04280c7117e2bfc299807301be2294083882109d6167c96787a70db24704068410780ee01cc083913b0af623da083c7a70db21cfc457889f09d6167c19740df914a2bfc2b0839b01be1e9c36c889b113e167c1ad8907115d037e03980770f5a44ec46f40d18e7e22ba063c8bf0076218c35080bb9c2e20ca031c03b1475012601d8063007648fc024808d23a21fb469e83a701760a8c1bd8bfd018e2c946ad8b2d20de190c59780df2485031e6af80bb854600ec05d83a717fa3aec17d8b22817700ec031c2a31879012601d914e8073058401c804900c6391c0dd406380720c740b0923b0275012601c831d05164334133813a807300e405d8858807300e49288161032a012201cc1611c8e05840c882d500c6041c18e83c5018e0a1401c8161213e3f34847845701a21d74939906902322bd40c981451532119c0d5810d07ee3fec0af90ba823341a40c9814503560e2a083c31d02c2206c483826b24a208240838119029240c208cc16100c62acc0c88456820f064405b80630232041c22b8aa28233064422b8aa8820f106486340638436018a07bc097020e2032072d2dd058903860468a2481173b5413f825c8107064407280aa8083166c40f403984ee19c401c804103fa09e408c4041808209e41e840419ec2038c17581d723ca083201ccaff04f2066401c827701c60f4417581d7011609cc71582d50082086c04181e50195022e071801d04f209dc01c80e30df20f440eb82eb011e135a01cc199231209e401d827315fe00e462787f30dae03840fe808a81c31b5c57f80e0807306648c4827704f209cc57f8263047a010401c81ab03fa08541e881f9053207b411f80f683db0f140468011133242748338fcb03da423210ac5991e2e085201cc2730332012c13b82792312098c11e80410072092610683d0807309cc0cc8e2b231209dc13c803b15fe0f1410080390dee022e0458ffa807309dc139821b007237ec6fe86e2847f00743f9423d80f239ec86d8aff03fa021c10ac59903f500e63338fcd213e423c01c894315320b2408687148333085400b8198842b09dc13c821483f710940238f368107199c04141d5a3a619e4157419f88220134162418392360ef4504811313cd05d631590b90239055e8c480e3239e) (q (ReplayFast.packedGroup 6 0xad402d82cb0dba0f141e580dd00020a448c984b1248a34e4067400780ae09f41398f6304fe0f440fc80070372366202bc1950dba090c1e58001232a015c23d82e70471015e18881e900021b740fe80e5058203d472580c907ba464c0848056819f12440af40c1821e376c29d860c80a7102c02981cb0b260cc2018c0350dba027a00bc017006102f600b81c88177005c17240af802e385a056c017239102ae00b8100813f005c8a9408b802e0702040c017052d01f600b914a80ab005c3714037802e1a7a008c24f143a044c4f4400f96e20434530400b8026004401d80370d8e002c4a582430729002e0098011044600ec01b800b04863aec00786ab0d621702007c6c702220012005c0370076004400982431d7600dc0088243002e00dc005803b04da1b3c3f78229002625240078011165a015431e863b171617cc223808b07da1c44500829700f9015613686cf0fea1c0433084c9046e2c9a009c055002200ec009803680ab00dc1d5800f03ea015401d800f0102027c59689490ab230f436787f50e02002c01d8f6503fa098a04fc0810076015409186b10d960e9c3fa8701187a2abc2028abc8103002c1224055930e00da008c0370022033c01b801100aa0d0c005803b03c201f203fcc3d17fa1b347ac924280fb06ec3678ebb0fee182c5fe86cd099204c202ac03700aa08b4349807e80ab00dc715800b00aa031c3fa870102f2004401d807d13a206fc0f6866080fb1f341364055806e002c01d8e2b1e76153436487ef0f96003c02a826d06020ea46c98a7514e229f41478f5680ab38ac79d854d0d921fd4380800f002227440df8d93051e01f459683a914f20154533407d8a9a1ee403e863d2322089203ec6610992299202fc58d0069002e01b800d001606ec36787f70c16003c01d86c7042a00cc6dc84bb0b9a0872005c03700be39d4121800a80bf00dc3638033024d00de08d8257011a00dc91c805e806f00b40708081011a07d472a807d010a46e43f68d3d006e027c2648c68813f1aac8d085a3188102060fe80ee80fb0234636405f805a02345944037802e0c5c1088e17006b00d402f8c0a806b01f401a8161006e02ac0de809f005a02045f28d2f029202b426282091ab102b601a80ab013e119c01b802d07320824068408198ae02ac2dc8035013e119c01680370986020405685a30732082426d90d2815b00dc055809f08ce34c400484db07324352040c09f0986315c01a8037005a0fdc040873f0412310c30f8d348103027c01b8c57015616e403e85a30632020439f8be6810301f401a8161006e06f47644035806a07d44d2809f015626cc233803715fe14cc39f89b7063226d40408c56815707f401a401f803e1b5204fc037006a307c36a868b2031022627382650ec1020601b8009136626944dd898f098e0f0c4dc407d903600da02fc3a1023d00de01d8b25006e38ea02bc59b03f203da01bc057189a00d40fe8c5500ae00ec02f8107006d017e4538c55011a031c3f787bf00ae00d402f82231b4a3ce403b405f8622315406387f70c161fd42c387ef0c9a1efc62b80350f6e02140b18c1e80af315401a829d0076046201bca8d00922dd201ac03b14420ea4592402580762e1a00bc037002e00d435186a10d4a3b4c01280470e4a3acc13c80f30c2631ca012ced3006a009401b80170d0a1a0477b842b1e0a017c56b40259da6005c01a86850d02015c012805f84f2189202bc0371e0a10bc78c40258112005c012866d0dc21a8c35287a91e563af478c8ef7090e197c06040379e4200d435086a500f9005e02b8ed3006a009435086a50d4e038c0c2827f231202ac0c88017058a017c1e7803705d20a6a02fc6e1070d015e7698035004a1b8435286a7030a09fc02b918903220b146f58ebd1cde0e1c158809e80af18e476980570e0a0eb401a827f030a038c0558191002a09e402f8173004a37ac75e8e6f1d1246b4718405f806a0094340868906a20ddc1bc405780ae3b4c01a86e10a663904823817f01020e1a02bc6390b3a234c0128ed3006a09fc07181d90f060afc0c286a500ae017c4a2855115c1027e4a28ae102262a6a040c5431329015e79085d70d4a06b47904035806a1a8c35280571b86020404f85cf0816135412f409f8102370c04f8ecd1e41027e3b780568103020402bc035004a19c201acdc3006a3c644a38057004a0a1a044c6a50d46102c3708eb705dd015e01a8f190112015c151821b00bf009475e8e6f054a3a8a02bc09f011200946e1805f015a0c0c1af8365004a00d402b8ebd1dca38c40e6819304f63caa056c089004a00d46e180d500be3af47378ea301ae09ec3d48f2b05263c3a04fc089004a0a32044c9471b85017e02f80351b8602243108f191e56027c73782711da5027e32f82cf0d461a9421b8ef708163adc23392131bd5022601a80d680bf009475e4037804a02ec6eb8dcd054a374a01ac0350102370c7378f21006e017a040c6a10d4a0a6202fc0250d461a84352843908663bac757840b0906119c1628de10562076c0b0864e806f12a43a38ecc806b3b4c01b82710d021a140298e3d0c521a8401a8c730296184a01aced3006e09c4340868500a638f4314803507da1a8c35286a702963c147878dc31e56126c1eb81790a9a031c2058d210fde119c2418253045237ac15180ad0722) (ReplayFast.packedGroup 6 0x1060018b30807f000c5b3403780063202019c00318f900ae0018b92804b000c53f4023800627fa00dc003142d00360018a54801731e4001c00d001600ec0018e9f032e274a009c4f10069003600683ab00160932006c0410017000c005800d01cd002e005801b0026031c3fa8701001a1b1c019830b007601fa00dc1fd00270034093400b8026002a006c00b0026006c006803b000607d4512401b801a000c079801b048222b41c0803b01f63b3c8bc819480370e04188803b00f203ec3458697057e06c40f1400d8702002c06f8346801700340cb8041001a00ac000809f004a002c001801b1332031c3fb860b00060214611905f18d1002e00d803b00160e0401c80228057000c00d8025007604f441b801b0d8e0964005402583fa010a00dc00d032e00ec0018a25004a0e8400181f5181d00360638025001a00ec11a83a1074e011c01b87ed1a7a1fd4380802b13a20214426803f0a960194366400d808e1aac015800d004a00ec8e887f50fda1c0469e83a707420f245698e8710a6006a023c03b187900ae012800324710096012802b008700ec0018a248057065c0938025807600ac01283ab187900ae01283ab007600ac75d403780763aea015c02b004a0eac01d812c805700ec015826d164e152c59684c905d9009601d800306e6009401b8b2705f62db2020c00304ad00de0158003004a00ec1368003165a18f477d914703fa0f1c59f402b8076000c015800d03fa488a015c02b03ea00ec4a480390702002a015c03b164e000c01f8373004a152c8dc87f70c160b84929402794b2045468140238d8e001200dcf0912263bec0208f648007000c00d85fd004e012c08d802b018e1fbc3df803b0046442c73240278046088c16980c68047009c001801b0bfa010c04680c70fde1efc3b180470b320dec00080230056088c3028da50caa040c1f688d90d86079401b402b8622000403c80768047008c0238043018e1fbc3df80270006006c27984f109ea0c440158079016100ae1118e211b4a2362011c043011a011c00d85fd004600aa023c003049600ec0018b1e806f086401b404580021e02015c00100ed009e08d80c70fde1efc114802b004e07548db80bf10de042c19e802f1bf22c8a013c0270087000c11f40278056031c3f782290f7e009c0ea83fb23a602fc0858673067a12541cf4027804e000c00d8043078a031c3f68d3d0fea1c04151804b03fa481c6138c291126019461640438006031c3f787bf04463694613402b8056000c60d4041859a07440cc402b818e1fd43808027007630dc0158a3b03fa30c461d8f67186900ae01d8846804f00ec06387ef0f7e00ac1118da5004e3992015c027018e1fbc114802b006a056c031402b800602bc02540278036031c3f78003004e088c7bd8e34804f0c5c117804a8007000c62280490752031c3f787cb0bd2006c3df8da5044637fc1f685eb143e000e01380c70fde08a4474800300921efc00d80410216143461a802b01262262020c027018e1fbc11488e90d5e000c02487cb0f7e006c300802b0132357c422402b80b628a2013c3a90091000e024811b018e1fbc015810b0c02088c00d80030742009c6048381019d009e013802b0216012406387ef0bd2180401a87ed0d5e13ac02140278092031c3f7801b0082009c41a402b8036031c3f780490082009c19c87bf008a012401580410036031c3f7802706720da447285e900920ce46e484e50092031c3f686af00870cec28f402b8036031c3f780490082009c19c87bf1b4a2392013c597012e00ac4f58ee71cb2009c1f682c3044638d2015c0970b2e1efc085860104460b0c0158e5907da37fc02d40038236006c06387ef0092000c08580f30c02088c021404587da37fc47240438086020c0c0822a8083031c3f78229006a056c02487cb0f7e006c61a8c3b0d56026442240038082031c3f78229006a056c02480030052006c2fe80150822017442240418006005401080270b2e45e40fd400380ce031c3fa85870fde1efc00183ed008e37fc02080f3087e00ac011811b188a106463784cf0185010606387ef0f7e37fc114803502b622e461a89eb0151000e06387ef045200d40ad87bf003601041118045046636940018c348083006c0248041012a025c048808f01a22aac15f40d18036012419c8097103d023e19c83548083006c024833911c6010400d8e5900560b0a001c597011e000a067c3110349024e1f68e3480b7088c3db831125850126024803b018e1fbc3df810304461f2c596801b0bd237fc1f685eb103d012601d8b2d0236006c01d80c70fea01241368171166501261888f63070200ec75383b9076e134474e8639042e2cb200dc01b157a00ec385801b8036024c0248ac28037093404680c70fde1efc6d2822308c6016c1c08039012601244e881f5003624ea049c05b049a0c7406387ef0f7e369411191f903fa012a02dc05b157e016c55e805b018e1fd438080930cc218f456140c9889200d2049c24d00b6031c3f787cb0f7e0f145618abd1b4a40040d48efa80b70e9c02d809300760a245964093874e09b202dc3a704da093401d80c70fea1c04331866101b21fbc1d387cb0f7e0f145968bd70205015e1bf8034800f0d440958c2c800307d40038311058a024c041800706220afc96a82c501261edc15182b9032a)))) (q (q (ReplayFast.packedGroup 6 0x14cc2648d910049025601a8e8d003d0246006803d002200e401a8aff0a66294c52b8a5105a2292a012c0350076132409a800d007200d400f8aff0a66009476b405f80be029a034c035001e215400f4001800200d400f80111862045451140678d661ad46214035801a07f40fa80110ace2bfa011c3850019007e006803b0022008c5e28b27007a007c5ae8b6f005a2db40828ee903ea27c200fc00d0076008c5e28b27003e00f40a2873f00222bfc2998069006a2d2c0128b54807b00f40064035801a00ec0118bc5164e01a439f801115fe14cc01a8b6517121ae420c8cb10b462e4201ac00d00462f1401d8b27098601a401a800d0e7e00ec0118bc5164e00440338b68806b003401d8023178a2c9c034873f00222bfc29985a30682172401a8b6280d3003439f803b00462f145938011003e2bfc299806900120514596809107ea2d8c5b2834116d10246006803b164e007c57f853316ae0f0c5ad4069803e00ec008804782762d4a00fc02303ea007a01cc73f0019007e006873f001a2bfc299803b024e0244023801f05e206fc0538b2700be01a45b98039188501a60068aff0a6600ec11e8b2a803f0034023801f15fe14cc01d8b6d17062e1c168800f164d011e093801f0076011c0348b84808f00340938aff0a6600ec00482f1037e2dbc5c48b91014e2c9c35c85a300be3f64023409180760044590407d801a1b54346844680cf003457f853300762dcc5c88b8b0992009200fc00d003e008c01ec81b00cd008e00680058022001457f401f801a00ec00f8949178a2c9c011802d00760044423402d801a132457f853307f2228c3da85cc8047003401d801f12920e6c5e28b2700222d941fc800d002200ec5b28b6f15fe14cc48391bb17222e2435482f8803f00340088aff02c200160028566802300341cc800d15fe004403b90b90a22145400f85611e0e00b4034807d01221e143ef87dd0f62463c182803d03ae1e5c02181a3004502461ba800c80fb003457f8561003e3c1c0b7402d803e00b44e84011801a1b5434783990e7e007c57f85611e0e463c1d9809126ca0c748a281c70556463c32c803d1c3e015c9b2914507661d5c13b81570032117403e83bf002231c426480c48123003457f8561003e3c1c155873f07320e14124820e81070c3c8c5801b0052024200dc02b014210dc00d407da17a435c21490c8803f00342cc801e80f342e40a84077920e0032039c05f010d017602e80731efe10e48774073885610b47c0405da1d23df421990e48097255c4a7831b1596043c05a40498366081a01cc4c9066d00de00685990db6003457f8591073a081a019c6db001b003400780390066021402580370992020c0584039807600e2023c41922c9010e009807880830fd48ce4035a3624672012d19d06de44da011c01104c210c486290510ae642fa010c087065200d200dd05d226215cc89540118176432a007c1ff000b07f4002803b00ed002e7f28f3d08623fa2002c1fd1e0e0e6401d8001027a3fea000c1fd007600040ff8003802200ba000c1ff03fa000c783800080073c1c02181ff000a00ec085801b03fa0174001852719c21784009800b0046131402090d28017042c001914d19c1000e100804303fe00740f88f07000a042c00d81fd0076003c2a2805d0b22009402384610bc20084020805700f203fc79f84c50046216c23f80031202002a011c0230091008678381ff000a065440a815900420572023c0130a16010486c40438216006c0fe803b1e0e16440ff8005001e151410081f1014a109433b8ecf003a1a3c34c80ab01b5008e08680468037042c10081fd03e207fc011801b014a12e433b80950025006e0118f0703fe00ec0fe8381000a003c2a286390086006c0094043800a042c00785450c72164420f801b00f201d4259807d1e15006e0078025008213ac1ae852d029206bc00d4041801e16a4012402b9f5204dc7af4023805a008c78381ff000a04340fe81ff1e0e01740858005001e0094039802b008e1e148a6815705fd00ae783800b0b221824262807500261f7c20f800307da3402000c005005a008c086800080473c1c0204001805a3c1c0118f070002010a012c02b021a0092021c3a7008502ee869857320a501e603c80c8816314f419540af8a82168c1d781dc815b0d6440240a98076486a04fc01300f2118204cc56b06d646ea04ac5710b85024e2b891d4812315c40d3403588aa00d2047c44f0069021e226803480ff163c01a40798b1600d203ac6dd0069019e1cb806680d309ac00040678e7e09a2032c1fd015901161f480ba807f1bec20f85650ace062c8dd4039800201e2006c03b00fd000600081fd1b760c5c8f081f323f239fc26984d905d207c40654001808a01d404780050ade021c00681ab0002027c033840b01160c5c851802d00720f1415191ff1faa09fc1388f8b20fa01a416f400d805a023c0028039008a021c2b7831700ea019409e8e0b00aa0034803840b090a04bc1ec848123fe09fc10f400d805a000c1fc803f07520032047c39705a90116022802d00ed02361d782508007000c635408380060a2a007c003001d01ce001807280ff000c1a4407980060bf203bc003060d019e001834a80cb000c494405d80062e3a02dc0030ab5012e0018c468093000c5ac404780062922021c00313c5) (q (ReplayFast.packedGroup 6 0x41c02c80068093004c01c800f004e00fc07785e101c203fc0198189061e040404e80cd03220a0413f8049014643ec21490f28093009c333810521d500fe01c80ef0bc2038407f8033026e4474205809700a60b0a01cc01301de062402481350ace166407a800f006600e4035803f060a3c2c3ee87470a16032404d813b00ce074c049406780ee44c201fc01301de06242b380f5001e00ec0708045036e02f404e918901c604a401f4049802603bc0c485670b3203d409780e100d601247a3807b00ae019c04b8191008a022c47e82d880cf004c007803b091e054c1c789eb002e204412e4049802603bc0c480f5001e00e42b385991a460152022c013031201b40c88067013900f602291fc806739d409b4029813e00f402b40238092004e0118013006605dc0144077805610c4038d11f225215cc82d4067861e1d1c00dc01b011d00a60de8013802600a412181368053004c232868d0161004e01d80770026020c048802901b6310c08e8c4107420e8c1fc83c110da01c2014c02900260244041807700ce00ec03c819d00f200cc29985a3011a0b4420c8cb1061a0fe42db8bf510123b02046c0330a6602546bf8bf10992023204ac0330a6600ec1fc87f90742050203cc0330a6601e404a80c3018a0fe43fc40958b460b4420c809501b101e606f807901ad02460418077002600cc03380290a66024406d80990142037c06b80a50bce0fe47df40a18b4602841fc80c508320c342db880902164af2050c5a30ff232c425d83a7083239cc0554099806614cc01d8b27019e032c2d18419012b0fe46584091810601dc0098067005200ec04883f907422c9c59180330a6600ec2d187f9196212ec1d184191ce62a4a048c03b204e020c03b80130066019c014853300760e845938b8316da10642d18ec105ea0c3203fc07f00a9020e041800481130e8405f4083806601f4014813301a5004e00983a1010601dc01480330a6600ec5c38b1b0112252403e8b6916e6139c1fc8dc51659022601d8b7302c210640a4902901ea0eca041c01300ee02a2009c0db00ee00cc299803b0026028404880c7012a034419385e700fa00141fc8fba80f300cc29983f90475004e0508077005200ec0a480910106031c04a83270752179c06e812100fe022400280130832049c8144029807600cc034802901da04f40018ffa805300cc05b80290bc201e2014c0b70066178486a81eb0bae02642ca80b10c7e1a3c18783b5024e00a4049801a816f00cc182803301da026405b8344813300cc03480ed013101e6019806901da026403c40c38186132406f4145806e059a0a0cb2709922e2201cd1dd0071049e187874d019100d601a8b32800f001c0938bc88277167c2d48c62826f00ec08f410181c22dda051c10107f2042a025c4b5001b00dc05185bd09e61082000c0010095001e000800680130024006413580020592098c001029d04be0009208825b05a4006406d800201b2078c0f10019026e000809a82530034000812880df0004037404f8002013a095c0010425049e000812a824700048ed411f80023eb208ec0012389046e000846e823300045754115917a0032088c0011d41043640d800c821700048bb4109800231d2083c00112ad04160008aca8207000460c41018002253a07fca33001903ee000876c81ef000410540f5800245ea079c9a3001903be1b0800c81db158c00640e78da60032072c6d10019038635f800c81bf000465c40dd8002290206dc001181103660008cc681af000465b40d58002080a069c001040d03460008988819f00045a040cb80022cfa063c001169103160008cc28187000466640bf8002256205dc001176902c68dd800c8157000456740a780022b42052c001176502860008bbc812b000466440918002333a041c001198101f62b0800c80d31574006406380022e5202fc001163901261ce800c807b0004024403980021e32016c03b005900d6000920f163900b6006802d21aa0e24583402d800200b41d78b1c805b43ec006800121aa0e241dd402780020eea012c001031d008e70d800c803f00dc85c8a6880231d1c187918b00320f8c8bc80830191003e1c4800c800b018c000c00d000a0044007801f000230c41d48090800300340118035007600040828134804700340118001020a01f401c801f15fe14cc03484c905a20f0c1d38af6804700340008105006a00f42764001807a00d400f80251c060034012807d007a00d400f8aff0a66139c00085a30b961ed4114919d11d60fe45364001801a008c0078039003e2bfc29980011ada2fb46ba85031cd61e3a012c00f006a007c0128095005a2152012c069001a01f401c8c430c82009c0338aff0a66009401687b301a60dd402f8ce2804f003403e8aff02fa061c0078035003e14cc00883f507f2025469d8ce3004e0a541a7805e812b003403e800f00722bfc29980a11ad6025416d8bc08143003403e8aff0a660b44034407d801a2bfc0be81870022003c01a8533007601f405080a7015602941fa83f91ae20ccc67b823d052a017a055c00f1a8200b46a540a5a33a02943ca40a7801e00e46bb802d1b0502962c3858518f644dc2648d70814300f401a829f003d01f601e8035003e0a7c006803900fa42e41f6810515fe05f40078025000235dc6a08419201d0096006801f15fe) (ReplayFast.packedGroup 5 0x8a408b8030801b001c006810d00762cb401a81032016006458c8b0d161e36ac4894019800e001401d810d001a2cb401a81032016006429d81491b521e3c69e876506421ba41ab82830c7209546d14019807600345914017821a00d2009c007008d004630880150832413c6b39044801b0e84006810d00c5003e086923c801b001c1d08005001a036c0a487790e6205aa006c0070a9e0012005c1130009001e0868027000e1714000800b004603d4097806b0766003488185a30b42015c02181d3039e03dc04d400b8002001c09581090d72003400a800f00fa002c04f853d0f65003e0008109001a0054003812b0d72171401d80f501a6041c03585410f6601d40148043001e005c079400d8076040a003c001001a013c034801f01ce0454347800702850036013800d0036000427e859100d2051400f801901d61764009809f084a19dc1c680210056004409f801c805743d487e857320ad00860e9920c803b016c3d18727003a10cc8789035029a3ff200ecf831ea605347a040138002007c0038012803730fc006c01b010a009c006401380260172006c069000217640a280610952003200dc085003301a400085910bc6012c08a800701710046008801c802b00ec07e83a1074e0ce432186410c72048c7cc80a6802705fc0094011830a004a007c0e50025002e0bd8012800f014401d800f000e100c20091890a1e0004008817504420e340054011806e0082007c01302f606cc07c4007800246240ba8013000e4624287817b006e03ac23c80fb023201cc3788054800f004c8c4803b0a1e05ec01b8649027206cc04380070442002e0cf802b086601c2003d189000205d2001c697007a091a000c013001e03bc0c480070222034c8f3813101c203fc0198001081637740e58305023617742eb8011020206f400582051e4a000c02684ce8007014c001400b802603840778189000e034c07f80330002102c098811b0bba175c008811104ea03a4313862901aa195c34c85f901663632001c013001e00ec1028657028e04f414d8003016a40540058ae9041a10c48074001802603840778189000e034c098811b0bba175c0088101007603fc09e8111001e1844022809d04f20a0413f84ff0c4e195c1508e730002006a003c01301de062407080390bc200fc024880d1ce6001c0c8918904f20a0413f9179057a00641b68699002a0c3c22f8626802b004c0c481910bba070c8bc80150bae07ac04980c8803741ec7e8906d038a4282003c01301de062401c85d70bc2177401f800f037a0274187801b036606d4013800721d643ec21b8f848093004c01c800f0092091c04040078912))) (q (ReplayFast.packedGroup 4 0x3e0038005000600241d080db0d76139c0a484190ef20492004c10d0022003c00480ba801f001c00280130016008c001800f054600542a780f0802b001c01189968027000c009810d00460222009c3f9065900261d080038206000c00a800a8007047c086800b1ce60b8c269800900ca0204070812d00050026003802312920434002800916362dcc0608a008013017c8f18007021a402c00582e3000a00240098f990c72008c4a489f70f1e34f401a86e8802b2c8c003805f00462524593810d015e2c3411883a30c723e6454040118012002a006c07500fd002e011802f0076001c008800b0019004600b8011000e153c2a28b5c8023058400d8351037a00040088b8b16e6052420c903b031a4112008c01b0002005411380070d6e00043748803100a08a4341801116c6310c0a48359233a10b40b64011800e1adc374880302c20d440de801101b62d741d183a5151627c400c87d9098a2d32008c149002100565c88b8916de005420c8149015a367200dc01b021a058458c8b1b164e1324037802c8037003c00e801b021a2c3a00ec10d1635006e003801b021a2c3200dcb2d0d6a006c489810d1631006e29d800d021e05844018229003600740868b1916161824736807504b62c4a00ec04113d9006e0038803003204340c140198f4a) (q (ReplayFast.packedGroup 1 0xc00483f9074e179c35d800b004603c40068007132d003600183270752371c274800d1239003e00380110026003c2a785451a05004e008802312dd) (ReplayFast.packedGroup 0 0x7600040128007000a003c00183f90012153c1964009801e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36045 : (runProg 6 (evenMask 217) (s36045,get4 s36045 0) p36045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h36 h52 h64 h80 h84 h93 h100 h107 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36045 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3881,Z7145,(R u1 Z5 1)⟩,⟨(R u80 Z804 80),(R Z4951 u127 127),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1746,(R Z5507 u127 127),Z1746,Z1746⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6138,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z4329,(R (R Z7616 u52 52) u116 116),Z247⟩,⟨(R u84 Z1013 84),Z5193,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1961,(R (R (R Z5586 u29 29) u93 93) u127 127),Z1961,Z1961⟩,⟨(R u121 Z2949 121),Z6428,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4636 u117 117),Z7793,(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),Z5310,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5754 u107 107),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3335,Z6638,Z3335,Z3335⟩⟩,⟨⟨Z587,Z4833,Z587,Z587⟩,⟨(R u84 Z1425 84),(R Z5402 u127 127),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2344,Z5855,Z2344,Z2344⟩,⟨Z3663,Z6852,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4015 u107 107),(R Z7228 u28 28),(R u65 Z28 65)⟩,⟨Z859,(R (R Z4971 u29 29) u93 93),Z859,Z859⟩,⟨(R Z1814 u100 100),(R (R Z5535 u29 29) u93 93),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2658,(R Z6196 u28 28),Z2658,Z2658⟩⟩,⟨⟨Z298,(R (R (R Z4388 u29 29) u93 93) u107 107),(R (R Z7703 u52 52) u116 116),Z298⟩,⟨(R (R Z1075 u93 93) u117 117),Z5212,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5618 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6484,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z472,Z4745,Z7824,Z472⟩,⟨Z1228,(R (R Z5330 u29 29) u93 93),Z1228,Z1228⟩,⟨Z2188,Z5781,Z2188,Z2188⟩,⟨Z3390,(R (R Z6694 u52 52) u116 116),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z4866,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R (R Z5425 u29 29) u93 93),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2404,Z5968,Z2404,Z2404⟩,⟨Z3722,Z6875,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4097,(R (R Z7270 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u84 Z902 84),(R Z4990 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R (R Z5553 u29 29) u93 93) u107 107),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨Z2830,Z6260,Z2830,Z2830⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4416 u29 29) u93 93),(R Z7749 u28 28),(R u71 Z328 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5233 u29 29) u93 93),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u36 Z2036 36),(R Z5637 u127 127),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u121 Z3048 121),Z6532,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z491,(R Z4780 u117 117),Z491,Z491⟩,⟨Z1317,Z5347,Z1317,Z1317⟩,⟨Z2249,(R (R Z5801 u107 107) u127 127),Z2249,Z2249⟩,⟨Z3488,Z6739,Z3488,Z3488⟩⟩,⟨⟨(R u80 Z693 80),Z4891,(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1604 u127 127),Z5456,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6020,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3778,(R (R Z6957 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4254,(R (R Z7393 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z5027 u107 107),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1921 u117 117),(R (R Z5570 u29 29) u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6368,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4562,(R Z7767 u28 28),(R u71 Z364 71)⟩,⟨(R u71 Z1163 71),(R Z5276 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2081 u100 100),(R Z5717 u107 107),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u126 Z3205 126),Z6588,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z546,Z4811,Z546,Z546⟩,⟨Z1373,Z5376,Z1373,Z1373⟩,⟨Z2284,(R Z5831 u127 127),Z2284,Z2284⟩,⟨Z3550,Z6794,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z748 71),Z4934,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1698 65),(R Z5479 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u80 Z2498 80),Z6074,(R u80 Z2498 80),(R u80 Z2498 80)⟩,⟨Z3830,(R Z7043 u28 28),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3885,(R (R Z7150 u52 52) u116 116),(R u1 Z15 1)⟩,⟨(R u80 Z808 80),Z4956,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨Z1758,(R (R (R Z5512 u29 29) u93 93) u107 107),Z1758,Z1758⟩,⟨(R (R Z2607 u116 116) u118 118),Z6152,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨Z270,Z4342,(R (R Z7641 u52 52) u116 116),Z270⟩,⟨(R (R u84 Z1020 84) u116 116),Z5198,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1973 u118 118),Z5602,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u121 Z2953 121),(R (R Z6442 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z436,Z4654,(R (R Z7801 u52 52) u116 116),Z436⟩,⟨Z1212,Z5314,Z1212,Z1212⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5758 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,Z6652,Z3352,Z3352⟩⟩,⟨⟨(R u80 Z591 80),(R Z4837 u127 127),(R u80 Z591 80),(R u80 Z591 80)⟩,⟨(R u84 Z1429 84),Z5409,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2377 126),(R Z5862 u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3675,Z6858,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4057,(R Z7250 u28 28),(R u65 Z32 65)⟩,⟨Z882,(R (R (R Z4975 u29 29) u93 93) u117 117),Z882,Z882⟩,⟨(R u36 Z1819 36),(R (R Z5539 u29 29) u93 93),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2663 u116 116),Z6208,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4396 u29 29) u93 93),(R (R Z7728 u52 52) u116 116),(R u7 Z315 7)⟩,⟨Z1079,Z5217,Z1079,Z1079⟩,⟨(R u71 Z2010 71),(R Z5622 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z6496 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z479,Z4749,(R (R Z7830 u52 52) u116 116),Z479⟩,⟨(R u57 Z1250 57),(R (R Z5334 u29 29) u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2207,Z5786,Z2207,Z2207⟩,⟨Z3425,Z6708,Z3425,Z3425⟩⟩,⟨⟨(R Z651 u93 93),(R Z4870 u107 107),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5429 u29 29) u93 93),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2413,Z5988,Z2413,Z2413⟩,⟨Z3738,(R (R Z6881 u52 52) u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4116,(R (R Z7285 u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z906 84),Z5010,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,(R (R (R (R Z5558 u29 29) u93 93) u107 107) u127 127),Z1876,Z1876⟩,⟨Z2848,Z6276,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z332 71),Z4425,(R Z7753 u28 28),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R Z5238 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2047 36),(R Z5642 u127 127),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6548 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z503,(R (R Z4785 u29 29) u93 93),Z503,Z503⟩,⟨(R Z1337 u94 94),(R Z5351 u127 127),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u36 Z2253 36),(R Z5805 u107 107),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3500,Z6744,Z3500,Z3500⟩⟩,⟨⟨(R u7 Z719 7),Z4901,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,(R Z5463 u127 127),Z1637,Z1637⟩,⟨(R (R Z2475 u46 46) u64 64),Z6036,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3789,(R Z6994 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4274,(R (R (R Z7529 u28 28) u52 52) u116 116),(R u36 Z156 36)⟩,⟨(R u84 Z952 84),Z5042,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1925,(R (R Z5574 u29 29) u93 93),Z1925,Z1925⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z6380,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z4590 u107 107),Z7772,(R u80 (R u71 Z368 71) 80)⟩,⟨(R u71 Z1171 71),(R (R Z5284 u107 107) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2089 57),(R Z5731 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6600,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z561,(R (R (R Z4817 u29 29) u93 93) u107 107),Z561,Z561⟩,⟨Z1384,(R Z5381 u127 127),Z1384,Z1384⟩,⟨(R Z2291 u107 107),(R Z5837 u127 127),(R Z2291 u107 107),(R Z2291 u107 107)⟩,⟨Z3575,Z6818,Z3575,Z3575⟩⟩,⟨⟨(R u80 Z787 80),(R (R Z4938 u29 29) u93 93),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1704 65),(R Z5487 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2512 57),Z6092,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3840,Z7048,Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3986,Z7158,(R u65 Z19 65)⟩,⟨(R u1 Z814 1),Z4961,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1762 u100 100),(R (R Z5516 u29 29) u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2613,(R (R Z6164 u52 52) u116 116),Z2613,Z2613⟩⟩,⟨⟨Z289,(R (R Z4372 u29 29) u93 93),Z7652,Z289⟩,⟨(R Z1044 u29 29),Z5202,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,(R Z5607 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2957 121),Z6452,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z454,(R Z4706 u127 127),Z7809,Z454⟩,⟨(R u84 Z1219 84),Z5320,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2173,(R Z5770 u117 117),Z2173,Z2173⟩,⟨Z3373,(R (R Z6668 u52 52) u116 116),Z3373,Z3373⟩⟩,⟨⟨Z606,Z4853,Z606,Z606⟩,⟨(R u84 Z1434 84),(R Z5416 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u126 Z2386 126),(R Z5868 u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3708,Z6864,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4065 u29 29) u93 93),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R Z886 u20 20),Z4980,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u36 Z1825 36),(R (R Z5544 u29 29) u93 93),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R Z2740 u54 54) u61 61),(R (R Z6226 u52 52) u116 116),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4404 u29 29) u93 93),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u71 Z319 71)⟩,⟨Z1088,(R (R Z5225 u29 29) u93 93),Z1088,Z1088⟩,⟨(R u71 Z2018 71),(R Z5628 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3022 57),Z6508,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z483,Z4771,(R (R Z7846 u52 52) u116 116),Z483⟩,⟨(R u121 Z1271 121),(R (R Z5338 u29 29) u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2214,(R Z5790 u107 107),Z2214,Z2214⟩,⟨Z3433,Z6719,Z3433,Z3433⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z4875 u107 107) u127 127),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨Z1571,(R Z5434 u107 107),Z1571,Z1571⟩,⟨Z2420,Z5998,Z2420,Z2420⟩,⟨Z3757,(R (R Z6899 u52 52) u116 116),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4200 u29 29) u93 93),(R Z7355 u28 28),(R u65 Z70 65)⟩,⟨Z910,Z5016,Z910,Z910⟩,⟨Z1893,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1893,Z1893⟩,⟨Z2858,(R (R Z6288 u52 52) u116 116),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4450,(R Z7759 u28 28),(R u7 Z337 7)⟩,⟨(R u7 Z1141 7),(R Z5243 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2059,(R Z5647 u117 117),Z2059,Z2059⟩,⟨Z3107,(R Z6560 u28 28),Z3107,Z3107⟩⟩,⟨⟨Z520,Z4796,Z520,Z520⟩,⟨Z1341,Z5366,Z1341,Z1341⟩,⟨Z2258,(R (R Z5815 u107 107) u127 127),Z2258,Z2258⟩,⟨Z3517,(R Z6754 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4923 u29 29) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5470,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2482,Z6052,Z2482,Z2482⟩,⟨Z3821,(R (R Z7007 u52 52) u116 116),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4283,(R (R Z7562 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z998 84),Z5048,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5578 u29 29) u93 93),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R Z6396 u52 52) u116 116),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u107 107),Z7779,(R u1 Z389 1)⟩,⟨Z1177,Z5298,Z1177,Z1177⟩,⟨(R u121 Z2115 121),(R Z5739 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3319,Z6614,Z3319,Z3319⟩⟩,⟨⟨Z575,(R (R Z4821 u29 29) u93 93),Z575,Z575⟩,⟨Z1389,(R Z5388 u107 107),Z1389,Z1389⟩,⟨Z2295,(R Z5842 u127 127),Z2295,Z2295⟩,⟨Z3620,(R Z6842 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u80 Z794 80),(R Z4943 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u36 Z1715 36),Z5494,(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨(R u57 Z2525 57),Z6104,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3860,(R Z7128 u28 28),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3996 u29 29) u93 93),(R (R Z7170 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u65 Z843 65),(R (R Z4966 u29 29) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1773 36),(R (R (R Z5520 u29 29) u93 93) u127 127),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R Z2637 u52 52),Z6184,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z294,(R (R Z4380 u29 29) u93 93),(R (R Z7683 u52 52) u116 116),Z294⟩,⟨(R Z1070 u93 93),Z5206,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1987 7),Z5614,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2961 121),Z6468,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z462,Z4735,(R (R Z7815 u52 52) u116 116),Z462⟩,⟨Z1224,Z5324,Z1224,Z1224⟩,⟨Z2183,Z5776,Z2183,Z2183⟩,⟨Z3384,(R (R Z6682 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R Z625 u29 29),Z4862,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 Z1438 84),(R (R Z5421 u29 29) u93 93),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2393 126),Z5956,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3715,Z6869,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4083,Z7262,(R u1 Z40 1)⟩,⟨Z895,Z4986,Z895,Z895⟩,⟨(R u36 Z1833 36),(R (R Z5549 u29 29) u93 93),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2825,Z6244,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4408 u29 29) u93 93) u117 117),(R Z7744 u28 28),(R u71 Z324 71)⟩,⟨Z1108,(R (R Z5229 u29 29) u93 93),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z5633,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3032 57),Z6520,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z487,Z4776,Z487,Z487⟩,⟨Z1288,(R Z5343 u107 107),Z1288,Z1288⟩,⟨Z2245,(R (R Z5795 u107 107) u127 127),Z2245,Z2245⟩,⟨Z3443,Z6726,Z3443,Z3443⟩⟩,⟨⟨Z683,(R Z4879 u117 117),Z683,Z683⟩,⟨Z1585,(R Z5439 u117 117),Z1585,Z1585⟩,⟨(R (R Z2448 u107 107) u127 127),Z6008,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3762,(R Z6907 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4236,(R (R Z7375 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),(R Z5023 u107 107),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1899,(R (R Z5566 u29 29) u93 93),Z1899,Z1899⟩,⟨(R Z2876 u127 127),Z6356,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4540 u117 117),(R Z7763 u28 28),(R u7 Z344 7)⟩,⟨(R u7 Z1148 7),(R Z5267 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z5712,Z2076,Z2076⟩,⟨(R Z3121 u116 116),Z6572,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R Z541 u107 107),Z4800,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1364 u28 28),Z5371,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u36 Z2262 36),Z5820,(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3524,(R (R Z6762 u52 52) u116 116),Z3524,Z3524⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R Z4928 u107 107),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1689 65),(R Z5475 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u80 Z2489 80),Z6060,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3826,Z7018,Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4308,Z7597,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1004 84),(R (R Z5053 u117 117) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1951,(R (R (R Z5582 u29 29) u93 93) u117 117),Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z6412 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z418 65),Z4624,Z7787,(R u65 Z418 65)⟩,⟨Z1197,Z5304,Z1197,Z1197⟩,⟨(R u121 Z2128 121),(R Z5743 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R (R Z6624 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨(R u80 Z583 80),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1393,Z5397,Z1393,Z1393⟩,⟨(R (R Z2318 u46 46) u61 61),Z5850,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3653,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u80 Z798 80),Z4947,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u36 Z1726 36),(R Z5499 u117 117),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u121 Z2547 121),Z6128,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3866,(R Z7134 u28 28),Z3866,Z3866⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3882,Z7146,(R u1 Z6 1)⟩,⟨(R u80 Z805 80),(R (R Z4952 u29 29) u93 93),(R u80 Z805 80),(R u80 Z805 80)⟩,⟨Z1755,(R Z5508 u127 127),Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6142,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z267,Z4330,Z7627,Z267⟩,⟨(R u84 Z1017 84),(R (R Z5194 u29 29) u93 93),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1963,Z5598,Z1963,Z1963⟩,⟨(R u121 Z2950 121),Z6432,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4644,(R (R Z7794 u52 52) u116 116),(R u65 Z428 65)⟩,⟨Z1206,(R Z5311 u127 127),Z1206,Z1206⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5755 u107 107),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3337,Z6644,Z3337,Z3337⟩⟩,⟨⟨Z588,(R Z4834 u117 117),Z588,Z588⟩,⟨Z1426,Z5403,Z1426,Z1426⟩,⟨Z2345,(R Z5856 u127 127),Z2345,Z2345⟩,⟨Z3670,Z6853,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4019,(R Z7238 u28 28),(R u65 Z29 65)⟩,⟨Z864,(R (R Z4972 u29 29) u93 93),Z864,Z864⟩,⟨(R (R Z1815 u100 100) u107 107),(R (R Z5536 u29 29) u93 93),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2660 u116 116),Z6200,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4390 u29 29) u93 93),Z7708,(R u7 Z304 7)⟩,⟨Z1076,(R Z5213 u107 107),Z1076,Z1076⟩,⟨(R u7 Z1996 7),(R Z5619 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6486 u52 52) u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z473,Z4746,(R (R Z7825 u52 52) u116 116),Z473⟩,⟨Z1232,(R (R (R Z5331 u29 29) u93 93) u107 107),Z1232,Z1232⟩,⟨Z2194,(R Z5782 u127 127),Z2194,Z2194⟩,⟨Z3413,(R (R Z6696 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z647,(R Z4867 u127 127),Z647,Z647⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5426 u29 29) u93 93),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2407,Z5976,Z2407,Z2407⟩,⟨Z3725,(R (R Z6876 u52 52) u116 116),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4099,Z7274,(R u65 Z63 65)⟩,⟨(R u84 Z903 84),(R Z5003 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1871,Z1871⟩,⟨Z2836,Z6264,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4418 u29 29) u93 93) u127 127),(R Z7750 u28 28),(R u71 Z329 71)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5234 u29 29) u93 93) u127 127),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u36 Z2041 36),Z5638,(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u121 Z3059 121),(R Z6536 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z492,Z4782,Z492,Z492⟩,⟨Z1322,(R Z5348 u117 117),Z1322,Z1322⟩,⟨(R u36 Z2250 36),(R Z5802 u107 107),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3489,Z6740,Z3489,Z3489⟩⟩,⟨⟨(R Z703 u94 94),(R Z4894 u117 117),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5459,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z6022 u52 52) u116 116),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3780,(R (R Z6980 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4259 u29 29) u93 93),(R (R Z7510 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z947 84),Z5036,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1922 u117 117),(R (R (R Z5571 u29 29) u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6370,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4570,(R (R (R Z7768 u28 28) u52 52) u116 116),(R u80 (R u71 Z365 71) 80)⟩,⟨(R u71 Z1165 71),(R Z5279 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2082 u100 100),(R Z5719 u107 107),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),Z6592,(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨Z548,(R (R Z4813 u29 29) u93 93),Z548,Z548⟩,⟨Z1374,Z5377,Z1374,Z1374⟩,⟨Z2287,(R Z5832 u117 117),Z2287,Z2287⟩,⟨Z3564,Z6795,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z749 71),Z4935,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1700 65),(R (R Z5480 u107 107) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2501 u128 128),Z6076,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3831,Z7044,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3895,Z7153,(R u1 Z16 1)⟩,⟨(R u80 Z809 80),(R Z4957 u107 107),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R Z1759 u100 100),(R (R Z5513 u29 29) u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R Z2608 u116 116) u118 118),Z6156,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨Z272,Z4350,(R Z7645 u28 28),Z272⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5199 u107 107),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1974 u118 118),Z5603,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z2954 121),(R (R Z6444 u52 52) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z440,Z4666,Z7804,Z440⟩,⟨(R u84 Z1213 84),Z5316,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2164,(R Z5759 u107 107),Z2164,Z2164⟩,⟨Z3353,Z6656,Z3353,Z3353⟩⟩,⟨⟨Z592,Z4849,Z592,Z592⟩,⟨(R u84 Z1431 84),(R Z5411 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u126 Z2380 126),(R Z5864 u117 117),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3677,Z6859,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4058,(R Z7252 u28 28),(R u65 Z33 65)⟩,⟨Z883,(R (R Z4976 u29 29) u93 93),Z883,Z883⟩,⟨(R u36 Z1820 36),(R (R Z5540 u29 29) u93 93),(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2664 u116 116),Z6212,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4399 u29 29) u93 93),(R Z7734 u28 28),(R u7 Z316 7)⟩,⟨(R u30 Z1081 30),(R Z5221 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u71 Z2012 71),(R Z5623 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3019 57),Z6500,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z480,(R Z4750 u127 127),(R (R Z7835 u52 52) u116 116),Z480⟩,⟨(R u57 Z1251 57),(R (R Z5335 u29 29) u93 93),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,(R Z5787 u127 127),Z2210,Z2210⟩,⟨Z3427,(R (R Z6710 u52 52) u116 116),Z3427,Z3427⟩⟩,⟨⟨Z652,(R (R Z4872 u107 107) u117 117),Z652,Z652⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2415,(R Z5990 u28 28),Z2415,Z2415⟩,⟨Z3739,Z6893,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4192,Z7287,(R u65 Z67 65)⟩,⟨Z907,(R Z5012 u107 107),Z907,Z907⟩,⟨Z1879,(R (R Z5559 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2850,Z6280,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z333 71),(R Z4434 u107 107),(R Z7754 u28 28),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),Z5240,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2048 36),(R Z5643 u117 117),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6552 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z514,Z4789,Z514,Z514⟩,⟨Z1338,Z5363,Z1338,Z1338⟩,⟨Z2254,(R (R Z5806 u107 107) u127 127),Z2254,Z2254⟩,⟨Z3501,Z6745,Z3501,Z3501⟩⟩,⟨⟨(R u7 Z720 7),(R Z4903 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),(R Z5464 u107 107),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z6040,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,⟨Z3803,(R Z6997 u28 28),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z4275,Z7531,(R u36 Z159 36)⟩,⟨Z961,(R Z5043 u117 117),Z961,Z961⟩,⟨Z1928,(R (R Z5575 u29 29) u93 93),Z1928,Z1928⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6384,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4594 u107 107),(R (R Z7774 u52 52) u116 116),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u71 Z1172 71),(R Z5291 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2095 57),Z5733,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z6602,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R (R Z4818 u29 29) u93 93),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,⟨Z1385,(R Z5383 u107 107),Z1385,Z1385⟩,⟨(R (R Z2292 u100 100) u107 107),Z5838,(R (R Z2292 u100 100) u107 107),(R (R Z2292 u100 100) u107 107)⟩,⟨Z3608,(R Z6839 u28 28),Z3608,Z3608⟩⟩,⟨⟨(R u80 Z788 80),Z4939,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1706,(R Z5490 u117 117),Z1706,Z1706⟩,⟨(R u57 Z2515 57),(R (R Z6094 u52 52) u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3854,Z7083,Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z3993 u29 29) u93 93),Z7163,(R u65 Z20 65)⟩,⟨(R u1 Z817 1),(R Z4962 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1763,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1763,Z1763⟩,⟨Z2632,Z6168,Z2632,Z2632⟩⟩,⟨⟨Z290,(R (R Z4377 u29 29) u93 93),Z7656,Z290⟩,⟨Z1046,Z5203,Z1046,Z1046⟩,⟨(R u7 Z1981 7),(R Z5608 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2958 121),(R Z6456 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z456,(R Z4709 u117 117),(R (R Z7810 u52 52) u116 116),Z456⟩,⟨(R u84 Z1220 84),Z5321,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2175,Z5771,Z2175,Z2175⟩,⟨Z3375,Z6672,Z3375,Z3375⟩⟩,⟨⟨(R Z620 u29 29),Z4856,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1435 84),(R Z5417 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2388 126),(R Z5869 u117 117),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3710,Z6865,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4067 u29 29) u93 93),(R Z7256 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z891 84),Z4981,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1827 36),(R (R Z5545 u29 29) u93 93),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6228 u52 52) u116 116),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4405 u29 29) u93 93) u117 117),(R Z7740 u28 28),(R u71 Z320 71)⟩,⟨(R u30 Z1090 30),(R (R (R Z5226 u29 29) u93 93) u107 107),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2019 71),Z5629,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3029 57),Z6512,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z484,Z4773,(R (R Z7849 u52 52) u116 116),Z484⟩,⟨(R u121 Z1276 121),(R (R (R Z5339 u29 29) u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2242,(R (R Z5792 u107 107) u117 117),Z2242,Z2242⟩,⟨Z3434,Z6720,Z3434,Z3434⟩⟩,⟨⟨(R u80 Z679 80),Z4876,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1574 u29 29),Z5436,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2423,Z6000,Z2423,Z2423⟩,⟨Z3758,Z6903,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4201,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨Z915,Z5018,Z915,Z915⟩,⟨Z1894,(R (R Z5563 u29 29) u93 93),Z1894,Z1894⟩,⟨(R (R Z2872 u117 117) u127 127),Z6292,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4518 u107 107),(R Z7760 u28 28),(R u7 Z338 7)⟩,⟨(R u7 Z1143 7),Z5244,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2064,(R (R Z5649 u117 117) u127 127),Z2064,Z2064⟩,⟨(R (R Z3118 u116 116) u128 128),(R (R (R Z6562 u28 28) u52 52) u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨Z522,Z4797,Z522,Z522⟩,⟨Z1355,Z5367,Z1355,Z1355⟩,⟨(R u36 Z2259 36),(R (R Z5816 u107 107) u127 127),(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3519,Z6755,Z3519,Z3519⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4924,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1659,Z5471,Z1659,Z1659⟩,⟨(R u80 Z2484 80),Z6054,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3823,Z7011,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4286,(R Z7590 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z999 84),(R Z5050 u127 127),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5579 u29 29) u93 93),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6400,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4614 u107 107),(R (R Z7780 u52 52) u116 116),(R u1 Z392 1)⟩,⟨Z1182,(R Z5299 u117 117),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5740,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3320,Z6616,Z3320,Z3320⟩⟩,⟨⟨(R u80 Z577 80),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1390,(R (R Z5389 u107 107) u127 127),Z1390,Z1390⟩,⟨Z2310,(R Z5843 u117 117),Z2310,Z2310⟩,⟨Z3644,(R Z6843 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u80 Z795 80),Z4944,(R u80 Z795 80),(R u80 Z795 80)⟩,⟨Z1720,(R Z5495 u117 117),Z1720,Z1720⟩,⟨(R u121 Z2535 121),Z6108,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3861,(R Z7130 u28 28),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3998,Z7203,(R u65 Z25 65)⟩,⟨(R u65 Z849 65),(R (R Z4968 u29 29) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1791,(R (R Z5532 u29 29) u93 93),Z1791,Z1791⟩,⟨Z2651,Z6188,Z2651,Z2651⟩⟩,⟨⟨Z295,(R (R Z4383 u29 29) u93 93),(R Z7690 u28 28),Z295⟩,⟨(R Z1072 u117 117),(R Z5207 u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2962 121),Z6472,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z467,Z4736,(R (R Z7817 u52 52) u116 116),Z467⟩,⟨(R u84 Z1225 84),(R Z5326 u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2185,(R Z5778 u127 127),Z2185,Z2185⟩,⟨Z3385,(R (R Z6684 u52 52) u116 116),Z3385,Z3385⟩⟩,⟨⟨Z626,Z4863,Z626,Z626⟩,⟨Z1439,(R (R (R Z5422 u29 29) u93 93) u107 107),Z1439,Z1439⟩,⟨(R u126 Z2394 126),Z5958,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3716,Z6870,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4086 u107 107),(R (R Z7263 u52 52) u116 116),(R u1 Z41 1)⟩,⟨Z897,(R Z4987 u117 117),Z897,Z897⟩,⟨(R u36 Z1836 36),(R (R (R Z5550 u29 29) u93 93) u127 127),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2826,Z6248,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4411 u29 29) u93 93),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u71 Z325 71)⟩,⟨Z1114,(R (R Z5230 u29 29) u93 93),Z1114,Z1114⟩,⟨Z2030,(R Z5634 u117 117),Z2030,Z2030⟩,⟨(R u57 Z3033 57),Z6524,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z488,Z4777,Z488,Z488⟩,⟨(R u30 Z1293 30),Z5344,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2246,(R Z5796 u107 107),Z2246,Z2246⟩,⟨Z3445,Z6727,Z3445,Z3445⟩⟩,⟨⟨Z687,Z4880,Z687,Z687⟩,⟨(R (R Z1601 u93 93) u127 127),Z5440,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2449 u107 107),Z6012,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3763,Z6909,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4240 u117 117),(R (R Z7381 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u20 20),(R Z5024 u107 107),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,(R (R Z5567 u29 29) u93 93),Z1902,Z1902⟩,⟨(R (R Z2877 u117 117) u127 127),Z6358,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z4548,(R (R (R Z7764 u28 28) u52 52) u116 116),(R u71 Z361 71)⟩,⟨(R u7 Z1149 7),(R Z5268 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u100 100),(R Z5713 u117 117),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6576,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R Z543 u107 107),Z4803,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R Z1365 u28 28),(R Z5372 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2265,Z5821,Z2265,Z2265⟩,⟨Z3545,(R Z6769 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),Z4931,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),(R Z5476 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2491,(R Z6064 u28 28),Z2491,Z2491⟩,⟨Z3827,(R (R Z7020 u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4314 u29 29) u93 93),(R (R Z7603 u52 52) u116 116),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1007 84),Z5054,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1954,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1954,Z1954⟩,⟨(R u57 Z2946 57),Z6416,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4630,(R (R Z7789 u52 52) u116 116),(R u65 Z421 65)⟩,⟨Z1198,(R Z5306 u127 127),Z1198,Z1198⟩,⟨(R Z2131 u107 107),Z5745,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3325,Z6628,Z3325,Z3325⟩⟩,⟨⟨(R u80 Z584 80),Z4827,(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1421,Z5398,Z1421,Z1421⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5851 u127 127),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3656,(R Z6847 u28 28),Z3656,Z3656⟩⟩,⟨⟨(R u80 Z799 80),(R Z4948 u117 117),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1729,(R Z5502 u127 127),Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z6130 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3868,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3883,Z7147,(R u1 Z7 1)⟩,⟨(R u80 Z806 80),Z4953,(R u80 Z806 80),(R u80 Z806 80)⟩,⟨Z1756,(R (R Z5510 u29 29) u93 93),Z1756,Z1756⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6144,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z268,Z4331,(R (R Z7628 u52 52) u116 116),Z268⟩,⟨(R (R u84 Z1018 84) u116 116),Z5195,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1968,(R Z5599 u107 107),Z1968,Z1968⟩,⟨(R u121 Z2951 121),Z6436,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4646 u127 127),(R (R Z7796 u52 52) u116 116),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R Z5312 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2160 u58 58),(R Z5756 u107 107),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,(R (R Z6646 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z589 80),Z4835,(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1427,Z5405,Z1427,Z1427⟩,⟨Z2346,(R Z5857 u117 117),Z2346,Z2346⟩,⟨Z3672,(R (R Z6854 u52 52) u116 116),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4022,(R Z7248 u28 28),(R u65 Z30 65)⟩,⟨Z871,(R (R Z4973 u29 29) u93 93),Z871,Z871⟩,⟨(R (R Z1816 u100 100) u107 107),(R (R Z5537 u29 29) u93 93),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2661 u116 116),Z6202,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4391 u29 29) u93 93),Z7714,(R u7 Z305 7)⟩,⟨Z1077,Z5214,Z1077,Z1077⟩,⟨(R u7 Z1997 7),(R Z5620 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6488 u52 52) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z476,(R Z4747 u117 117),Z7827,Z476⟩,⟨Z1235,(R (R Z5332 u29 29) u93 93),Z1235,Z1235⟩,⟨Z2196,(R Z5783 u117 117),Z2196,Z2196⟩,⟨Z3417,Z6700,Z3417,Z3417⟩⟩,⟨⟨(R Z649 u93 93),(R Z4868 u107 107),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2411,Z5980,Z2411,Z2411⟩,⟨Z3735,Z6878,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4102,(R (R Z7276 u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z904 84),(R Z5008 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1873,(R (R (R (R Z5555 u29 29) u93 93) u107 107) u117 117),Z1873,Z1873⟩,⟨Z2838,Z6268,Z2838,Z2838⟩⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4419 u29 29) u93 93) u127 127),(R Z7751 u28 28),(R u71 Z330 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5236,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u36 Z2042 36),(R Z5639 u117 117),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R (R Z3069 u107 107) u127 127),(R Z6542 u28 28),(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨Z493,(R Z4783 u127 127),Z493,Z493⟩,⟨Z1328,Z5349,Z1328,Z1328⟩,⟨(R u36 Z2251 36),(R (R Z5803 u107 107) u117 117),(R u36 Z2251 36),(R u36 Z2251 36)⟩,⟨Z3491,Z6741,Z3491,Z3491⟩⟩,⟨⟨Z705,(R Z4897 u127 127),Z705,Z705⟩,⟨Z1606,(R Z5460 u117 117),Z1606,Z1606⟩,⟨Z2454,(R (R Z6024 u52 52) u116 116),Z2454,Z2454⟩,⟨Z3782,(R (R Z6990 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4260 u29 29) u93 93),(R (R Z7520 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z948 84),Z5037,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1923 u117 117),(R (R Z5572 u29 29) u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6372,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),Z4582,Z7769,(R u71 Z366 71)⟩,⟨(R u71 Z1167 71),(R Z5282 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,Z5725,Z2083,Z2083⟩,⟨Z3231,(R (R Z6594 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z550,(R (R Z4815 u29 29) u93 93),Z550,Z550⟩,⟨Z1375,Z5379,Z1375,Z1375⟩,⟨(R (R Z2289 u100 100) u107 107),(R (R Z5834 u117 117) u127 127),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3572,Z6802,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R Z4936 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1701 65),Z5481,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2507,Z6080,Z2507,Z2507⟩,⟨Z3833,Z7046,Z3833,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3974,Z7154,(R u1 Z17 1)⟩,⟨(R u80 Z810 80),Z4959,(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R Z1760 u100 100),(R (R Z5514 u29 29) u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R Z2611 u118 118),Z6160,(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨Z287,(R Z4367 u127 127),(R Z7648 u28 28),Z287⟩,⟨(R (R u84 Z1022 84) u116 116),Z5200,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1975 u118 118),(R Z5604 u117 117),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z2955 121),Z6448,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z452,Z4668,(R (R Z7806 u52 52) u116 116),Z452⟩,⟨(R u84 Z1215 84),Z5317,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2166,(R (R Z5760 u107 107) u127 127),Z2166,Z2166⟩,⟨Z3357,Z6664,Z3357,Z3357⟩⟩,⟨⟨Z596,(R Z4850 u107 107),Z596,Z596⟩,⟨Z1432,(R (R Z5414 u117 117) u127 127),Z1432,Z1432⟩,⟨(R u126 Z2382 126),Z5866,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3689,Z6860,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4059,(R Z7253 u28 28),(R u65 Z34 65)⟩,⟨Z884,(R (R Z4977 u29 29) u93 93),Z884,Z884⟩,⟨(R u36 Z1822 36),(R (R (R Z5541 u29 29) u93 93) u127 127),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2665,Z6216,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4400 u29 29) u93 93),(R Z7737 u28 28),(R u7 Z317 7)⟩,⟨Z1082,(R (R Z5222 u29 29) u93 93),Z1082,Z1082⟩,⟨(R u71 Z2013 71),(R (R Z5624 u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3020 57),Z6504,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z481,Z4768,(R (R Z7838 u52 52) u116 116),Z481⟩,⟨(R u121 Z1265 121),(R (R (R Z5336 u29 29) u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z5788 u127 127),Z2212,Z2212⟩,⟨Z3428,(R (R Z6712 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z4873 u107 107),Z657,Z657⟩,⟨Z1553,Z5432,Z1553,Z1553⟩,⟨Z2417,(R Z5992 u28 28),Z2417,Z2417⟩,⟨Z3754,Z6895,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4197 u29 29) u93 93),(R (R Z7288 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z908,Z5014,Z908,Z908⟩,⟨Z1885,(R (R Z5560 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2851,Z6284,Z2851,Z2851⟩⟩,⟨⟨Z334,(R Z4436 u107 107),(R Z7755 u28 28),Z334⟩,⟨(R u7 Z1137 7),Z5241,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u36 Z2049 36),Z5644,(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6554 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z515,Z4793,Z515,Z515⟩,⟨(R Z1339 u94 94),(R Z5364 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u36 Z2256 36),(R (R Z5810 u107 107) u127 127),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3505,(R (R Z6746 u52 52) u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),Z4921,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),Z5467,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),Z6046,(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3805,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4277 u107 107),(R (R Z7537 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z969,Z5044,Z969,Z969⟩,⟨Z1931,(R (R (R Z5576 u29 29) u93 93) u127 127),Z1931,Z1931⟩,⟨(R (R Z2928 u118 118) u128 128),Z6392,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4600 u107 107),Z7775,(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),Z5296,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2097 57),Z5736,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3317,Z6604,Z3317,Z3317⟩⟩,⟨⟨(R (R Z571 u16 16) u28 28),(R (R Z4819 u29 29) u93 93),(R (R Z571 u16 16) u28 28),(R (R Z571 u16 16) u28 28)⟩,⟨Z1387,(R Z5384 u107 107),Z1387,Z1387⟩,⟨(R (R Z2293 u100 100) u107 107),Z5840,(R (R Z2293 u100 100) u107 107),(R (R Z2293 u100 100) u107 107)⟩,⟨Z3610,(R Z6840 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u80 Z790 80),Z4941,(R u80 Z790 80),(R u80 Z790 80)⟩,⟨Z1712,Z5491,Z1712,Z1712⟩,⟨(R u57 Z2518 57),(R (R Z6096 u52 52) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3858,Z7084,Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3994 u29 29) u93 93),(R (R Z7165 u52 52) u116 116),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4963,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1764 u100 100),(R (R Z5518 u29 29) u93 93),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2634 u52 52),Z6172,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z292,(R (R Z4378 u29 29) u93 93),(R (R Z7658 u52 52) u116 116),Z292⟩,⟨(R Z1047 u29 29),(R Z5204 u117 117),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1984 7),Z5610,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2959 121),Z6460,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z459,(R Z4716 u117 117),Z7812,Z459⟩,⟨(R u84 Z1221 84),Z5322,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2177,Z5772,Z2177,Z2177⟩,⟨Z3378,Z6676,Z3378,Z3378⟩⟩,⟨⟨Z621,(R Z4859 u107 107),Z621,Z621⟩,⟨Z1436,(R (R Z5418 u29 29) u93 93),Z1436,Z1436⟩,⟨(R u126 Z2390 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3712,Z6866,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4068 u29 29) u93 93),Z7258,(R u1 Z38 1)⟩,⟨(R u84 Z892 84),(R Z4982 u107 107),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1829 36),(R (R (R Z5547 u29 29) u93 93) u117 117),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6232,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4406 u29 29) u93 93) u117 117),(R Z7741 u28 28),(R u71 Z321 71)⟩,⟨Z1103,(R (R Z5227 u29 29) u93 93),Z1103,Z1103⟩,⟨(R u71 Z2021 71),(R Z5631 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3030 57),Z6514,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z485,Z4774,(R (R Z7851 u52 52) u116 116),Z485⟩,⟨(R u121 Z1277 121),Z5341,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2243,(R Z5793 u107 107),Z2243,Z2243⟩,⟨Z3437,Z6723,Z3437,Z3437⟩⟩,⟨⟨(R u80 Z680 80),Z4877,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R Z1577 u29 29),Z5437,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2425,Z6002,Z2425,Z2425⟩,⟨Z3759,Z6905,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z88,Z4204,(R Z7358 u28 28),Z88⟩,⟨Z917,Z5019,Z917,Z917⟩,⟨Z1895,(R (R Z5564 u29 29) u93 93),Z1895,Z1895⟩,⟨(R (R Z2873 u117 117) u127 127),Z6352,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4524,(R (R (R Z7761 u28 28) u52 52) u116 116),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),Z5245,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2070,(R Z5652 u127 127),Z2070,Z2070⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R (R Z6564 u28 28) u52 52) u116 116),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z531,(R Z4798 u127 127),Z531,Z531⟩,⟨Z1358,Z5368,Z1358,Z1358⟩,⟨(R u36 Z2260 36),Z5818,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3521,Z6757,Z3521,Z3521⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4926,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1666 1),(R Z5473 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2485,Z6056,Z2485,Z2485⟩,⟨Z3824,Z7012,Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4294,(R Z7593 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1001 84),(R Z5051 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z5580 u29 29) u93 93) u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6404,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4618 u107 107) u127 127),Z7783,(R u1 Z398 1)⟩,⟨Z1184,Z5301,Z1184,Z1184⟩,⟨(R u121 Z2119 121),Z5741,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3321,Z6620,Z3321,Z3321⟩⟩,⟨⟨(R u80 Z578 80),(R (R Z4823 u29 29) u93 93),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1391,Z5391,Z1391,Z1391⟩,⟨Z2313,Z5844,Z2313,Z2313⟩,⟨Z3645,(R Z6844 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u80 Z796 80),Z4945,(R u80 Z796 80),(R u80 Z796 80)⟩,⟨(R u36 Z1723 36),Z5496,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u121 Z2541 121),Z6120,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3862,(R Z7132 u28 28),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4010,Z7204,(R u65 Z26 65)⟩,⟨(R u65 Z854 65),(R (R Z4969 u29 29) u93 93),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1803,(R (R (R Z5533 u29 29) u93 93) u107 107),Z1803,Z1803⟩,⟨Z2656,Z6192,Z2656,Z2656⟩⟩,⟨⟨Z296,(R (R Z4384 u29 29) u93 93),(R Z7693 u28 28),Z296⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5208 u29 29) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1992 7),(R Z5616 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2963 121),Z6476,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z469,(R (R Z4737 u29 29) u93 93),Z7819,Z469⟩,⟨(R u84 Z1226 84),(R (R Z5327 u29 29) u93 93),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2186,(R Z5779 u117 117),Z2186,Z2186⟩,⟨Z3386,Z6688,Z3386,Z3386⟩⟩,⟨⟨Z629,(R Z4864 u117 117),Z629,Z629⟩,⟨(R u84 Z1440 84),(R (R Z5423 u29 29) u93 93),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3718,(R (R Z6872 u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4091,Z7266,(R u1 Z43 1)⟩,⟨Z899,Z4988,Z899,Z899⟩,⟨(R (R u36 Z1839 36) u52 52),(R (R (R Z5551 u29 29) u93 93) u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨Z2827,Z6252,Z2827,Z2827⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4414 u29 29) u93 93),(R Z7747 u28 28),(R u71 Z326 71)⟩,⟨(R Z1123 u94 94),(R (R (R Z5231 u29 29) u93 93) u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u36 Z2031 36),Z5635,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u57 Z3034 57),(R (R Z6526 u52 52) u116 116),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z489,Z4778,Z489,Z489⟩,⟨(R u30 Z1305 30),Z5345,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2247 36),(R Z5799 u107 107),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3446,Z6731,Z3446,Z3446⟩⟩,⟨⟨(R u80 Z689 80),Z4883,(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5442 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6014,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3775,Z6911,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4248,(R (R Z7390 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5025 u107 107) u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1919,(R (R (R Z5568 u29 29) u93 93) u117 117),Z1919,Z1919⟩,⟨Z2878,Z6360,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4554 u107 107),(R Z7765 u28 28),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u71 Z1158 71),Z5270,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z5714,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6580,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z544 u107 107),(R Z4804 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R Z1366 u28 28),(R Z5373 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2280,(R Z5828 u117 117),Z2280,Z2280⟩,⟨Z3546,Z6775,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z4932,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1694 65),(R (R Z5477 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u80 Z2493 80),Z6068,(R u80 Z2493 80),(R u80 Z2493 80)⟩,⟨Z3828,(R (R Z7032 u52 52) u116 116),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4316 u29 29) u93 93),Z7608,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5055 u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1955,(R (R Z5584 u29 29) u93 93),Z1955,Z1955⟩,⟨(R u57 Z2947 57),Z6420,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4632,Z7791,(R u65 Z422 65)⟩,⟨(R Z1203 u20 20),(R Z5307 u117 117),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2136,(R Z5746 u127 127),Z2136,Z2136⟩,⟨Z3326,Z6632,Z3326,Z3326⟩⟩,⟨⟨(R u80 Z585 80),Z4828,(R u80 Z585 80),(R u80 Z585 80)⟩,⟨(R u84 Z1422 84),Z5400,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5852 u127 127),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3658,Z6848,Z3658,Z3658⟩⟩,⟨⟨(R u80 Z800 80),Z4949,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1743,(R Z5503 u117 117),Z1743,Z1743⟩,⟨Z2560,(R Z6132 u28 28),Z2560,Z2560⟩,⟨Z3875,Z7138,Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3884,Z7148,(R u1 Z10 1)⟩,⟨(R u80 Z807 80),Z4955,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨Z1757,(R (R Z5511 u29 29) u93 93),Z1757,Z1757⟩,⟨Z2596,Z6148,Z2596,Z2596⟩⟩,⟨⟨Z269,(R Z4334 u107 107),(R (R Z7630 u52 52) u116 116),Z269⟩,⟨(R (R u84 Z1019 84) u116 116),Z5197,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R Z1971 u118 118),Z5601,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z2952 121),Z6440,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4648 u127 127),Z7800,(R u65 Z431 65)⟩,⟨(R u84 Z1209 84),(R (R Z5313 u29 29) u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R (R Z5757 u107 107) u117 117),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R (R Z6648 u52 52) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z590 80),Z4836,(R u80 Z590 80),(R u80 Z590 80)⟩,⟨(R u84 Z1428 84),(R Z5407 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2347,Z5860,Z2347,Z2347⟩,⟨Z3674,Z6857,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4042,(R Z7249 u28 28),(R u65 Z31 65)⟩,⟨Z873,(R (R Z4974 u29 29) u93 93),Z873,Z873⟩,⟨(R Z1817 u107 107),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2662 u116 116),Z6204,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4392 u29 29) u93 93),(R (R Z7716 u52 52) u116 116),(R u7 Z314 7)⟩,⟨(R u30 Z1078 30),Z5216,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2007 71),(R (R Z5621 u107 107) u117 117),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6492,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z478,Z4748,(R (R Z7828 u52 52) u116 116),Z478⟩,⟨(R u57 Z1239 57),(R (R Z5333 u29 29) u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,(R (R Z5785 u117 117) u127 127),Z2198,Z2198⟩,⟨Z3422,(R (R Z6704 u52 52) u116 116),Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),(R Z4869 u107 107),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5428 u29 29) u93 93),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2412,Z5984,Z2412,Z2412⟩,⟨Z3737,(R (R Z6879 u52 52) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4114,Z7278,(R u65 Z65 65)⟩,⟨(R u84 Z905 84),Z5009,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1874,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1874,Z1874⟩,⟨Z2839,Z6272,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4420 u29 29) u93 93) u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u71 Z331 71)⟩,⟨Z1129,Z5237,Z1129,Z1129⟩,⟨Z2044,Z5640,Z2044,Z2044⟩,⟨Z3071,(R Z6544 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z497,Z4784,Z497,Z497⟩,⟨(R Z1336 u94 94),Z5350,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2252,(R Z5804 u107 107),Z2252,Z2252⟩,⟨Z3498,Z6743,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z716 7),(R Z4899 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u30 Z1608 30),Z5461,(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2459,Z6028,Z2459,Z2459⟩,⟨Z3787,(R Z6993 u28 28),Z3787,Z3787⟩⟩⟩,⟨⟨⟨Z141,Z4264,(R Z7527 u28 28),Z141⟩,⟨(R u84 Z950 84),(R Z5038 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1924,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1924,Z1924⟩,⟨Z2914,Z6376,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z367 71),Z4584,Z7771,(R u71 Z367 71)⟩,⟨(R u71 Z1169 71),(R Z5283 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2086 57),(R Z5728 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z6596 u52 52) u116 116),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z555,(R (R Z4816 u29 29) u93 93),Z555,Z555⟩,⟨Z1378,Z5380,Z1378,Z1378⟩,⟨(R (R Z2290 u100 100) u107 107),(R Z5836 u127 127),(R (R Z2290 u100 100) u107 107),(R (R Z2290 u100 100) u107 107)⟩,⟨Z3574,Z6814,Z3574,Z3574⟩⟩,⟨⟨(R u80 Z785 80),Z4937,(R u80 Z785 80),(R u80 Z785 80)⟩,⟨(R u65 Z1703 65),Z5483,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2509 57),Z6084,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3835,Z7047,Z3835,Z3835⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3975,(R (R Z7156 u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z811,Z4960,Z811,Z811⟩,⟨(R Z1761 u100 100),(R (R Z5515 u29 29) u93 93),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2612 u116 116) u118 118),(R (R Z6162 u52 52) u116 116),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z288,(R (R Z4371 u29 29) u93 93),(R (R (R Z7650 u28 28) u52 52) u116 116),Z288⟩,⟨Z1023,Z5201,Z1023,Z1023⟩,⟨(R Z1976 u118 118),Z5605,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z2956 121),Z6450,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z453,(R Z4672 u127 127),Z7808,Z453⟩,⟨Z1217,(R Z5318 u107 107),Z1217,Z1217⟩,⟨Z2171,Z5768,Z2171,Z2171⟩,⟨Z3372,(R (R Z6666 u52 52) u116 116),Z3372,Z3372⟩⟩,⟨⟨Z599,Z4851,Z599,Z599⟩,⟨Z1433,Z5415,Z1433,Z1433⟩,⟨(R u126 Z2384 126),(R Z5867 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3707,(R (R Z6861 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z35,Z4062,(R Z7254 u28 28),Z35⟩,⟨(R Z885 u20 20),(R (R (R Z4978 u29 29) u93 93) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1823 36),(R (R (R Z5542 u29 29) u93 93) u107 107),(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨Z2735,Z6224,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4403 u29 29) u93 93),(R Z7738 u28 28),(R u71 Z318 71)⟩,⟨(R u30 Z1087 30),(R (R Z5224 u29 29) u93 93),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2016 71),Z5626,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3021 57),Z6506,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z482,(R (R Z4770 u29 29) u93 93),(R (R Z7844 u52 52) u116 116),Z482⟩,⟨(R u121 Z1270 121),(R (R Z5337 u29 29) u93 93),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2213,(R Z5789 u107 107),Z2213,Z2213⟩,⟨Z3430,Z6717,Z3430,Z3430⟩⟩,⟨⟨(R u30 Z658 30),(R Z4874 u107 107),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1560,Z5433,Z1560,Z1560⟩,⟨Z2418,Z5996,Z2418,Z2418⟩,⟨Z3756,Z6896,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4199 u29 29) u93 93),(R (R Z7292 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z909,Z5015,Z909,Z909⟩,⟨Z1888,(R (R Z5561 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2857,(R (R Z6286 u52 52) u116 116),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z335 7),Z4448,(R (R (R Z7757 u28 28) u52 52) u116 116),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),Z5242,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2054,(R Z5646 u127 127),Z2054,Z2054⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6556 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,Z4794,Z519,Z519⟩,⟨(R Z1340 u94 94),Z5365,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u36 Z2257 36),(R Z5814 u107 107),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3506,Z6747,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),Z4922,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1649 80),Z5468,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨Z2481,Z6048,Z2481,Z2481⟩,⟨Z3806,Z7001,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4278 u107 107),Z7548,(R Z189 u100 100)⟩,⟨(R u84 Z997 84),(R Z5046 u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1937,(R (R (R Z5577 u29 29) u93 93) u117 117),Z1937,Z1937⟩,⟨(R (R Z2929 u116 116) u128 128),(R (R Z6394 u52 52) u116 116),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨Z387,(R Z4602 u107 107),Z7778,Z387⟩,⟨(R u71 Z1175 71),(R Z5297 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2099 57),Z5738,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3318,Z6612,Z3318,Z3318⟩⟩,⟨⟨(R u80 Z573 80),(R (R Z4820 u29 29) u93 93),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨Z1388,(R Z5387 u107 107),Z1388,Z1388⟩,⟨(R Z2294 u100 100),Z5841,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3613,(R Z6841 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u80 Z791 80),Z4942,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u36 Z1714 36),(R Z5493 u127 127),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R u57 Z2524 57),Z6100,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3859,Z7107,Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3995 u29 29) u93 93),(R (R Z7168 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u65 Z840 65),Z4964,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1765,(R (R Z5519 u29 29) u93 93),Z1765,Z1765⟩,⟨(R Z2635 u52 52),Z6180,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z293,(R (R Z4379 u29 29) u93 93),Z7682,Z293⟩,⟨(R Z1049 u29 29),Z5205,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),Z5611,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2960 121),Z6464,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z461,Z4734,(R (R Z7813 u52 52) u116 116),Z461⟩,⟨Z1223,(R Z5323 u117 117),Z1223,Z1223⟩,⟨Z2180,(R Z5775 u117 117),Z2180,Z2180⟩,⟨Z3382,Z6680,Z3382,Z3382⟩⟩,⟨⟨(R Z623 u29 29),Z4861,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u84 Z1437 84),(R (R Z5420 u29 29) u93 93),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u126 Z2391 126),(R Z5872 u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3713,(R (R Z6867 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4082,Z7261,(R u1 Z39 1)⟩,⟨(R u84 Z894 84),Z4985,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1831 36),(R (R Z5548 u29 29) u93 93),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6240,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4407 u29 29) u93 93) u117 117),(R Z7743 u28 28),(R u71 Z322 71)⟩,⟨Z1105,(R (R Z5228 u29 29) u93 93),Z1105,Z1105⟩,⟨(R u71 Z2022 71),Z5632,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3031 57),Z6516,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z486,(R Z4775 u107 107),Z486,Z486⟩,⟨(R Z1282 u93 93),Z5342,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u36 Z2244 36),(R Z5794 u107 107),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3439,Z6725,Z3439,Z3439⟩⟩,⟨⟨(R u80 Z682 80),Z4878,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1584,Z5438,Z1584,Z1584⟩,⟨Z2427,Z6004,Z2427,Z2427⟩,⟨Z3760,Z6906,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4232,Z7366,(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,(R Z5020 u127 127),Z935,Z935⟩,⟨Z1897,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1897,Z1897⟩,⟨(R (R Z2875 u117 117) u127 127),Z6354,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),Z4533,(R Z7762 u28 28),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5246 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2072,Z5710,Z2072,Z2072⟩,⟨(R Z3120 u128 128),(R Z6568 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z540,(R (R Z4799 u29 29) u93 93),Z540,Z540⟩,⟨(R Z1362 u28 28),Z5370,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2261,(R Z5819 u117 117),Z2261,Z2261⟩,⟨Z3522,Z6761,Z3522,Z3522⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4927,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1672 1),(R Z5474 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u80 Z2487 80),Z6058,(R u80 Z2487 80),(R u80 Z2487 80)⟩,⟨Z3825,Z7013,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4306,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1002 84),(R Z5052 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R (R (R Z5581 u29 29) u93 93) u117 117),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2941 57),Z6408,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4619 u107 107) u127 127),(R (R Z7785 u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1196,(R Z5303 u117 117),Z1196,Z1196⟩,⟨(R u121 Z2126 121),(R Z5742 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z6622 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u80 Z579 80),(R (R Z4824 u29 29) u93 93),(R u80 Z579 80),(R u80 Z579 80)⟩,⟨Z1392,(R Z5393 u117 117),Z1392,Z1392⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5846 u127 127),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3649,(R Z6845 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u80 Z797 80),Z4946,(R u80 Z797 80),(R u80 Z797 80)⟩,⟨(R u36 Z1724 36),Z5497,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u121 Z2542 121),Z6124,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3863,(R Z7133 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4014 u107 107),Z7227,(R u65 Z27 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4970 u29 29) u93 93) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1813 u100 100) u107 107),(R (R Z5534 u29 29) u93 93),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2657,(R Z6194 u28 28),Z2657,Z2657⟩⟩,⟨⟨Z297,(R (R (R Z4387 u29 29) u93 93) u107 107),(R (R (R Z7695 u28 28) u52 52) u116 116),Z297⟩,⟨(R (R Z1074 u93 93) u117 117),Z5209,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5617 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2964 121),Z6480,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z470,(R Z4742 u107 107),(R (R Z7821 u52 52) u116 116),Z470⟩,⟨(R u84 Z1227 84),(R (R Z5329 u29 29) u93 93),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2187,Z5780,Z2187,Z2187⟩,⟨Z3388,Z6692,Z3388,Z3388⟩⟩,⟨⟨Z632,Z4865,Z632,Z632⟩,⟨Z1443,(R (R Z5424 u29 29) u93 93),Z1443,Z1443⟩,⟨Z2402,Z5964,Z2402,Z2402⟩,⟨Z3719,Z6874,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,Z7267,(R u1 Z45 1)⟩,⟨(R u84 Z901 84),Z4989,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R u36 Z1842 36) u52 52),(R (R (R Z5552 u29 29) u93 93) u107 107),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨Z2828,(R Z6256 u28 28),Z2828,Z2828⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4415 u29 29) u93 93),(R Z7748 u28 28),(R u71 Z327 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5232 u29 29) u93 93),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u36 Z2035 36),Z5636,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u121 Z3046 121),(R (R Z6528 u52 52) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z490,Z4779,Z490,Z490⟩,⟨(R (R Z1312 u28 28) u58 58),Z5346,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2248,(R Z5800 u107 107),Z2248,Z2248⟩,⟨Z3447,(R Z6738 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u80 Z691 80),Z4887,(R u80 Z691 80),(R u80 Z691 80)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5455 u107 107),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R Z2451 u127 127),Z6016,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3776,Z6912,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4252 u127 127),Z7392,(R u71 (R u65 Z115 65) 71)⟩,⟨Z943,(R Z5026 u107 107),Z943,Z943⟩,⟨(R Z1920 u117 117),(R (R Z5569 u29 29) u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2888,(R Z6364 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z363 71),(R Z4555 u107 107),(R (R (R Z7766 u28 28) u52 52) u116 116),(R u71 Z363 71)⟩,⟨(R u71 Z1161 71),Z5275,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u100 100),Z5715,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u126 Z3198 126),Z6584,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z545 u107 107),Z4808,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1372,Z5375,Z1372,Z1372⟩,⟨Z2281,Z5829,Z2281,Z2281⟩,⟨Z3547,(R (R Z6777 u52 52) u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),(R Z4933 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1695 65),(R Z5478 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2495 80),Z6072,(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3829,Z7037,Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4328,Z7614,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1010 84),(R Z5056 u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,(R (R (R Z5585 u29 29) u93 93) u127 127),Z1957,Z1957⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6424,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4633 u117 117),(R (R Z7792 u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R Z1204 u20 20),(R (R Z5309 u117 117) u127 127),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2151,Z5750,Z2151,Z2151⟩,⟨Z3333,Z6636,Z3333,Z3333⟩⟩,⟨⟨Z586,(R Z4829 u107 107),Z586,Z586⟩,⟨Z1423,Z5401,Z1423,Z1423⟩,⟨Z2342,Z5854,Z2342,Z2342⟩,⟨Z3661,Z6849,Z3661,Z3661⟩⟩,⟨⟨(R u80 Z803 80),Z4950,(R u80 Z803 80),(R u80 Z803 80)⟩,⟨Z1744,(R (R Z5505 u117 117) u127 127),Z1744,Z1744⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6136,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3880,Z7141,Z3880,Z3880⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36045 ok36045)
