import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1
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
private def s21444 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 100062269800502) (lf 90117) (lf 90117)) (node (lf 3288670217) (lf 7674593206973476683784) (lf 3288670217) (lf 3288670217)) (lf 62127843418185) (lf 3539301)) (node (node (lf 352267) (lf 1035933475465379904) (lf 352267) (lf 352267)) (node (lf 1433771) (lf 7674728331454972461094) (lf 1433771) (lf 1433771)) (lf 15772475619) (lf 100062269456395)) (node (node (lf 12013723795) (lf 128650914381920) (lf 12013723795) (lf 12013723795)) (lf 32439015923739) (lf 1085497268139327664) (lf 774704902646890524)) (node (node (lf 1318945) (lf 134705745002532) (lf 1318945) (lf 1318945)) (lf 1630279) (lf 3195173) (lf 1035920281325846568))) (node (node (node (lf 1204359) (lf 954865381221662778) (lf 1204359) (lf 1204359)) (node (lf 1044931881915941000) (lf 1044953869933281288) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 14295916691) (lf 3408249)) (node (node (lf 112711552835717) (lf 1080980466318344264) (lf 112711552835717) (lf 112711552835717)) (lf 106114751783081) (lf 128108608413863) (lf 105562176749632)) (node (node (lf 1252017190627065862) (lf 1103475376321282056) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 499757) (lf 1859763) (lf 864776896805077020)) (node (node (lf 15235063971) (lf 936842189236469802) (lf 15235063971) (lf 15235063971)) (lf 44535120437257) (lf 3424565) (lf 954857684640268332))) (node (node (node (lf 2483134469) (lf 102262635233338) (lf 2483134469) (lf 2483134469)) (node (lf 8633913990596238000266) (lf 1044928581433901068) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 9003002018649834291348) (lf 819740903148535836)) (node (node (lf 95667176423558) (lf 1053968763756265544) (lf 95667176423558) (lf 95667176423558)) (lf 8855301943827363070096) (lf 13355992207350703931434) (lf 126452897726536)) (node (node (lf 972865490509791368) (lf 1103490769752735756) (lf 972865490509791368) (lf 972865490509791368)) (lf 1441187618913386528) (lf 3187075) (lf 7822194198753371848744)) (node (node (lf 94569275629730) (lf 134703328641092) (lf 94569275629730) (lf 94569275629730)) (lf 128656485138570) (lf 3342663) (lf 837769592289312822))) (node (node (node (lf 319495) (lf 918839883811356736) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 720660610156855322) (lf 792728653582860428) (lf 792728653582860428)) (lf 1558312547387064346) (lf 819749699509993516)) (node (node (lf 10805715081) (lf 1080976068808933452) (lf 10805715081) (lf 10805715081)) (lf 3691307031) (lf 62129856929839) (lf 9329115232)) (node (node (lf 15944730714125) (lf 134705744887830) (lf 15944730714125) (lf 15944730714125)) (lf 1613893) (lf 3326221) (lf 864783494143279144)) (node (node (lf 127005875298467) (lf 6124949611188743929864) (lf 127005875298467) (lf 127005875298467)) (lf 121510062301325) (lf 3473749) (lf 100061598515254)))) (node (node (node (node (lf 155659) (lf 100063612010550) (lf 155659) (lf 155659)) (node (lf 97318121824393) (lf 1044931879700398088) (lf 97318121824393) (lf 97318121824393)) (lf 101553310987325458780586000) (lf 3162479)) (node (node (lf 1400971) (lf 112156226453576) (lf 1400971) (lf 1400971)) (node (lf 62125695672361) (lf 7969885260326791331908) (lf 62125695672361) (lf 62125695672361)) (lf 15772442787) (lf 864793392096739386)) (node (node (lf 7748434236364146507923) (lf 131949449314404) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 94905178115550791936065562) (lf 974899) (lf 7084369465202851627036)) (node (node (lf 10805813393) (lf 1103478676869480486) (lf 10805813393) (lf 10805813393)) (lf 12027736542807803314182) (lf 3260711) (lf 7822239236948668891180))) (node (node (node (lf 1335435) (lf 1035930175722291258) (lf 1335435) (lf 1335435)) (node (lf 58827831861283) (lf 6051198665889813790732) (lf 58827831861283) (lf 58827831861283)) (lf 46734814781461) (lf 3506553)) (node (node (lf 7527046280383705464964) (lf 126450683035720) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 97318390276241) (lf 1044962122311188646) (lf 1035933476472012864)) (node (node (lf 1237139) (lf 1103492968507588616) (lf 1237139) (lf 1237139)) (lf 1581243) (lf 8121147495) (lf 954848888547246108)) (node (node (lf 12013887651) (lf 1103492971191943216) (lf 12013887651) (lf 12013887651)) (lf 12101460469257547055112) (lf 3359035) (lf 1035922479140896812))) (node (node (node (lf 4630814725) (lf 1080966173204283450) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 1044949472155140108) (lf 26941055131661) (lf 26941055131661)) (lf 1728711) (lf 819747500218302504)) (node (node (lf 3288473613) (lf 131949449314376) (lf 3288473613) (lf 3288473613)) (lf 3959873587) (lf 129758144512170) (lf 9329115208)) (node (node (lf 118757994430600) (lf 134699570544652) (lf 118757994430600) (lf 118757994430600)) (lf 4765294659) (lf 3482023) (lf 7527091329569755938856)) (node (node (lf 94569275629700) (lf 134703462858822) (lf 94569275629700) (lf 94569275629700)) (lf 42336231399437) (lf 3162443) (lf 864791188845625398))) (node (node (node (lf 1368199) (lf 954868682172563520) (lf 1368199) (lf 1368199)) (node (lf 1062946280693858444) (lf 6494001601647080685604) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14832803997) (lf 837769595577647158)) (node (node (lf 14027071633) (lf 116556286427220) (lf 14027071633) (lf 14027071633)) (lf 100617260679318) (lf 13503516619794991923246) (lf 9329115236)) (node (node (lf 10478020867438799912972) (lf 1103489671583268896) (lf 10478020867438799912972) (lf 10478020867438799912972)) (lf 55531042054213) (lf 3260687) (lf 954855485617012776)) (node (node (lf 8486322024707362447494) (lf 6124985639985762959368) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 8707854109071898132620) (lf 3490139) (lf 1053942375476953142)))) (node (node (node (node (lf 548883) (lf 864793387868880954) (lf 548883) (lf 548883)) (node (lf 128104984289445) (lf 7969876220142187741192) (lf 128104984289445) (lf 128104984289445)) (lf 16107839692) (lf 3342703)) (node (node (lf 80999653353768227677749252) (lf 1053954470104891464) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91880723694654925561987088) (lf 7969930296323065118788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 1603336999258325028) (lf 102262634921995)) (node (node (lf 5704425477) (lf 134704134053968) (lf 5704425477) (lf 5704425477)) (lf 102816283967642) (lf 811091) (lf 819740900531290140)) (node (node (lf 105563922071696) (lf 936839990213214246) (lf 105563922071696) (lf 105563922071696)) (lf 126457193447558) (lf 3195179) (lf 7084387488397454164012))) (node (node (node (lf 1597603) (lf 918836586618650682) (lf 1597603) (lf 1597603)) (node (lf 129204361732267) (lf 7231790286609372577804) (lf 129204361732267) (lf 129204361732267)) (lf 12544182333624451366932) (lf 3391869)) (node (node (lf 385055) (lf 126450683084872) (lf 385055) (lf 385055)) (lf 132503030833297) (lf 16108036326) (lf 105561169854475)) (node (node (lf 10805764233) (lf 134699302109192) (lf 10805764233) (lf 10805764233)) (lf 1532087) (lf 1007723) (lf 954848890963263516)) (node (node (lf 3020234789) (lf 134705745100848) (lf 3020234789) (lf 3020234789)) (lf 58829979623499) (lf 3350935) (lf 954857687056285740))) (node (node (node (lf 10000375941) (lf 105559559307328) (lf 10000375941) (lf 10000375941)) (node (lf 11068316686594672508964) (lf 1044949472692011028) (lf 11068316686594672508964) (lf 11068316686594672508964)) (lf 118761350283414) (lf 954855489039663144)) (node (node (lf 5435957257) (lf 954875279242330188) (lf 5435957257) (lf 5435957257)) (lf 12550824099) (lf 16175177963) (lf 1053958870366240852)) (node (node (lf 50031738707987) (lf 1103500665894404116) (lf 50031738707987) (lf 50031738707987)) (lf 14161584323) (lf 3211529) (lf 8855256902879259574312)) (node (node (lf 88859811120682653817520134) (lf 1103500669920936016) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 1495239061920055308) (lf 3440973) (lf 864791190456238134))) (node (node (node (lf 9740205138888510980100) (lf 105559827939392) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449485359) (lf 1044928583044513828) (lf 7449485359) (lf 7449485359)) (lf 193520556769360) (lf 100064618414134)) (node (node (lf 1543675923) (lf 8053850202) (lf 1543675923) (lf 1543675923)) (lf 8120705079) (lf 202317723467824) (lf 128652189565034)) (node (node (lf 720662262378037388) (lf 134705744969760) (lf 720662262378037388) (lf 720662262378037388)) (lf 117111747289283) (lf 3277079) (lf 7822338313941447966760)) (node (node (lf 2751782949) (lf 6051207670890045292552) (lf 2751782949) (lf 2751782949)) (lf 5436465223) (lf 3440993) (lf 954863183003811894)))) (node (node (node (node (lf 1138821) (lf 8633941019886220738618) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957412) (lf 1044943974328483848) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1728595) (lf 3482023)) (node (node (lf 95118293082253) (lf 116554675683400) (lf 95118293082253) (lf 95118293082253)) (node (lf 91882494649641645491159056) (lf 7969930297422576746566) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (lf 65428391780423) (lf 918839886428602432)) (node (node (lf 14295408773) (lf 1103464381204840456) (lf 14295408773) (lf 14295408773)) (lf 4094124061) (lf 2007267) (lf 837755299309240348)) (node (node (lf 2886000675) (lf 1103478677137915946) (lf 2886000675) (lf 2886000675)) (lf 48933703852103) (lf 3211569) (lf 7822284272944942678060))) (node (node (node (lf 1409359877) (lf 102261293006906) (lf 1409359877) (lf 1409359877)) (node (lf 129205167022243) (lf 7969660049559096819724) (lf 129205167022243) (lf 129205167022243)) (lf 9003002018649834406084) (lf 3506557)) (node (node (lf 1187975) (lf 126450683117640) (lf 1187975) (lf 1187975)) (lf 132504104607889) (lf 1925227) (lf 116553870278667)) (node (node (lf 14563942549) (lf 1103473177566429196) (lf 14563942549) (lf 14563942549)) (lf 1581121) (lf 2007277) (lf 1035913684256079900)) (node (node (lf 88255274378863047984037892) (lf 1103496271069052996) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 129206375243971) (lf 3211591) (lf 1035922480349102124))) (node (node (node (lf 13221666949) (lf 105561169920064) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 720658411133599766) (lf 97318390292645) (lf 97318390292645)) (lf 66526426865737) (lf 1080956277062172683)) (node (node (lf 9731940489) (lf 1035940071327170636) (lf 9731940489) (lf 9731940489)) (lf 303125) (lf 16175177901) (lf 9060679770)) (node (node (lf 837755303000948874) (lf 1103489670912180246) (lf 837755303000948874) (lf 837755303000948874)) (lf 15235342531) (lf 3326217) (lf 864783492264230952)) (node (node (lf 127004935774371) (lf 134705745428568) (lf 127004935774371) (lf 127004935774371)) (lf 114912724082829) (lf 3244369) (lf 8855301946572114755638))) (node (node (node (lf 11342585993) (lf 1035933474257403968) (lf 11342585993) (lf 11342585993)) (node (lf 11879702699) (lf 1044949473765752868) (lf 11879702699) (lf 11879702699)) (lf 1859683) (lf 100064618561590)) (node (node (lf 10403094675) (lf 128650914381914) (lf 10403094675) (lf 10403094675)) (lf 991273) (lf 132506990739664) (lf 7084306414808068325404)) (node (node (lf 990879889489035404) (lf 1103489671851704356) (lf 990879889489035404) (lf 990879889489035404)) (lf 112163408068740) (lf 3522845) (lf 954855488033030184)) (node (node (lf 2751782921) (lf 6493992579054663139336) (lf 2751782921) (lf 2751782921)) (lf 7449731143) (lf 3391845) (lf 954863184614424630))))) (node (node (node (node (node (lf 155653) (lf 100063611977782) (lf 155653) (lf 155653)) (node (lf 97318121824421) (lf 7969741112153366380552) (lf 97318121824421) (lf 97318121824421)) (lf 62128917192781) (lf 3359083)) (node (node (lf 614411) (lf 1053947873974894656) (lf 614411) (lf 614411)) (node (lf 1433767) (lf 1044931881982099498) (lf 1433767) (lf 1433767)) (lf 15504007363) (lf 100064618807350)) (node (node (lf 14161207443) (lf 131949449314400) (lf 14161207443) (lf 14161207443)) (lf 11585104750433446281258) (lf 1007735) (lf 774704904525938716)) (node (node (lf 53330676293661) (lf 127554355683364) (lf 53330676293661) (lf 53330676293661)) (lf 56630151028807) (lf 3162407) (lf 1053934679835361320))) (node (node (node (lf 1335431) (lf 102260621770810) (lf 1335431) (lf 1335431)) (node (lf 1400875) (lf 5534689831825006821388) (lf 1400875) (lf 1400875)) (lf 1728707) (lf 3424633)) (node (node (lf 112711552966797) (lf 116556286296136) (lf 112711552966797) (lf 112711552966797)) (lf 132503030849705) (lf 127008828350631) (lf 105562445185088)) (node (node (lf 1252030384766599174) (lf 1103478674856214536) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 499741) (lf 1728691) (lf 864776897073512476)) (node (node (lf 11476983971) (lf 134705745051690) (lf 11476983971) (lf 11476983971)) (lf 48933166948361) (lf 3473717) (lf 94564040376364))) (node (node (node (lf 4630618117) (lf 102262635266106) (lf 4630618117) (lf 4630618117)) (node (lf 8633913991695749628042) (lf 1044931879968833548) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 1777863) (lf 819740903416971292)) (node (node (lf 1187857) (lf 1080990361923141704) (lf 1187857) (lf 1187857)) (lf 1466419) (lf 130307900137643) (lf 128652189450312)) (node (node (lf 118757994446996) (lf 1103496267310956556) (lf 118757994446996) (lf 118757994446996)) (lf 12953460897) (lf 3195139) (lf 774711502937882664)) (node (node (lf 774711505958748292) (lf 1103496271203270726) (lf 774711505958748292) (lf 774711505958748292)) (lf 1679437) (lf 3408201) (lf 837769592691966006))) (node (node (node (lf 581639) (lf 918839885153534016) (lf 581639) (lf 581639)) (node (lf 1062946280693907620) (lf 1044942876024799258) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1558312547386998810) (lf 864785695515344940)) (node (node (lf 11879456905) (lf 116556286345300) (lf 11879456905) (lf 11879456905)) (lf 12282388647) (lf 110620845065368920025317422) (lf 126452897726564)) (node (node (lf 18143888187405) (lf 1103489671180615706) (lf 18143888187405) (lf 18143888187405)) (lf 55530505150531) (lf 3162383) (lf 8633941009990616088616)) (node (node (lf 127005875364007) (lf 7231754255613330292744) (lf 127005875364007) (lf 127005875364007)) (lf 8707854109071898132676) (lf 3490133) (lf 100062001168438)))) (node (node (node (node (lf 286731) (lf 1035927977907241014) (lf 286731) (lf 286731)) (node (lf 128104984289447) (lf 7305793433487435923464) (lf 128104984289447) (lf 128104984289447)) (lf 101553901283135817486237712) (lf 3244399)) (node (node (lf 1663115) (lf 112156629106760) (lf 1663115) (lf 1663115)) (node (lf 62126769446957) (lf 1044943978355015748) (lf 62126769446957) (lf 62126769446957)) (lf 1053968771877191842) (lf 102263910252602)) (node (node (lf 1220629) (lf 1053968764695822438) (lf 1220629) (lf 1220629)) (lf 12550824107) (lf 1007715) (lf 819740898920677404)) (node (node (lf 12953329821) (lf 1103489671985922086) (lf 12953329821) (lf 12953329821)) (lf 12027736546106405347334) (lf 3309863) (lf 819749696624312364))) (node (node (node (lf 1597579) (lf 1053944574500208698) (lf 1597579) (lf 1597579)) (node (lf 90067113590792198824411146) (lf 6124985642184786214924) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 48933972254741) (lf 3187075)) (node (node (lf 253969) (lf 128649974726728) (lf 253969) (lf 253969)) (lf 132503030833321) (lf 127558852591782) (lf 1053947874981527616)) (node (node (lf 1499287) (lf 1103496267042521096) (lf 1499287) (lf 1499287)) (lf 12953510063) (lf 8121147447) (lf 85767947354140)) (node (node (lf 15235113123) (lf 1103496269726875696) (lf 15235113123) (lf 15235113123)) (lf 12101460473106039078920) (lf 3440955) (lf 94566053642284))) (node (node (node (lf 9463472261) (lf 918839882200711232) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 7305793440084505690132) (lf 24741897609229) (lf 24741897609229)) (lf 1728663) (lf 864783496492089384)) (node (node (lf 5435957261) (lf 954875277631717452) (lf 5435957261) (lf 5435957261)) (lf 12550856883) (lf 129758144315562) (lf 112159246712908)) (node (node (lf 1269787) (lf 1103489670777962516) (lf 1269787) (lf 1269787)) (lf 5033746499) (lf 3514795) (lf 7822239234749645635624)) (node (node (lf 1368103) (lf 1103496271471706186) (lf 1368103) (lf 1368103)) (lf 44535388872717) (lf 3195211) (lf 7527136373262611120182))) (node (node (node (lf 1630343) (lf 105559559454784) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 7231871364596804927524) (lf 1433647) (lf 1433647)) (lf 14832738461) (lf 864791193073483830)) (node (node (lf 14027202705) (lf 1035944470581657684) (lf 14027202705) (lf 14027202705)) (lf 532535) (lf 1974385) (lf 1053968765970890854)) (node (node (lf 88521223397517) (lf 1103490771094913056) (lf 88521223397517) (lf 88521223397517)) (lf 55531042086981) (lf 3293455) (lf 92365017120808)) (node (node (lf 8486322024707295297670) (lf 7231790284410349322248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 8707854107422429315212) (lf 3539291) (lf 100063611781174)))) (node (node (node (node (lf 548899) (lf 7527136375461634375738) (lf 548899) (lf 548899)) (node (lf 128104447385737) (lf 1044942874816839688) (lf 128104447385737) (lf 128104447385737)) (lf 14027423888) (lf 3408241)) (node (node (lf 81000833945388945089052676) (lf 1080976068271767624) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 91882494649641645491191848) (lf 1044949475913236548) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (lf 195719848296484) (lf 102263910498362)) (node (node (lf 10537312403) (lf 16443572347) (lf 10537312403) (lf 10537312403)) (lf 4362575931) (lf 811059) (lf 819740902141902876)) (node (node (lf 1335331) (lf 1103500667102363686) (lf 1335331) (lf 1335331)) (lf 44535120453701) (lf 3457325) (lf 837764094731173932))) (node (node (node (lf 7158066364012550996100) (lf 954865381624414266) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 7305577262904345001996) (lf 102815948431523) (lf 102815948431523)) (lf 1531270608053633044) (lf 3416479)) (node (node (lf 647199) (lf 128649974775880) (lf 647199) (lf 647199)) (lf 106114751733905) (lf 131957033582760) (lf 105562445381696)) (node (node (lf 14563942551) (lf 1103463281961631756) (lf 14563942551) (lf 14563942551)) (lf 1532079) (lf 1007707) (lf 85769960767516)) (node (node (lf 55528357437477) (lf 134701986463792) (lf 55528357437477) (lf 55528357437477)) (lf 99739700883462732043010058) (lf 3408193) (lf 94566053789740))) (node (node (node (lf 11074117765) (lf 105559827742784) (lf 11074117765) (lf 11074117765)) (node (lf 11068316686594672508940) (lf 6125012669280108625942) (lf 11068316686594672508940) (lf 11068316686594672508940)) (lf 1777753) (lf 92368037167144)) (node (node (lf 3288604689) (lf 112158239834188) (lf 3288604689) (lf 3288604689)) (lf 12550824083) (lf 15906726093) (lf 116557293224020)) (node (node (lf 102814874558611) (lf 134705744871444) (lf 102814874558611) (lf 102814874558611)) (lf 15235326147) (lf 3227913) (lf 819747499211669544)) (node (node (lf 88859811120685952419553286) (lf 134705745363024) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 114912724082885) (lf 3457357) (lf 864791190724673590))) (node (node (node (lf 79791760605864921497911300) (lf 1035933474257371200) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 7453277329477995986980) (lf 3154468903) (lf 3154468903)) (lf 193520556769312) (lf 100064886849590)) (node (node (lf 1812127763) (lf 131948912345178) (lf 1812127763) (lf 1812127763)) (lf 8120623145) (lf 132507057856721) (lf 131950456012912)) (node (node (lf 990879889489084564) (lf 1103473179177041956) (lf 990879889489084564) (lf 990879889489084564)) (lf 117111747289221) (lf 3293463) (lf 918826689671823400)) (node (node (lf 22542605918217) (lf 6125012661583527231496) (lf 22542605918217) (lf 22542605918217)) (lf 7449747535) (lf 3490145) (lf 954863183272247350)))) (node (node (node (node (lf 1204357) (lf 8855301948771138011194) (lf 1204357) (lf 1204357)) (node (lf 8560081976655523119240) (lf 7674755336560062316552) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6107603027) (lf 3359091)) (node (node (lf 112710479126669) (lf 116554944118856) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318524526761) (lf 1044949476047454278) (lf 97318524526761) (lf 97318524526761)) (lf 61029808136231) (lf 954868683179196480)) (node (node (lf 954848892909928580) (lf 1103466580228128776) (lf 954848892909928580) (lf 954848892909928580)) (lf 532541) (lf 2007251) (lf 837755300651417628)) (node (node (lf 11208532131) (lf 1103489672254357546) (lf 11208532131) (lf 11208532131)) (lf 44535120453641) (lf 3244337) (lf 864785693166534700))) (node (node (node (lf 2483101701) (lf 1053944574500356154) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 1044916486805815308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 9003002018649834406036) (lf 3539325)) (node (node (lf 1433745) (lf 128649974808648) (lf 1433745) (lf 1433745)) (lf 8855301943827497320616) (lf 61030076604459) (lf 116557561364552)) (node (node (lf 14563844233) (lf 1103475376589717516) (lf 14563844233) (lf 14563844233)) (lf 4362575921) (lf 2007261) (lf 1080949680529866780)) (node (node (lf 95119098552483) (lf 936856482887630916) (lf 95119098552483) (lf 95119098552483)) (lf 112163810721930) (lf 3227975) (lf 1053936878858616876))) (node (node (node (lf 13221798021) (lf 7822338327135587500096) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 7231862349700968775702) (lf 130304007577771) (lf 130304007577771)) (lf 66526963769417) (lf 92368037412904)) (node (node (lf 10805715085) (lf 112158239916108) (lf 10805715085) (lf 10805715085)) (lf 4093943829) (lf 15906480301) (lf 8053800971)) (node (node (lf 102264984453258) (lf 1103492969447112726) (lf 102264984453258) (lf 102264984453258)) (lf 14161633475) (lf 3178765) (lf 7527136365566029725736)) (node (node (lf 127005338443943) (lf 134704670818392) (lf 127005338443943) (lf 127005338443943)) (lf 112713566560397) (lf 3342673) (lf 864791192066850870))) (node (node (node (lf 756683911430455428) (lf 1053947873035321408) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11879702695) (lf 7674638259462424887334) (lf 11879702695) (lf 11879702695)) (lf 6913040483) (lf 100064886997046)) (node (node (lf 12013707411) (lf 131949449314394) (lf 12013707411) (lf 12013707411)) (lf 1531963) (lf 132506990739632) (lf 756690507358601244)) (node (node (lf 2214846491) (lf 1103490771363348516) (lf 2214846491) (lf 2214846491)) (lf 116561454579844) (lf 3178785) (lf 92367030534184)) (node (node (lf 3288670245) (lf 7674584199774221926408) (lf 3288670245) (lf 3288670245)) (lf 1712209) (lf 3424613) (lf 100062001315894))))) (node (node (node (node (node (lf 286725) (lf 1035927976699265078) (lf 286725) (lf 286725)) (node (lf 92919941079177) (lf 1044926382142177288) (lf 92919941079177) (lf 92919941079177)) (lf 62127843418129) (lf 3441003)) (node (node (lf 1155211) (lf 1080969471739166784) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 1044942877098541098) (lf 1450033) (lf 1450033)) (lf 15504007331) (lf 100063611633675)) (node (node (lf 12013756563) (lf 126451891093604) (lf 12013756563) (lf 12013756563)) (lf 11585104750433446281242) (lf 974947) (lf 774704905868115996)) (node (node (lf 10625612834976808796176) (lf 134701181157412) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 12027628456416746422278) (lf 3211559) (lf 1080956277599633448))) (node (node (node (lf 1597575) (lf 102261024423994) (lf 1597575) (lf 1597575)) (node (lf 58827831877675) (lf 5682263784414951669772) (lf 58827831877675) (lf 58827831877675)) (lf 1728659) (lf 3449251)) (node (node (lf 6346382602072256233604) (lf 6443188296) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 132504104607919) (lf 127558852821190) (lf 105562176782400)) (node (node (lf 1252030385236402182) (lf 1103489669972656136) (lf 1252030385236402182) (lf 1252030385236402182)) (lf 4094009373) (lf 134155586912434) (lf 864776898415689756)) (node (node (lf 12013854883) (lf 1103489672657010736) (lf 12013854883) (lf 12013854883)) (lf 48933703852041) (lf 3506485) (lf 94564443029548))) (node (node (node (lf 2483200005) (lf 1035930176930496570) (lf 2483200005) (lf 2483200005)) (node (lf 1417261) (lf 7969876222341210996748) (lf 1417261) (lf 1417261)) (lf 1777815) (lf 85770967646236)) (node (node (lf 1140957193) (lf 126451891093576) (lf 1140957193) (lf 1140957193)) (lf 450611) (lf 129207851638955) (lf 8053653511)) (node (node (lf 118757323341960) (lf 1103500665357533196) (lf 118757323341960) (lf 118757323341960)) (lf 12953452704) (lf 3318163) (lf 7084369471799921393704)) (node (node (lf 92370051022980) (lf 1103500669249847366) (lf 92370051022980) (lf 92370051022980)) (lf 44535388921925) (lf 3457353) (lf 837769592960401462))) (node (node (node (lf 1122439) (lf 954868680561950784) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907596) (lf 1044949473094664218) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 12765696388194831515674) (lf 94567060668460)) (node (node (lf 14026940553) (lf 116554944217172) (lf 14026940553) (lf 14026940553)) (lf 100617327796375) (lf 13503521126143666798638) (lf 128652189450340)) (node (node (lf 10478020867438799962132) (lf 1103492969715548186) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 46734412161093) (lf 3211535) (lf 864783495485456424)) (node (node (lf 6715398561535624495238) (lf 7453115184498247565320) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 8117504253868195217548) (lf 3539285) (lf 100062269603894)))) (node (node (node (node (lf 548875) (lf 1053942376416755766) (lf 548875) (lf 548875)) (node (lf 128104447402121) (lf 7453367386077380771848) (lf 128104447402121) (lf 128104447402121)) (lf 101553901350691461298454544) (lf 3285391)) (node (node (lf 1155085) (lf 112156897542216) (lf 1155085) (lf 1155085)) (node (lf 62126769446953) (lf 7674755369545411149892) (lf 62126769446953) (lf 62126769446953)) (lf 195719848542276) (lf 1053944576715079738)) (node (node (lf 5704425491) (lf 1080992561483350122) (lf 5704425491) (lf 5704425491)) (lf 12550824091) (lf 1007699) (lf 7527091322972686172188)) (node (node (lf 106113677893777) (lf 1103490771497566246) (lf 106113677893777) (lf 106113677893777)) (lf 12027736546106338197510) (lf 3326247) (lf 819749696892747820))) (node (node (node (lf 1335443) (lf 1080966172667084858) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 6272559594774731063308) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1531272257522516036) (lf 3219847)) (node (node (lf 385041) (lf 8053801032) (lf 385041) (lf 385041)) (lf 106114751766673) (lf 127008761233574) (lf 1080969472745799744)) (node (node (lf 10805764245) (lf 1103500665089097736) (lf 10805764245) (lf 10805764245)) (lf 1581239) (lf 7986798647) (lf 85768350007324)) (node (node (lf 8338730055520019054755) (lf 936845487771353136) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 1663051) (lf 3506491) (lf 918828890037256236))) (node (node (node (lf 11074084997) (lf 954868679756546112) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350181) (lf 7674728321559367811092) (lf 33538393350181) (lf 33538393350181)) (lf 14161600663) (lf 864783491727163403)) (node (node (lf 2214731785) (lf 8486457149184428113996) (lf 2214731785) (lf 2214731785)) (lf 12282388643) (lf 1062978719843958954) (lf 112159515148364)) (node (node (lf 50031738724379) (lf 1103490770289606676) (lf 50031738724379) (lf 50031738724379)) (lf 13356277955) (lf 3383707) (lf 819747497601056808)) (node (node (lf 88858040197222780681601030) (lf 134705745313866) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 1495239061920104516) (lf 3244363) (lf 7822284278442500816950))) (node (node (node (lf 1122313) (lf 105559827890240) (lf 1122313) (lf 1122313)) (node (lf 3288719403) (lf 7674593222366639472676) (lf 3288719403) (lf 3288719403)) (lf 121510263619740) (lf 864791188308672523)) (node (node (lf 7674638256168252833928) (lf 1053958869091172436) (lf 7674638256168252833928) (lf 7674638256168252833928)) (lf 450601) (lf 62129856716849) (lf 126453166309478)) (node (node (lf 86322065875085) (lf 1103496268653133856) (lf 86322065875085) (lf 86322065875085)) (lf 55530505150469) (lf 3162391) (lf 92365688209448)) (node (node (lf 1384489) (lf 7305577260705321746440) (lf 1384489) (lf 1384489)) (lf 8707854109071898083468) (lf 3318163) (lf 918834385984782390)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864793389747929146) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 128104984289417) (lf 7674737322161552801800) (lf 128104984289417) (lf 128104984289417)) (lf 131955422757008) (lf 3441009)) (node (node (lf 81000834017446539126980612) (lf 112158239719496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 91882494582086001678942224) (lf 1044953873959813188) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 1892455) (lf 105562176553024)) (node (node (lf 14295408787) (lf 1103458883646619656) (lf 14295408787) (lf 14295408787)) (lf 499771) (lf 679987) (lf 7084387479601361141788)) (node (node (lf 2617548835) (lf 134705745018918) (lf 2617548835) (lf 2617548835)) (lf 48933166964805) (lf 3522861) (lf 837764096744439852))) (node (node (node (lf 1089541) (lf 954865382027067450) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 7453151215494289850380) (lf 129204227498147) (lf 129204227498147)) (lf 1531272257522401300) (lf 3441021)) (node (node (lf 81605370723245044590002182) (lf 131948912312392) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 132504104607913) (lf 15638249640) (lf 112159514787912)) (node (node (lf 14563860617) (lf 666609718919331852) (lf 14563860617) (lf 14563860617)) (lf 1499311) (lf 1007675) (lf 85769960816668)) (node (node (lf 6778331173) (lf 1103490773510832196) (lf 6778331173) (lf 6778331173)) (lf 99740291179273090748661770) (lf 3547567) (lf 94566053838892))) (node (node (node (lf 13221601413) (lf 1035933474257174592) (lf 13221601413) (lf 13221601413)) (node (lf 11068316684945203691532) (lf 693636813369327638) (lf 11068316684945203691532) (lf 11068316684945203691532)) (lf 53332287332425) (lf 1035920282600914984)) (node (node (lf 5436088337) (lf 112156897706060) (lf 5436088337) (lf 5436088337)) (lf 837769598262853778) (lf 15906726061) (lf 116557561659476)) (node (node (lf 85772310036618) (lf 1103472078725873686) (lf 85772310036618) (lf 85772310036618)) (lf 13624729795) (lf 3260681) (lf 7084387486198430908456)) (node (node (lf 88859811120685952352403462) (lf 127557308473424) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 121510062301387) (lf 3490125) (lf 8486367065097252634678))) (node (node (node (lf 9740205152083120300038) (lf 1053947873035288640) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 7449468971) (lf 1044931881579446308) (lf 7449468971) (lf 7449468971)) (lf 193520556703776) (lf 954863185621057590)) (node (node (lf 5570224147) (lf 8053882970) (lf 5570224147) (lf 5570224147)) (lf 532521) (lf 132507057856689) (lf 131950724448368)) (node (node (lf 990879889489084556) (lf 1103475378200330276) (lf 990879889489084556) (lf 990879889489084556)) (lf 116561924366530) (lf 3326231) (lf 918826691014000680)) (node (node (lf 3288670247) (lf 6125039683181291503624) (lf 3288670247) (lf 3288670247)) (lf 5302214727) (lf 3514795) (lf 8634031089679745056822)))) (node (node (node (node (lf 1335429) (lf 864793391090106426) (lf 1335429) (lf 1335429)) (node (lf 1044928033423917192) (lf 7969930263337716285448) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 1745107) (lf 3252619)) (node (node (lf 112711552868493) (lf 1035944469373550664) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 1044953874094030918) (lf 106114751783085) (lf 106114751783085)) (lf 128108608643271) (lf 954868683447631936)) (node (node (lf 1237015) (lf 1103472077786349576) (lf 1237015) (lf 1237015)) (lf 4362575917) (lf 2007219) (lf 864776895194464284)) (node (node (lf 11476967587) (lf 1103490771766001706) (lf 11476967587) (lf 11476967587)) (lf 48933166964745) (lf 3309873) (lf 864785694508711980))) (node (node (node (lf 4630585349) (lf 102262635184186) (lf 4630585349) (lf 4630585349)) (node (lf 8633859947400709554314) (lf 666609718046916620) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9002984002601856041108) (lf 3383707)) (node (node (lf 1433739) (lf 131948912345160) (lf 1433739) (lf 1433739)) (lf 8855301943827497320592) (lf 13355992209000575549514) (lf 9328869448)) (node (node (lf 14563942537) (lf 1103478675124649996) (lf 14563942537) (lf 14563942537)) (lf 4362575905) (lf 1941725) (lf 7084324435803647606824)) (node (node (lf 95119098552453) (lf 1103500669115629636) (lf 95119098552453) (lf 95119098552453)) (lf 1053954476615417994) (lf 3260743) (lf 1080958476622889004))) (node (node (node (lf 73735) (lf 918839883140268096) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 7674728322658879438870) (lf 95119232770189) (lf 95119232770189)) (lf 1777877) (lf 92368305848360)) (node (node (lf 11879456909) (lf 1035940072535146572) (lf 11879456909) (lf 11879456909)) (lf 1387141673934684180) (lf 62129856929895) (lf 9329115226)) (node (node (lf 1286173) (lf 1103496267982045206) (lf 1286173) (lf 1286173)) (lf 15235375299) (lf 3195149) (lf 7822284270745919422504)) (node (node (lf 127005875314855) (lf 16443572334) (lf 127005875314855) (lf 127005875314855)) (lf 130306155323589) (lf 3391829) (lf 918834384642572342))) (node (node (node (lf 106507) (lf 1080969471202197568) (lf 106507) (lf 106507)) (node (lf 1450159) (lf 1044931881713664038) (lf 1450159) (lf 1450159)) (lf 7181475939) (lf 100064618610742)) (node (node (lf 14161191059) (lf 8053882976) (lf 14161191059) (lf 14161191059)) (lf 33539064487963) (lf 132506990543024) (lf 6862963500321660567580)) (node (node (lf 2214846487) (lf 1103496268921569316) (lf 2214846487) (lf 2214846487)) (lf 954875284410613892) (lf 3244321) (lf 92367030583336)) (node (node (lf 26940786647049) (lf 1044925282630533128) (lf 26940786647049) (lf 26940786647049)) (lf 62128917192783) (lf 3457381) (lf 100062269751350))))) (node (node (node (node (node (lf 548869) (lf 1080963973644058678) (lf 548869) (lf 548869)) (node (lf 128104447402149) (lf 7674638242969750470664) (lf 128104447402149) (lf 128104447402149)) (lf 62128917192777) (lf 3457387)) (node (node (lf 1269899) (lf 954875276826345544) (lf 1269899) (lf 1269899)) (node (lf 35737416605737) (lf 7674737355146901635140) (lf 35737416605737) (lf 35737416605737)) (lf 15772442819) (lf 100064887242806)) (node (node (lf 14161240211) (lf 128650914381924) (lf 14161240211) (lf 14161240211)) (lf 11585104750433446215706) (lf 974931) (lf 6863008536317934354460)) (node (node (lf 10625756967207516225552) (lf 1103475378334548006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 98531217785703672605851654) (lf 3227943) (lf 7084369473998944649260))) (node (node (node (lf 1204363) (lf 102261292859450) (lf 1204363) (lf 1204363)) (node (lf 58827831894059) (lf 5903624713299868942348) (lf 58827831894059) (lf 58827831894059)) (lf 1744981) (lf 3473785)) (node (node (lf 7526974222789667537028) (lf 6711623752) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 106114751766697) (lf 127558852821158) (lf 105562445217856)) (node (node (lf 12282159251) (lf 1103490769484300296) (lf 12282159251) (lf 12282159251)) (lf 12953542839) (lf 2007253) (lf 918820090991411228)) (node (node (lf 15235080355) (lf 1103490772168654896) (lf 15235080355) (lf 15235080355)) (lf 12101460473106039095364) (lf 3522869) (lf 94564711465004))) (node (node (node (lf 4630683653) (lf 1053944575440011322) (lf 4630683653) (lf 4630683653)) (node (lf 26941055131685) (lf 1044942875085275148) (lf 26941055131685) (lf 26941055131685)) (lf 14564253847) (lf 85771236081692)) (node (node (lf 2214731789) (lf 128650914381896) (lf 2214731789) (lf 2214731789)) (lf 483379) (lf 129758144512202) (lf 9060679752)) (node (node (lf 118757994446984) (lf 134705744805900) (lf 118757994446984) (lf 118757994446984)) (lf 1597507) (lf 3416479) (lf 819747495990444072)) (node (node (lf 94569074278532) (lf 134705745281094) (lf 94569074278532) (lf 94569074278532)) (lf 44535388921869) (lf 3490121) (lf 837769594302578742))) (node (node (node (lf 1237127) (lf 954868680830386240) (lf 1237127) (lf 1237127)) (node (lf 1062944631225090188) (lf 1044949473497317408) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 14832804045) (lf 94567329103916)) (node (node (lf 11879587985) (lf 116556286394452) (lf 11879587985) (lf 11879587985)) (lf 12282290327) (lf 13503521126143398363182) (lf 9060679780)) (node (node (lf 10478020865789331144716) (lf 1103472079396962336) (lf 10478020865789331144716) (lf 10478020865789331144716)) (lf 55530505183301) (lf 3244303) (lf 918826688061177896)) (node (node (lf 8486285992611741450374) (lf 7674476113383164837896) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 8707800064226900869260) (lf 3359067) (lf 1035927976699035702)))) (node (node (node (node (lf 286739) (lf 1080963974181027894) (lf 286739) (lf 286739)) (node (lf 97318121808009) (lf 7674728314962298044424) (lf 97318121808009) (lf 97318121808009)) (lf 132505178579089) (lf 3309935)) (node (node (lf 42334217805837) (lf 1035940071326974024) (lf 42334217805837) (lf 42334217805837)) (node (lf 62126769446929) (lf 1044946177378304068) (lf 62126769446929) (lf 62126769446929)) (lf 195719848542244) (lf 102263642062906)) (node (node (lf 5704491029) (lf 134701181263908) (lf 5704491029) (lf 5704491029)) (lf 12550758555) (lf 1007667) (lf 819740900128636956)) (node (node (lf 12953329809) (lf 1103496269055787046) (lf 12953329809) (lf 12953329809)) (lf 15503777987) (lf 3162411) (lf 819749698234925100))) (node (node (node (lf 1597587) (lf 102262635036730) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 6493920523659648335884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1531272257522515988) (lf 3375485)) (node (node (lf 253963) (lf 6711672904) (lf 253963) (lf 253963)) (lf 132504104607917) (lf 132506789404841) (lf 105562176946240)) (node (node (lf 10134659209) (lf 134705744773128) (lf 10134659209) (lf 10134659209)) (lf 1581231) (lf 206716307161176) (lf 85769960620060)) (node (node (lf 1351717) (lf 1103500667773452336) (lf 1351717) (lf 1351717)) (lf 50033081294923) (lf 3522875) (lf 954857685445673004))) (node (node (node (lf 13221568645) (lf 105559156654144) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 7674737328758622568468) (lf 26941055082509) (lf 26941055082509)) (lf 1630359) (lf 864783496760524840)) (node (node (lf 3288473609) (lf 8855392030659290234956) (lf 3288473609) (lf 3288473609)) (lf 12282388627) (lf 129207784521898) (lf 1035944471588290644)) (node (node (lf 50031738740763) (lf 1103496267847827476) (lf 50031738740763) (lf 50031738740763)) (lf 13624713411) (lf 3178761) (lf 819747497869492264)) (node (node (lf 88859811084653856798556166) (lf 134703731294282) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1495237412451287052) (lf 3375437) (lf 864791190053584950))) (node (node (node (lf 9740061023700435124228) (lf 105561170067520) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3288719399) (lf 1044926384021225508) (lf 3288719399) (lf 3288719399)) (lf 53332287299617) (lf 864791193341919286)) (node (node (lf 1204243) (lf 1080980466855444564) (lf 1204243) (lf 1204243)) (lf 991287) (lf 202317723713584) (lf 128651921129578)) (node (node (lf 121506840682637) (lf 936836691678330912) (lf 121506840682637) (lf 121506840682637)) (lf 55531042021381) (lf 3227927) (lf 92367030386728)) (node (node (lf 26940786663461) (lf 7674512142180183867400) (lf 26940786663461) (lf 26940786663461)) (lf 5436465227) (lf 3408225) (lf 918834387595395126)))) (node (node (node (node (lf 1106053) (lf 8486367067296275890234) (lf 1106053) (lf 1106053)) (node (lf 792726454291169416) (lf 7969885227341442498568) (lf 792726454291169416) (lf 792726454291169416)) (lf 16107839632) (lf 3457393)) (node (node (lf 95117487743109) (lf 116554273030216) (lf 95117487743109) (lf 95117487743109)) (node (lf 91882494649641645491191824) (lf 127556503060548) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 61029808365639) (lf 918839886160166976)) (node (node (lf 14295474325) (lf 1103463281693196296) (lf 14295474325) (lf 14295474325)) (lf 4094124077) (lf 13651140118577370775602) (lf 837755297430192156)) (node (node (lf 2885984291) (lf 134701315375142) (lf 2885984291) (lf 2885984291)) (lf 40136939708425) (lf 3178801) (lf 864785691287486508))) (node (node (node (lf 872488965) (lf 954865383637680186) (lf 872488965) (lf 872488965)) (node (lf 129205167038635) (lf 7674512144379207122956) (lf 129205167038635) (lf 129205167038635)) (lf 121510330671253) (lf 3473789)) (node (node (lf 1187979) (lf 8053850184) (lf 1187979) (lf 1187979)) (lf 132503030800529) (lf 16108036264) (lf 116553870278663)) (node (node (lf 10805747849) (lf 1103472078054785036) (lf 10805747849) (lf 10805747849)) (lf 105565600006318) (lf 25502367804) (lf 85769960849436)) (node (node (lf 6778363941) (lf 1103492972534120516) (lf 6778363941) (lf 6778363941)) (lf 99740291233317385855918090) (lf 3162439) (lf 94566053871660))) (node (node (node (lf 11074183301) (lf 1053947873035092032) (lf 11074183301) (lf 11074183301)) (node (lf 11068316686594672459788) (lf 6125039690877872898070) (lf 11068316686594672459788) (lf 11068316686594672459788)) (lf 66526963769429) (lf 1053934681110429736)) (node (node (lf 5436219409) (lf 112158239883340) (lf 5436219409) (lf 5436219409)) (lf 499733) (lf 16175177933) (lf 128652189450330)) (node (node (lf 102265051635850) (lf 1103478675795738646) (lf 102265051635850) (lf 102265051635850)) (lf 14161600707) (lf 3293449) (lf 837761897721184296)) (node (node (lf 100616656707747) (lf 134704133947472) (lf 100616656707747) (lf 100616656707747)) (lf 130306155323595) (lf 3178833) (lf 8633941017687197483062))) (node (node (node (lf 11342520453) (lf 105561170116672) (lf 11342520453) (lf 11342520453)) (node (lf 7449468967) (lf 7674728330355460833316) (lf 7449468967) (lf 7449468967)) (lf 1585320401054597152) (lf 954863185889493046)) (node (node (lf 10134659219) (lf 126451891093594) (lf 10134659219) (lf 10134659219)) (lf 991297) (lf 132506789224625) (lf 6715371533333206204444)) (node (node (lf 990878240020267148) (lf 1103478676735262756) (lf 990878240020267148) (lf 990878240020267148)) (lf 954875284410613892) (lf 3490077) (lf 954855486690852904)) (node (node (lf 26940786663433) (lf 6125057697579801018376) (lf 26940786663433) (lf 26940786663433)) (lf 7449731147) (lf 3375461) (lf 8855392018564662329398)))) (node (node (node (node (lf 1597573) (lf 918836583665827898) (lf 1597573) (lf 1597573)) (node (lf 1044931881915957384) (lf 1044949471886704648) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14295916739) (lf 3375481)) (node (node (lf 95118293049477) (lf 1053958868151468104) (lf 95118293049477) (lf 95118293049477)) (node (lf 132503030849709) (lf 1044953874765119568) (lf 132503030849709) (lf 132503030849709)) (lf 128108608643239) (lf 105562176700480)) (node (node (lf 10256632915856606773254) (lf 1103473177297993736) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 4362575901) (lf 1859795) (lf 7527136358968959959068)) (node (node (lf 12013838499) (lf 1103496269324222506) (lf 12013838499) (lf 12013838499)) (lf 48933703852101) (lf 3375413) (lf 918828887084433452))) (node (node (node (lf 1409392645) (lf 102261293056058) (lf 1409392645) (lf 1409392645)) (node (lf 8633913991695816810634) (lf 1044925282898968588) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 9003002017000365523092) (lf 756690508365234204)) (node (node (lf 1433735) (lf 8053882952) (lf 1433735) (lf 1433735)) (lf 8855301943827497287824) (lf 13355992209000575549482) (lf 9328918600)) (node (node (lf 87970997764232) (lf 1103489670241091596) (lf 87970997764232) (lf 87970997764232)) (lf 4362477601) (lf 16376496348) (lf 774711499716657192)) (node (node (lf 774711505958748292) (lf 134705745264708) (lf 774711505958748292) (lf 774711505958748292)) (lf 128656552321162) (lf 3293511) (lf 837769591081353270))) (node (node (node (lf 188423) (lf 918839883542921280) (lf 188423) (lf 188423)) (node (lf 97318390243469) (lf 6125039693076896153626) (lf 97318390243469) (lf 97318390243469)) (lf 1558312547387064394) (lf 819749699241558060)) (node (node (lf 14026940557) (lf 1053954471044661324) (lf 14026940557) (lf 14026940557)) (lf 1499191) (lf 62129856929871) (lf 9060679776)) (node (node (lf 18143888236557) (lf 1103500666028621846) (lf 18143888236557) (lf 18143888236557)) (lf 8338874188302428700867) (lf 3244301) (lf 864783493874843688)) (node (node (lf 100617059360931) (lf 5460866824533992112136) (lf 100617059360931) (lf 100617059360931)) (lf 114912724033677) (lf 3424597) (lf 954863182198407222))) (node (node (node (lf 221195) (lf 105561170149440) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 7305793449980110340134) (lf 11745452199) (lf 11745452199)) (lf 7181492323) (lf 100064887046198)) (node (node (lf 10403111059) (lf 126451891093600) (lf 10403111059) (lf 10403111059)) (lf 33539064422427) (lf 132506722107568) (lf 7084324429206577840156)) (node (node (lf 2080595991) (lf 1103500666968145956) (lf 2080595991) (lf 2080595991)) (lf 116561924366468) (lf 3277089) (lf 92367030616104)) (node (node (lf 2751766537) (lf 6494001586253917896712) (lf 2751766537) (lf 2751766537)) (lf 53331750395977) (lf 3506533) (lf 100063611928630))))))
set_option maxRecDepth 524288 in
private def p21444 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2d32307c273165d18361d28ace80e70174039406f80ba01ba038c05d00e1130629884c0897f14c425f44bd8a6212f2231c53308c5117e299845e839b01840e6409580fa0252116c08104590e260318388870f018c1c3409180fa02421dac08307690e160318384871b018c1c6438b80c60e2a0e8c06103a1075603081d4839f01840e741d380c2074a090c05f0241048e02f8122824b017c09243b381060eca1dbc083076d024e03e80928c13100c1e6422f810208ba181c53506051196299846488c314cc23043098a6a0c22183c535060d0c1629a830484a30c7412845fb8c4a17ea2fac62b1681172631586088b6b18ac2e445af8b6a16ba2d3c5b50b4d16562da85948af316d42bc45f38bea17ca2f4c5f50bd1178e2fa85e28bab17d42ea45c78bea171a2bbc5f50aed181e30c86068ba718642e945c58c3217122fec6190bf9145e31e85168c0718f430145b18b6218422edc5b10bb517b62f6860e8aff18342bf40158c5a00522c0c62d0b0114de31d85368c3718e429b45438c6e14da28bc61b0a2d00562a18014960b01845824b1d81e6017c58e4ad180d22b4256ec08915b92b7e0448ade96d7039420b4b6981d2105a054c0850151079603481e4877b022c1de41eb80d207aa0f3c06903cd07a603481e884870224121423b811208ea11ec089047908fe044823e955f022455742418112090221dc52708750e460358390814f021405340a5810a0292220c527088110f6293843c8873149c21c443f8a4e10fa554c08715510556043815482b3021c0ac4b6781ca2b02551c0691545163e2c7822c96cb121c0194b6389a614fa2c9c6190b252c6e0678b1a96c3136c1314b5f8062071a5aec2e10b15047e078811e96b7021c5a94b59805e006c1bd407b80ca01ea561c04d15852d5e163831515612d560cd81c296a703ac0604b51818203740738178964b16dc2a7407580ba01d205acb2501692c161398b048b9718b42e54b27811209e406043bf81160efa30ec2b1018116ee02e8b508acf02d459381208ac702d42b185670c5618742a785bb16a301c40038384969f01a413d80c0969b00dc04a4b4987de01741a58b48969701745a4c39b070d2d1e20780c0968b037c1344b4380ba04825a0c56301692c1e58381ce967f13dc15f4b2d80ba07cc01d806e9623154c2cd458b80ba2cb42f6858b039a003c0028b10965b01742ab857316592c9659281d2962702d458981868acb005405a85650a852c560448b1495f7067413245c18b6217020dfc05304ba06740df455f8aa6157a319c0690c6508ae040822a8ac3176c2d8856095a309ec0f2454b8a96178a319c27b15f511ce56c84728c471894311456b8ad602d22eec6330bb9163e2c78ad1052116a616383050a9b15342d44b3d8c56163a2c3c61d0b0d154e30e8552963701840fb8b1a8b3318f42d445918b22166414a455d8c5a1572580cb0105292ac628b85371562186a59dc48f161b145c58685f69673068424746358c6a14da597c08100c20664597822d0b0a2cde3168590964b2c942c34b2380c22cba2c1c17b02be02d404985630c56156a2a2c0c9049e0a522a0c5830b1615042a2854f0b7e2c8a59ac56701692c8e5918072966718742dd4b318b1617b42df4b2f8332073a2b4c05f0ad12cb60378003023d2b060268ac0965715742ccc62d0b312ca604580c08ad315a405a456f8c3a15ba593c56f164b18742b345698ad22b3408f459d8a8a1672591c007070d15b6315856c9643017c01d80cd15ff01bc05a8aff0a9d2c7e0c58344961f2c3c2c14b1d82fe047a58dc03900dd2c6619f8290962f18ac2c14b15833a090a2dbc62b0b6d1596316856496272bfc2bd4157810e055a2b8c5710c1a1622588c11f00de15b4587c62b0a9d2c3631e861a839302240e443c181160f02585c05f023d2c262a2858a960f162c05a85450ad50726140823e8383070400e81c8960b06640e64b0385222c0605a859715ff18ac2b14afd80d20a0c57dc19b03c92b6e03482830336079a30bc4ef0a93152430b4abd809e2af20adc08702b5167e22d840715b5069e2cf85a8834b06940d3852495c311ac570454b8a9618a257cc5270a7d2bde09582e895eb026c1f64af38a5214ba0b2c14d02c92bc629785470c412b9607481908a9b1534317c62f0a6d18c6576847088eb14dc23a8ae50c612bbe2398aed8bde151e2a386310a6d2bae0cf803295d3177c2174ae788e21774572c6330bdd2b8e293841d08ba11a408b843a8b3f18f42cf45df8c4a177a2f3c63d0bcd187e2f3863d0c3d168631285a0854b0ae415280c0891700b4017848a95c3063404d817495bf0a0411d4add84fe08f256dc52f08e22b6631186250be12b5e1aa83ba95ab022c1aa83c095a7160c568c62b0b2d2b3e1cc8a18959b18342b84acb872212742924ac98926068629b85fb0c4a18d20cfc19f03421492563c0b903212b1626d853e95870194071820f00f52b06032821300f50af607382bc8777022c1dd4abb81160d3c55d4abf80d60d341c84abd80ca039403d4abb87a60eea55cc46b0a7d2ade29983b1156b117c559c5370bce2ac631e862e955f068c11d4aad8c4217e631985f8955707741744aa9820e0552210c41f084200ca553c28b09e12a9629a82c906260c0a551c1a304fe07aa128c28b04a12a86200840711ad) (ReplayFast.packedGroup 6 0x11da64bc17d01a6159a64ac2df17d118fe328810f0c7d324e54583a11535031e0b180c6802b02040cc8014818f031c0494095849e0252648c0cf03ee09bc647c5f50ace153c001806e991b0e741cd8a9e9917066431b4b2384e62c8a63ac0110719286e26c853e93cf07bc63a43c994360f244f34a9d95360e9454e4c898a3e114227ac4f5096d160e03f8582990f119c5e64a5f82fa297a642c4db01460fb2605c17f1815320e0108ab902a92ede0db849294ff004c0028bb6949711ec24649ed87360e846408a7e93d701ac4f5839b0742292a4f5c06b00ca27b41c989ea9903009400b837a975f0d245d74c7f96220a5263ec06b00ce10742284c7b8172105c26b841294d301ac03484aa93ff0abc0e149f780d227dc10081ff14d127de034806513fe07ec4fb4c7998b22f2263bc01d03c916ee2aa85bd073616ea63ac26f0c6d15062a081ce98e70d241ca838498e30654637c277039d2db65b685d898db12042524c6b834a0792634c0db02d602921aec42306ba1492633c0b9016e0d3c02c80328b5b12042848507176213241d682230b5912f62a186070979319603481e700520302631c6210bf21232630c41d0a49317e1b48c5d88fa123262dc3670919316622a8c5786d22f5a214c5110852124262ac61309e131361928c4c98a711ec2468c51879a313e2ea85fe989b023c625c5430ba60f4231ec63d0c11312626d80a304c918562fd8614988f06845f04c4595e62ab45f04a6b826e0d1252dca5b05c229aa621c47b156131062018630987f0dac2464c3d8bc610b261dc46b07d130e60c58174986f1204267467b89a219ea330c2ef0cc130d62fe85a29867021404482af1851059e29b857902cd30c620d842e985f141c21746878762130233fc5a70bc919a601b806e8c87190c33f86690d0e191c18c82c9185e16bc182814d0db930be18c85350a6d30b615381c49857135426685190a7d30a626c8264984f150c2fe848c8c2f185c2a14c2588fa123a5c0c535062e2e0233dc08b0112132a321c67f0cd219ec17785350c860c640a685a88cf70bbc33d4c238c4214ba60fc41707d119fe60f8ae30cd214d405e8085010e0cdc0c5817102160bbc33b867f0cf6106c18a845715d119be17782f70cdd307e3348c1f0316308634382eb0d65307e29a808b010a022404381750a7a1a1c164831505d60bb4359865d068a0a9c3338b8109961bc22a5c54b085d2ba65748634983b2f642164c1b8a5e188460cc5f90a8e142c24746698cd20bbc349477784fe068c0f3477184f6066c10181e68ed31ddc3b883670ed1305e095841d08722afc2284b81844a2e0260ac1a903561492609c08104da15aa608c19b040e079a607c3f70696126c1c64c0d89360e2a605c0f30acd056618781589813039c0604a7d833a08ea504cc09141207e453e4c0983ea08045024c0788fa1242602cbf70182021c1884c038a5614ba600c3c7078a28c2546c36707622a325d6cbad07092ffe26784d307752ff607480db146d2c961f8839b164a0e2a5fdc39b07152fe613e83368123157c0484bf781120a040604bf589a613225f9c0f101e628925f8c10502b5159e02f856697df016c019422d84da065c123822c97db079c00e807a97d713b414c4be9861e2f9e140833685830c3c56f42bb858202ec15d4be588d6028c0bc4be38bfa2f8623d848e967711ec59d4bc388d22f0a2e7c4d10a7d0d561aa839086ff173c1e7437586ea007c1bf4bdf880e2f762a1854909e12f6e02a837787b60d3c1bb4bd98bc6186a5ebc5dd0bf22f56246851108592f4e15a84fa97a3107421e4bcf8a86181c2604bcd883a10ea5e5c2370621173e30185ce979317bc2384bc7856a0d125e2c5790a6d187614f861c9787045c21d4bc1855e0d125dfc23709912ef615784fc8a9b15341834255836e09525ddc4d50a7d002e03085bf16662c2459a800b039d2b862358ae1018202140ba4bb980aa029a5dbc387164b2c940394bb581d203025d9c03f00be031c5d9811f0ab715b42ad4bb382c602425d8c481098d2ebe01e8397070e2eb659280709757012c0534ba989b60faa5d0c0e3009e2e825d3c4450291010e0658043079602522c8c247032e16425b2c48916c92be62338af8974b11a429f40a988d602a21abc35906ae1492582c1f916092e8e20e84389743085403d4b3f81d62cfa12fc25f038105be0b7853e973f134c2664b9d803201ea5cdc4d109952e6613e80c0972f2b340924b9580ce03025c9c4670a7d2e4626c8266971f09f45a94b8d89ae2ae25c5c0e317130194060440988de10225c3c4d70a7d2e1601c806e9707013403d4b818a9a0c0a2d6c3030b5a17a422f45718ae2074a5bfc4d109992df627684e496f70b8458e4b79858e0c0a5bbc46708752dd6279853e96e700c41bc4b71874a01d22c7c19901020cfc2c74b6f833e071a5b6c55300e52d7e1a48386969b05fc07981208b2309b42c8822c9697179c22f4b4381b201ea5a0c2fb06720cda597c34d06f12c861a6837a86a71354132435186a60d442924b078aa601ba567cb090aae01ba565c0e9082518f62ea861a8c772cc41c3458f84da163a31cc01f16bd18de0308b06816b018405a4583818e160a316c06b1595150603185408c5705f4590411f82fa047a312c06b16a518660be8b428c230fc45a5407d80fa)) (q (ReplayFast.packedGroup 6 0xdac1b48888995b0bbc3fe47d78a4a1e262418cac8f0f2b8c19487890f0e0bdc17783310fa51e263c38329066233a23c3c7890fae0ca419887868faf1e2417b878906520cc41778d470fad1f3e17b87ce8f130ca419887890feb35b43ce478986621e243fa8d4719cd1fd61948d7b11060c840db87f49a2313ec5c784f88feb11f431a85fb1aba12423c4cdad1a220c9c17787890fe934461988d109b5b1ec46a388ec9a8714c46a1489386d60da44494b4b969617da6d5c5fb17c131e622a8c789b53100c57644bf88fa12fa6d3c31b06421e6a6d2c5950c01368e22a83691935368630a84f098f3101c63c4d9f836e2f826cec36707620f326a1cd430c69366e22a8d689b330dac64d8d0b092535ae1b58d6a9b1f108c29246178516185a559cab31b1d11862f384609b2f0d941ff845515cf2b9c64d4d9583162f1a2e9c41b076211541b283ff085a0f342e985e09b270bac42c4d9185ee1f226c7c41b08c136362838c1c9b170bbc3ef4d89900611543f54d878ff20bb43bc474b85f20bbc3a54d8585de1d32432c86508b621326c1c7f108b21f8a3edc7450fb60bac17687648e8b0bdc17c82ef0e891d7617b82f90eb9307e042808b016e307a6c0c06500d2087a6bfc2d105a600ca6bec087010a05da6bdc5330a6223e23edc75305ea1f6a1e0c3c107d50ef61a783bc9af30ffc22d84709a7f34fc17782f70fa111960a584649aef06dc1908ac89ac314cc6b04ba5976e1854553450f8a1e0b722d0c5271749144e2d0851305b935d619087049ae70c6c190879c890b12142924d3f9a7e21da693cd2710dd08f611e83108e070c8c19087028e9f0bbc17c874e9ae30ffc2384aad955a14ba6b7c2cb18c12e4e29384d7172535b6175878e8fe707746a947898fe6351c3c44bbd89b22ef26b5cc3d18b935a61b48c5f187b30f42ff46ff86360c8c19086fe95eb11ac57a4d678bda16fa6b2c4a5095a12bc0f24d6388aa0da42164d61883630726a3c3211a8d357e22b88a49abb0da442c4d5b81b602923b0c2f70ec11e1e17b87869a7734ec2ff4d59803a2b423c3c2ef0f0d355e17b87129aab0b1429685169aa70b2c1744d5186d210d20b4c08d02d1353e15283449a9b0bdc3c34d4b856e0a8c0604d4985ee1c8a6a3c1b71a45309e23e8531184d351618d83210f31350e2fd8c8c9a83014c0534d2b9a2234ac43445158bfe18042d385e30a2a0b7269fc2eb10051d7e17c875e9a530bdc69445158a2a10ca69ec0df014d34ee2f184349a7311544624d3790c60bac3f7476385ee1d8a69ac2f50ee91d6e17c875a9a6706d45f04d3187fe314a697c5a50b4e178c29b850d086521e617b887890c30bdc4304bd997b210d2696c3ff15d934ae17587f89a530bd43be4d2785d61ffa692c2f50df5348e298847d167112f6298847d09791d4617782f90ea1348666a8ce899eb33d44414ad995b214ba68fc2ef100d347618d8315102133c66788d1b8d5e0bbc335481b862a206a68cc2790485345e18d83151039345644282f50f09344e00f81c49a230bdc17787cc99ab0bdc66a47cf85de1f3a436c2f710d9343e1fd8c849a1b14142974d0b8bc617fa684c45708b222ca683c0ff02a93416175880e9a070c8c18d87249a030bdc43e4cff88f6309a5e7c40715d911fe23f8bce99fb03ac15f4259843e096410e4cfb80660b4c67cc4250a4933de02d837a95df060c5774cf585ea0bdc3c1461f8c3e14ba679c2ad04d133c617b82eb0d0533be191831b0e4a0bbc3844ced85ee219a675c10f15d133a643f82eb1011328e17b8ca299cf0bac4064ce585ee2422671c73b021e23ba670c05b04d11c86191831b0e4121d648082f710e9337e17b887099bb0bbc4004bcf8a622f3a66dc18315d9336622a84570e5d335e22a8457117d1d8e17c876299ab0bbc3e94cd3834609fc1214cd181f2046a667c10f0ceb1b4c17786748a9b0c542a64ccd8a6211f45e7454d8a6a153238ac31506460c6c38a4ca385de1f5a2ddc0d10b752d760fc8b5c98a70d9c6294beb81ae2faa592c0d11649305e22e8c169633034c58c4a9d87f62a720b2c31902c9025626a8ca28083010404a401580c20052630c52718c130361fc8c0c998709f460440c7807e031a642c46b1909047e02f811e80fb031403e4ca1862a330a5a1c49f1941012e0258b42955f09fc5574ccb80a6071a664c4af072112ae25784aa998f0de421c4cc589361502661c07f01020c1a660c06b17ed08f6140823c997f100c2384cbd8a6a0c542a14cbb850a0d1265cc50b0a6d2ffe13d81e88ac7158c000800d17592b3e1bd8c8706f129fe1708cb681632ffc26440ad85c207e40788039015a2c2c05880ab159e074a056c03903f215cc5668b090aaa074c056806e8c67148c1744203840618ca2a0ca7f0a8132de0ca81f10399324e2ee842e991b0dac6034a9d8736324a306ca9d143e18345104a9d991a2a7265ac44f05d132ce1b583690ecd32c65238a13012300dc0484bab820e056a06cc0d9175532be2928351195b12140194add83462b72048c0c5012201ba655c0cd00dd32a626984870772131a653c039019e01ba652c19b03d5328e11b82629943146428f820b034a327e13d81e698df126c63740a98172005c05480a4993b11ac0bc443f88ce10fa64dc41b0859279e0ca89e6993316140e74aed95da) (q (ReplayFast.packedGroup 6 0x43600a84530216149c0868e671cda0bbc7258d82821b0054063c0c7068a2b0c10a84a8818f114c28d813108a100562938e7500ee3a341ba8e6906f60f0c0188347069e058c1c489c7139a08fc2dc8e710aba2654747813112520b644b88111021a26040638015038e251c12e89a2871337cc73a807900ee3a34734852706f6058c1a381ed09622b041068215092a0b644bb897312f609bc1c485bf1612074c1778d9282c7146473a8163041a01dc7468e691be63a4625684b082c739d403b8e8d1cd2149c1ba8361138e0e644e983df02c639c610284a985b226020b1c9471226042c29d851909523a3c098892912e205e422c81631a0639c467f87389d1f114c28d84509d1b3a3473a8df31d1e26fc1cf8b6b13a53a3e73a80791582083416c851d0a4e25e4215892905d234aa746ce7500f23a344df8ac105b225e2746c52708563a2e45182f710993a261d183a5137126ce13b826f13653a1e0ca8e8584de073a741c899021e1cb2740c10b08a6113c0a24e7f85b22b2273ec54f00dd2cc604e82689253149c0958d2a808b0f7c1ba403f83da149c01a8005007200fc0238045125e249448a891d09620dd45908bdb040e084424a83df124e24a448f892312560fd4137839907162cc40e74e71821e1cda736c527136f228c087872e9337147405e8de9066d242e29c85190992266c4c589b7136a270425d849b121537ce73884530a4e39946f98e6d01820cbc19a8dc29cf70bbc4514e798e6a043c4734e6d8a3600ac66484510256398a6f9ce7108a637cc1e08e6c9be737cc73bce65018137ce29c8df29ce339c403c8e7588a6042c2938e4b1b8539ce4748cd711f9239622c88e49ce3063c5e34e6f915e335c44d43c18a7614642938539011200640158085011602dc266837b0782104a736c53909f1239622d88e49cd7013c5904e698a4e2c82733c18b0291398e28e8e629ccb146c033806b08a1398e6f4864296a314ec5a84309858e08941844e61896e129a72fc4d51cbb12042644e5b855209a272cc09904d112fe14284be9caf12b472b82e30a4906ce0d98c249caf0a0c6354c2397ae308a5b9c01d16e539565658bc69bef37dc0194da183fe08046d08492995f37346574e399c6e07f471c4e53883a394609584509c9f14f4132425b84b60aea5a5c41b08fa0dac24683b116952ab662f84591559393602c84389c9704ac0a24e4989022ea2723c53b02e5391614181e4998b0fe4662463b946228ac51983f9032a0d241ca863a9c871ba40db86668d8712ec3614e37807638da720c03b00e138fe0fb8bac8707018c1c185f49c7b305411d4e3b982a2b7a71ccb11052138de0fe806e9c6b0d2c1fa83869c63006c7184e3385920c1264cc273193138c601783789c5f00c401782d506a12c0e040826d048e2c0a716c4951c5706540e74e2980160e1c713c00d002618da204c3990811326600a8c989c4b0bbc17b87ca9c4704ac0a34c7f819e31fc03944838906373457b4e2187de102a70fc05b038d120e241838f0951306e60d85050a062ce270ecaad0925189e3138af2897f11f42fe8607097e123a65dccbb17b9386e40582eb110138660438bb49c2f128455f4b0585c22c125c4c0e51711156e044827f018108fe1fa834b070906ae11f823b0356131a08fc0c70ab6047a70ac0e50825384e15581c69c23033c0394e0f89022efa706c3f9032a18ea705c2c7062a0c1233cc2ef0cf138261cb8a9288e7116c2398af28d43051c03380650042005c3504e0782360512702c18b028d1b7e08784348d4305140c5811a8cfb1b7c70286a10cf9381617786de9c0701a40338e018a420ba2350c2f7065a1a822a5c54b0a5d12fe25f81af0446098a6ffc4d9055e13ea5dfc4d5177d16ee1f885ba97d709c45f54ba989a213221f3c0a317510106064804087cb0f9c29e83e48c77126c31d8c6e98170e8401e8070975b16242aa861980de00140e740118b760e6c56686190022000c5d6434180fe302a14ec2ad053a030218ec31d05160d026fec32f018133ce04c8cf282e3015402c81709bf7132455784ac9bf3021404583ea9bef373467c4df5824e0ba2337c66f184137ce15184fa9bcf06246f341ad83ae06b26f8c41b086536260c683449b07360c6c44def88d2045c6be4ded8172104a6f5c2cb15ed1d6617b82f90eb137a604380890621379e0ad81749ba7022c6e94de5844a0c0a6e9c34f006520d66e9882508b220d26e9c4571ba5048609080090be9378e157826896f30c545bc4ddf8502090a1adc35b0775360e6c1845b1bbd378609481409bbf1f7c3f184570fd537763b7877908aa1df26edc76f0efa0ffc3ba4dd99b9a14926ebcba7027d37561638b809ba7116c4104dd18f4a115c3d04dcd859a37326e7c7ab0f6a11543d84dcd859e00ca648c0611921372e1ff84769b93109416785249b8f0bdc4324dc5814630ea6e1c86505ee0bac6c4cd890ff12196432885910d2115443b486590ca116422b88508ac7018c2b140fd85ea1de207dc0fb01fa14926e0c189018136fe0ba813902ed2ea62358ba89a530404228475f9a521d7c43b4dbd813209926ddc36911910f5e1eb853e9b730da46134db785de1f726dac47d18b5130611183ad098136ce0db81b50e8536c625b84a49adb0dac6b64daf836e1ef2230c4610c5d35b61b488949abb) (ReplayFast.packedGroup 6 0x66c0e24da59b4a0abc155812b0fb510361f8846f07321032746c01f0721369615582af1b49254616c89509d07014408d437780aa149c1bb40458a4e0112740c1f900e939ee02c811a9c430f147104e7580d20ac426c861d164e02144ab82669b4b14746d24e6d8a3a0ba22b0c5610815384e027807a9be7046c48b4da585d21f6a6c3c9bf19b701547344a6f863e336a502ca6f03fe2812682c35b077632e612b85248f171e2c0db8800985306bc04a4717863e0c4c38b4bdb87360e4c5094bc580620dea0b2c18302c91a6617b8698973b259c4ab86f897230bdc3514b7f811602245bf496d880611da34ec2f70d391a2e29985350d15259e04280891721255e00c80291c2607124aacbc502c924460458089186d243e29084a48fef077410f473b811e0f4237cc085011230a237bc3290c850e2605b8b9c84bf0b2c6f44257806200bc16a420f89b62ae20b1c237012a047e133811181ba029a056c10b0a4e02b416c811f05de083c08883891a0a058c3fb8bc71a55058e2938d050fbe058c3f84111841e047c17c82f705de0b6416b80ad002a043c085853b04ae044412f86f684af341412b8c1b1001095e1428c1b0fca24446c3420f823e0be417b80ad021614ec293834504ae1d74087820f02f21be212bc0ad0216047c17b801505ae0b6417783450e76306c3e9411f85b20b5c056810b0a76149c29c8257023e0d1443f8869021e21dc3928179041e21641b4890f00a625544dc8bdb06f600c46658dc506e925561a288590a72101c44285010426375a487c52710d221fc42c8369121e2b2239dc96d19722602107ce7b0fb5047e12b82d9015a149c08f8869041e0e2608884a8841f149c4738bc7114623bc0b1c40713a608444be411f815a047c0b1810b041e375a0b1c11f021e095c16c80ad021614ec4be8163011a05e43928bc71cda1cea0b1c2d9002a25fc08f82d7015a042c6828163088a04fc4aa820905c225ca0b1c80910061fac1b48162823f043c16c80ad002a042c29d811f07120bb412f8712871314ec37d825f82f2097c4bf804b0711047e16c80ad02230b7c085812b027e038c088807b0096259c4be8955009e24dc4bc83cb023d095e056810b0a760bd412b89571be6043c6d281791cea39ee095804b027d39d6056810b04ae34144ab4df38a4e341407e4da58216341437d495784ae0b640568957021632e628e8af7025604fc102811092af25dc19f896684af0bac19c82d905ae02b4085853b0a4e14e46958ce90fb6043c40187130fd605e41b4808d02c6255c20384fd101d058e1428911101e0aac3c7825702c6165465c4911880e24445ee4d058a3a2bdc0958209027d25b628e8af70256083409f495792da0cfc4d545bb925e37cc4e94389888a04fa126c13513b1058e12b8da5092102b64ab85bb049a058c00a8527015a23bc087873b031622141c48d04815b00540b1824d0b76255c16c82d71cea04f40998389096212dc24a80ad1cda062c69f8e7b080e266a736c5271cda101c73c40ad925625f44ae8207015a263a73dc52710fe21a443b885906d2101c4888ac89ceb00540b189d1135e13b44ed4e7190d2043c392407d8abe01f24abc163125314e427e45bb849a005416c89d913a6260409e8133125e16ec06382eb1cda062c42c40c787360e840634389896e12c44ab813313a226bc06b838890cf0e6c4bd424d85ee0bbc126851d0a4e39c43e986a710ce2bdc08782830e4606244944e71802a0b5c733c2d91835255e28e8e7105d10936196824c9253147457b8069018109360c78e63049a01946fe424d82c614e473384fd002a0ce473d84b703da12c4126813313a226bc49680d71ce9093624a81ed049a26ac4918957007202b459289890942269a126c49503da00541388e81122224ac4ae8d93170a02b42a78557131e15b42ce820712520a444be852b049a2bc2740c27107e613b45f585970b92139a73dc9d91362274c09e80d7125e080473acb8516222faa738c4b703ba12c2733c163031e0ca419786430182146429c806900d613f474889dc9ccb0ca41968642871312540f6851d05be07744c982e904de074c0988b17125a153c5c2416382c60b7c1c44163802a058c4ec82d9026604f42ddc9d31302258449780f10246034456685550b76302c063c0c7138d37ce1cd89c69b0f201c15a87d293370bac3f5416382c6082c28e8af70713039c1a1899b04fa33c4060416381ce042c29d851d06861f6c57b827d00d206446be8b50802b00541c48df302c512a62938d870a4e1d2a0b1c10b08a63994733832d0a4e058c2544e678fb6064409580e10289399629d851d1afa062c0c487db15ee392e14180c09be7114c7324d9381a2033c4d54b0d96220a62494c0f102450e26229810b07120522306c3d1189e124a1c4c01502160e2422981430a4e04ac254cd8305da0bbc3bc4389802a042c29d804b02f2058e293810f19b21cd422c8e82822301340e2819d038214e40258ac304c9043627b84b6807f2c342464015802a37cc28e8527007e3a0403c810d09621284560821515ee0d146c1813105b225cc1708954821b3a0403b8e691ce226fc215851d0a4e2dac57b89d31b060e7c73d40c7937e016c734403f802a031c0868df303da114c0858519007e052416c8b690c1a12c424a84ad040e24744bd8b2512f9)))) (q (q (ReplayFast.packedGroup 6 0x8545d0838914622d3c1a48395145628f42b78e0c8c772d9c51480e51c4228cc75c863b157a07b41068a2b147a1cfe0078a27067e06540698c6f0b0e166c5c182988c7738845198a31072a0a145b38a2901ca01940fd863b0ab608345168261048e1cfa31dc63b147938860078443089e050a5cbcbf3145503565c58a2e81a3034406a8b969ab32b0c5144c9f982a090a5f6c0d3019e2e5e513800f13bd2d560678e36963b081c51d4b038942079a2bac5750b820e2a569cad3144d2b561058a3a95a706043a0c11d027d18de31b85f5000a39f2149c07b13bd02d61f880b514560a0c24a8293147608345f64293892a02d4515800f144e03540be806301c628bc19f8b03145a01e43bb40b59d7606540078a2701aa05f40e88589052602d42c0c277147915c60f681f103f60e2451d8a2b145e0a0c071820900f600740f384950ae22e2451b4571974228c41a482df05063a9c0078a2702fa0e4c1c38b970b790a4e0078a2701aa05f449a8acd0afe2c740c2832302cd06e62c48587159a2cd40048b0a801f28ec00780e1037228ac1068767003e01ea139c571024908b61aa8a348397091414941b98372003e519800f147906e603280e117ee28b45608a29037208545178273032a07b40e58ad3039a161459b822d097228f425d8ad5146906e603280e117ee28b41398ac11452065409e8e1300f604c45188019006a288c66182e103e228bc13081cd048e161439f858103722f441b4874095a728ac1708b5481af13b406b826b05060a045158a2d0026182c5148b2315a635625f7ca3d07f20fdc5198a35071e2b5424080b08c1f288c0bf8a25092a09f45178a3d017e02f44998451071e2fbc56a8a350976183c514819f00660414600c62d14752fbe24a8223126612e472f860f16de28a20e7c495147209ac027805b13be28a406883a51c82153c58b81cf145a09fc51581f31c55073e51484950446073c515827b03b628bc130824703fa1cfa5c1c4eb09da105c51b45d985ce288a0e7c19704e607cc0e7459781d6165a2ebc0e313be00ec0738a2701d628dc06180bb02fa175c5158b830bb22fba5c1c0c301c6277c0738a270bae28ac0be803b01762e0c5198e9317df079c0f581ed05be01bc2a7856d02492e0e0738a2701c6277c0be808100ba03ac51b80c3073639042a785f5168309d451e45d992660fc474c8a328baf05f41398b5c845709b41238e39168208aa2b7c1ed01ca2e0c74e41218bb2175c2b781208ecf12841c845978b2e28da2e4cbfd0b2f0fcc51e457b94660fbe1fc8a3c86a30554512429786a22fba11fc06307de020c06a823f07260e645188a39009e2e845178eb9081217d42bd85971c96101c19f8299052e07d40fd824514561724514440982fa04d4511423f81aa018c1f78083081228bc75c823f0bb22cd40be8a230b72103463a45b989da28f2204c0d507de2e8460085b902fa288c09a8a39081208fc2ec45b99742300451880d50696018c1f780830ece0e1c2dc8b330b96176459a83b51c42138451e476787f60eb45d083e51802038c10a8495158201ec3b38a29003a07c464f8a2a847f2ccc11f4ebb893628f275cc2711479392e19f818698eb04d451c4133826628e2639ca2f03fa035c13884e509da1ddc14a824714592fce2508a3a975b083451d400f8262288c0078a2f18ea28ac10681311446003c5178c75145604f451c83f901c2384c5188c730b7a2b345f982df05062eb25f9c06502462fcc0438e4a98eb09c41fc860b09360b840e985890b1a2b342e08c750245003e1fc8ba1146204f451c8c730b7a16fc5668b091d7228ac13b849b05c2075400781229d73038475c82df04113ae60708b1d144a021c5a74e9f969e28ac74f863a9d6f03440394eb185be048a757c39b0732277c09e8a389ab3091c0f7829498ef0e6c1fc838a975b31dc03d42098412356403d40b5991628b40448bad13be0cfc517827d01c63abc512807f016a0b845ca8a229d5f038c13e8065010e0302645c08119152eb60308eb1175a3abc040807f06720b7c5168be914493ad60be8eb3888a288a5d6cbad0afe2d740c28a2302ba3ac4040807f145a289407f81589d6317d431b854f000a32aa757c1d3016a2c5c0008e7c9d5b2d9c51d460b83de07dc51d8a2913be004c5b38a36802707d4276827709360fe4756860b09360fe45998587070e004c6374ead94763aac4ef827709360e645608a3901c204d45138a23067e0b845f58ad303a53aae06b827703ee3aa61cd8cc4877b0f4c1de460f83de091c3074ea787ea0fc451a8a3701162e22752c3d314612d560988a22963306040be817b1446289464e8d068c17182c27345c9840a2d52272ca2f147609c406b81ed0736331451584ed07e2081c514803b00e6153c2ab85c90b3a0a541228247145a2b7425c84e4870701fc0338ea313be04d40988a39144e0e641ca817b146e28c451d80e516ce2af45d08bf7145207b41068a2f145a091c515826f01a62c6459183830b2d3a8e1ce8ea1888a28e274fcac31d3b07c45144e9b89360d241fc838c943b0adc28080e50441284650e8a1107362a4250ec393072e287241dc53110753a6622481a49d2f03340c2479186360c8418a8790907714cc29a883a9d2b11ac1f14b6d81a22db47104e9380620e4273ac04d1d1d369673a8da49d1f) (q (ReplayFast.packedGroup 6 0x8fc51a808b09da09c403283f100c603445d681d50b3a04d4511817d067e15ac32c8d4f0c99075600781d4824b28cc51581251452065451e8eab18de277c2c3800f0b3607565138133867e2faa092c0131479041e51d820b17062c0a059c0b304f603bc31d8a3a8167110c51c83a5126628bc2278e9914460e0c2a785590ada176c08381ed050607ac16f8125016616e451d80ff1c2e28c2083c28303cd03be0778ad517fd03be3b88a291476082c3bb8a2d0bae1762039c03b01862af40398a2703fa039c51740d7946200f41d281f70b722db411640cd945a056451240ab84f602ac51981e7092a28f43128baf01a2033451b8a2706862cfc51d40ab84f62c0c51d406189aa09a2005c15b144900160028a3307de28f406b8293015628940028a3300c2288c0108027001628bc5ad8a3701de289c0088b8b13bd03be06b8021001628bc0138c088017001451980ef1456126c06b829300c2288c12d8021004e182c005817d144e003c5da89df1d5628da06bc0ef145600145198a3d093609f41408a2f145a182c06b8b23146e16342e08c0f1d3604ca077c283147a075414980051466018451180ef005a041c4ef839b03b612541c585bd0b822b342ac82731d620792139c00514660e6c0f6807483b7041c4ef8005146600b4139410781562894083802f00360084013802d12662eb40f281e703b63762139cadf03cd076e24f8a3a83ab0a4c0308a230042009c51b8bb5144e03040be80e513be001451980611446096c07785670ac6020c1cb8133946a2aec51841018936182c005c00b1c4e0e32055ca3d020228ac0308a2302fe01fc0028a3304b6126c1fc813303b628bc05581d513bd076e13e813385260184511810114560b841394101805a04040998bed145e09ec1934133850601fc0308a2302fe096c080813301de00b420581ea826700142bd4101800a28cc0168283052604040f282df07de076a080c133145e052c141829300c2288c0bf807f000a28cc02f825b147a04045d683f9040e277c2fa8a290a9e38da099c02d02662b54568413380fe0184511817f04b60a0c1498005146604cc51b83f101de102e16f85688527008401380c3018109ce0028a3307f2076e0308a2300fe05fc077825b0ad1040648784a50a3e0422002c101000a2e5a0eac27d050228bc5168bed03ee322a002c06114460b8400241338042009c5c74101805e0e4207fc03d01a22db42058a3507862b5a038c2e1145500160308a2304b600bc00d8391092a001451b807113be003c70880e5144e01ec0be81ed03b609cc515407180e228bc5f6802f0722125412d8101159a38fc5cb4071800a28dc0178391004203fc0758b2717dd00160178391092a096c0688443147238844ef813302020e945178573159a0a4c5848555145601c400281d48267110c51c825b020215cc5668b09074a15541c1813314550e0e5f68c0b1462385c51d429381fe09ec3128a3c826707dc5608005039904060308a2301de048a07fc27d00c2288c12d80ef005e008401389330182030c0738a2702fa15a403f8a25020a041c6004061947a0404030827d145d01860808061050628aa030c1010176006c03081ed03ee0a4a055cbed0936279c51480131d5a28da030c06107f2040a030c06117da02ac08080ff144a01fc12d856b16120a04516819918de040a055c10101fe289412d8021004e02ac0bd8a27001e330c1418a3d13be28bc51581f7089e28cc662839d026504060808103889e28ca080ca3d0202009c01080c10186131451580ff144a096c24d83f90706289c0bd81028707030c0078bfd1d5e33144ef410380c201fc2b58e2916120e0a080c103020200bc4998a3b18ca18b45194c65804e13145158a3d0c1628bc5c58b4183f2277a262c12709892b7e56a84e4898b040c080802d126607ac2628a330b03128c29244c5805a07942628bad13bd131601380210182030c0168a3d07f2018c0f281ed01fe289403f825b098a2bfc01d8a3b040e28a2262c027004203040bd8a2717fa3024272425b947a31942c0826b005a09d41388a2d145e1314706825b064f2b540f3425b9762077426884d504b60c9c11d44c584e228bc2628c650b0209ac0168b4103d607941058c6c898b28f4013826b00422b7c51a80c118ca1604017801b005a24cc13a8271145a28bc2628e2b03ca0aa467d823a9c572b7c51a8b4198ca09d451684c51266372256fcc650b0200b41d68b41147a09d41388a2d145e2b7c26a84c7168628ea708c021004e03940604b419c22160417382cf168228b41878425021138462c0826b005a2fce5f981ea98cb1604135802d147a09c45178c651c1b2b540f24c658b0228f413a8a2d0662334a2c0c58114552e0e4998e988c4b0fcc1fc83f7146e28cc51a808b0c492c065b88a38958307dc7084409945606545198c6f0b1a2c242e083f904ee126c030800f144e0e341c5800d01a628dc06883990ad6102451c4abd819a01c239fc27b0c77082c632456f8ade07ee0fd8a288adf2b0405d8c1103ea28aa069ce211466003c51380e50ade28e4204841714762d9c27b8a29145e07ec0078a2709ee28bc0698a3d04e20fe45b38a2909d6039403180650c7628ac2ad8a2d0102091c580463b89ee28bc51e827116ce28a4072873e8adf28ec0728e2114662d9c514863b145e) (ReplayFast.packedGroup 6 0x4a031c19b052d002e095800b00e628aa005c0070016039c004807100c616dc003800b01d628dc00489df0736303451e407380c616dc003800b01d628dc05d800913be24cc0778203092a28a401d807318d61134519859717f501ce003800913be002c077849501d628dc07381ed164a01c60a484471465018e75080070012277c00580631456153c0758a37018602e405b800512660e940398c0b145228c4101819b05ca0a5a031c54f0012277c0fc8007001603ac51b80c30012277c5b88a39088e28cc1cd80748017040c0318a2f00160342031c0091d46277a005c007017624cc095800b146611340d28bf2801704ac5178007018602ec00489df0016153c71b8a290336004e58e81e4801716dc095800701760024499844b174e06945fe8eaf03d60fc424a838a800f002c51b8063146601ac00489df0026001c51581f717da2fdc51680d7092a2c8c58b854f00e2111c58040718012277c0098007145607dc0058a3700c628cc0358bf7145a035c24a8b23162e153c01a8a3100e2288c0bf8a25010e112422180c1039e183a06bc00b146e018c519800913be004c0038a2b088628e455f80d680e301c45168063198228ca038c00b146e01c40318a330026001c515826f0012277c0fb8bed00ba322c60984950bda0d5451a8a3d09762df201ac03d07423ada005c063146600244ef8013000e28ac0fb8bed0016125455f8a31007a00d458385cc806b018c519800b092a0e441a38035146a28f40358bf7145a12ec03883b50786104a06ac17d144d002e01a8a35147a018c519806b01aa2fdc51684bb000e28ac0cc8071002609bc00489df03ee001459185850b1a2cdc2e585b1045e138c17d84eb082a0f0c1db814f0015035601a8a35010603540098007145609bc5f68035146a020c00489df00ba01c40318a3303ee125455f8a31007a2bfa06ac0710026001c515826f0012277c0fb8bed00ba18da01ac063146601ac00489df0026001c51581f717ee28b41aa8495006a2c8c5188b17007a153c56083a301a7110c51c407180c628cc0388a3d07ee08b2038c063146601ac5fb8bee80c7034c0038a2b1d76004c137800913be07dc5f68541073a28e47598063000e01c2031c0071456018c51b8ebb0012277c00981f704de074c2c685b101aa2fb451e8541073a28e475a8a2716d213ac27340d581aa034e1fa80d3146903560098007145609bc5f681011479034e0318a370012277c06983971d4a104a069c013000e0346515826f0012277c0fb8bed198a28f2031c013000e28ac00489df00bf3aac51e40078506001a01ac0d51c920ef2003c069002600244ef8b29146a08040038a3700d2004c1d6855b018228b451e84bb082e28ec5168bed09d613cc2c884cb1452081c32b40079476004c142800913be018c51980d1092a28f4272827109da034c1008bed0012277c02f8035000e00ec3088a290b7e066c2ce81c3048a0a52069c00913be153c2db8c7681a3018c5198013050a3044514800913be07f401d805f0aae16746398a3c801f09b400740638012277c25080b2802728bc0698013145609ec08340138012277c0fc8a2f01a601ac0098a3501162e62009c0d1145a28bc009806301a601ac51d83ad04fa030432a849d099e28f425d865681a328bc069806b164d018e0318a37145e004c51d81ed0422082c5148a2b01a2153c58b8c711479034600489df01a22cb2031c063145d04861a1813e81ab0f4c20a40d380c628cc0098a3701a628d406a8a2d01122d3c515800913be2d242e085590736034474040d58446034c51a8a330012277c51b839b147603545158b43169e133c3618a3c81ab004c00489df169216fc58481f91645034e0458b4f145628dc5198a3d0012277c13b81f90012277c0688ea8816b00245a0405f87363ada009c013145602d424a827d00bd02d675d8a3280c728ec27b841680bf01ac060802b0721004e24a873f147500260048a3a801f091c14a400d9d1a01ea004c00f144e0034511805f02fa034c51b80d1002607b410a820d042628bc5158a291d720cfc1708cb70b12161c5848acd0afe166c5858063053200241fe856a802728f405a8a2f1d72034c51b80d1001e289c0068a2302fa017c1f984ed1c4228cc0098a3902421032009ca3301a628dc0098a2b0c16049205ac00f144e034c51b80d1001a288c0be805f01c628f41f98ac300f628a400f8143016a28cc3b38a2b05c209dc0dc8cb6816b034c51b800d14460e0400985710811003600680d3146d018e5f68e4a801b003c5138005126600340bd8a25089e28cc11f8a3516320eec0ad830d06b900360068a2f042a2e840718389147a11142278a391d3e3562006c00d1c4228ca006c00d073231d2006c00f144e0cfc1f8806301aa3ae406880b5001a2c4a06ac00f144e11bc63a40b5801e289c19f83f1016a2ccc1c240b581a215f40c34013801e289c11f8a35070204d451180d5166602d45178185146204cc24a856f002506160328005009e374c0cd81fb002504ce1f8839316bd02d61f88ba101c62b0c1048a3114520b7c1c983490ae202d41c340d5801e289c11f8a3501160a0c06a857d001e289c09a8a2302fa0fc403180d1000a09c419f8b35030a01fc0ae8350802728cc0078a2703aa28ac009849b145231c42c3859b0265075651d800f144e))) (q (ReplayFast.packedGroup 6 0xc5c18c8700851b0a041e34261953a2f6c50c4209835e306a102c3230519069617b871c801b15c46e7400387fa0824027800d040a01941a6837b1cd2107422e8acf022a06940198089010a098400186610ccd0ff602783fd00f60d340ee839087fb0d340278e6900ca02dc6e6839103c2128c2cb428d8dbe043c1fe4205840a39d2143c287051a1ef22cbcd8f1bed055e1db843c8213055c08440078632001a2c8cd3510c515d62ba8b0a8b1b1e143a1828b0ec9162e2998cfe8b0b0a14614458186360c8c38f417b8b0205ec0bf8a568b03297c529457f89aa12242bec235099105f60be8a5902f629520bec17f02fa29821a9c23706a500361068767094200c400680bb03cd15ee44788cd06d223622b9c48709120eda1aec46f077604ac243835d09920c2c682457188b2115c3d2456f862a1bf22b6c36b1a7630fa2b5c521094d15a669287248acf11ec62d41ad846a12240d6456380f2085a2adc67f1861001e0a680068ab312bc27d45558482141c5784541880613c2291c04116561512279c41d00be11741c683b7069a10e2273c017004201940338ac7027e051c22e811a89cb115c61844e3895e0e1a262c4fd0961127e0428260893b00bc00f811a890b005c01080651c0d11c61c88c8888df2b5c1ad845088c3016c590444d837606f4019444b818a19a220ac2ef1b2110363bf82f510fd102e17b875a8813389469b43fd8cfe0b721fbcce510f90fc642982f7117d0fbe68f8908878f14742918c9e877b0c542a343b7822a046401941e58902079213bc1b904ed0b9e17381428413038c10443958902129a1c6c45d1ca50e2e26c8de2871313445d8438794d234421c2c2cd09090e0e06d8bb886a31f3c693405780ae2baa193c057038d01c60388a11073a0e641ca8a0e80e301c419383a3073e2852193ca87074a282a038c07115110c961b58457184504ce22b8132861b18d457885fb0a0a316a184c45b1ae217bc2f885f90c46343462d41338836186c6b085e90266117a172cd8d01990b8e238845f07f60eb474a42c1850a0fec278429389b2168213bc20f0f0d09ce2a384071791096e6c48dfc84ab2bc4297850b18c509060a68460847f0c7c31a41a188f6068462d422f9a161232038c071153108b602d8bc5038d08ae2478c35039d080e3b18cf483f707ec3ec82f7101d07ee17582ef110907965d884cf09aa2aba0edc4670871075612b8356839f0b1c18a82dc839b0a0c0f54199833232620dcc4d3157102be05784c8834711541b48bd4832f224c4508367119d061e28e8af6830b14c45ef4173941e0f1c506416782ce1dcc3b4816706ca1db20b3ccb30ed105660678cab067e2c320a1c283066d04ce1e28630824b05d40288172820f02dc0c841038c6a142c24641018632255207fc0f902a903be0288d3c81af014405340d593362162069ca0503f207c44fe40d1806232a412040cd88ae2bc205ac4d5046e099a059c41d179a394c21c8119022a0e3c65740ab8a561fec19680aa815f088c181404d80ae01340a240ab85ee21aa040c4db04d101ce3de87b508061eb2001c003148628fc1238a4080e328441d08a1680c703ac20b4061858e0c8c0db8309044a09540b082dc80bf11745e64013835e301a008c2a70689003e26a82370999002e26984db0f0d002606f80a4800f14cc559400589b63712001c0031506092c53a4003849e092453840018016288c00487410002001c0738eb9145d000600380010b92002c511800915a5000600380b9016e00244ef800512660004515800303da003c171820103fe28bc514819b00c602ac518400f83da002c5118007018602ec00489df03d22bf451481fd145e28ec07580e7094228dc51380111465000e0058a230006035400180d70aae16742a785b70016288c0bf8a25000228ac02f8071145e001c5fe801305c601cc51980811452003c51681a3061e0b040308cd2801f001c06185b9001d02060038bfd017602e405b800913be0014499819b00c628c4099849503ce139451e4073800e2ff400489df126602cc22485808027001c00180d70a9e2cf40058a2302fe28940008a2b00be01c451780c3017600244ef8005010228b40398013145102060ac818d17d101ce0cb822a80070004515805f0016288c00380c30012277c02e8aff000600ec2b48a2905be004a02fc005010201fc5168a25061e056a000c00b144602d402f8a29032a00042a78b1705c2073202fc0b50016288c00380c30012277c02e893500e628bc02f83390002153c2aa8557015e15fc2ce8a27052205f474b85f5064a01fc0b34001816a001c061800913be01bc06b800101a102be58b856d0016288c003800913be00140c68b0516f6033202fc073145e02d40058a23000e00244ef80af01a205f45138bfd01ae15642ed80d300be28ca069c0070016288c0be8a2717fa02d405c80b70012277c00289330892034c0778a310b7203fa077c05b069a2baa069c0070016288c0be8a2717fa00244ef83a501a5035e003800b144605f45138bfd018600244ef80751d5e0e940698a3281a301cc517800b1446002464889de815f002c5118007018600244ef808100fe02bc5168a25192a162a039c00b1446001c061800913be039c513817d16b901c60058a23000e039c513817d018600244ef805d191d004e0cd80070176) (q (ReplayFast.packedGroup 6 0xfc09988211142228c17b884d062a11b405c88990806062c65d413389620dd41d781331192230c2948325116904ce13c836b14c6106c2de813305fa1044458840315250bf605c847b149633fc17e85f682670dac05c8497118a215418981331161125e05c8a4b09d217f4432862710b10bf605c82fd0a2e14a4296832d0fd50ebe45f88b9117a22bc22b85b915e507e629480b9062613d201fc1f915ae00fc44a881f110e0c04294852b111e1f7424084ad18da077425b4301862a0b2e05c83ae807f07e456b803f18da12dc00b848115ae12b40ee808b0596050a01fc1f915ae00fc45382ff912e09e645688a90a52065e19288a4807f12ac13c84b106ea02e420d82ff105a232446188bd032e14a423d8a63150a0c0401f42ff84f212c41d683750172125c1b58a63150a16f417f863d09ce22c224bc41b0b3e135424b4279898609e4255c8a305ee213424cc32d1b1509e620d84b106ea09e424bc4b10172209c45f88b90a7e14a44ee89c7092e2d5a13ac31706261e5a0fcc1f9186e02e46158275112a207c443879f111e0c5c29483af819a222a13acc2b186e0dd405c84e5017212c42cf827509550b2e2518dfc84eb12e405c841b06d62a145318a8f075e16f418084cf152e11e42438275007e0e445458499059638d22dec82f105214a419288248b3f02e4413889b0f4e22fc45c83170acf14a427ac0cd115d13a61898cfe89cf02e467f44e59046229c44b88a90f46357418b8cfe8957208444e87a1062e12162a185fd1b3d0b2e6b384e884f30dac4df853e83ff0dac67f41f9850207e429c84d51c7907e629f8519098d07d64518d6d117d07c600b8b64817314cc05c88ac8387121c1dd40b98a6602e40b9c2f7109d02e619480b88237134427d40b98a6a02e4408832d0f7e14d4177882e81a70bbc19687be817314d417b882e815314cc55a406986e2076a033c0e704f20afa032c2f701a900960b989e2804718545f0402188b6306a00bc5bd004a005c1968674802f16f4034802500ce0194010801701a619f405c8457004a019c032818b027e042c01185070a5e18842ee80a8804702e422b811b00d2008c012842f0bc618a4297852b03e20a9c0e1832115d107c6012832d0c91070e012832d0cbd046e281850d0a9502e603482850046009403380650cb60ad415386f30cca02e422983210b7a1b4c08d818b027e042c363867d080e13c45ee86130a1a324a090c36914b5046e034802500ce0194010801701a7046c09040a9804a0cb4272867880d3008c03480a91b02196c05c81c30cfa114c1fd806700ca034c09f818108ee17bc2ee85bd0ca218fc272865281a704e40f840b9804a019c03285bd0d4102a603480d308a60fec01181c303e2060405c867d0b7a11dc2f785f10bba188c054865b0c7e1944617852e815317bc2ee84af0152191436386d30dce043c6a841f180ce01940108017027e16f408d41c3804a062c1a2802481a7009403380651c0a070c06980688387019c24240d398f62be46f640a98be2188c2f785dd15e614bc36086e30d9e141c6b1406b86c22b22034c5bd00d200940108017163e046a034c06b00d212ac177867080d300940328067027e062c640806900d6009419682ef199e1902035c02500d62c7c322406b8da601ac03286c7190201c401280a902720d12054c10f00d301ac03289eb149e29341cb89ee80470094035806505f21b1c33e80d300460d1403481f507fe1b2c233846b0da6320432280710272043c4f5406985f2034c0128023068a060433e86c707f637b423386d90da6106c22a84770bde17746b186e6804707b42df802309ee139a011c0d30cfa0be4363806b00d207fc1ff86cb08ce008c0fc89ec804719f417c86c701a607fc1ff86cb08ce1b4c22a846b0c8a14f429d8c83004a16fc15780a900d201940118a0313e627840b0815f13d204e44fa402385f2019c03281f1004627c417084ab0d05008e01285bf055e07b400b8023038507fe01285bf055e07b40348065002e008c0ff8a0103e2070c4fd41ff83da01a400b802303fe07e40e18a6c83eb07d4034806514f607e450340d383da034c2cf82ca81a70be40f6806900ca167c17680d30d0613d42b345bf83da01a40328017004612dc0e280d28b7b117463e45b98c5217cc65f41ef83de247a2d8c5cf0f0d159e2b3853e8b3f005c01181c48acf01a40338e6c85970b2c0fc89f683eb01a4032820103e9139e012806900ca005c0118a0913fe034a255c32d004909662998634817f028c040402599e20cc412c82f70d1e01a403382e90a3a0b0c70184ab017e01ac01280230cfa0e3427386d30db2365c365820f047619940588b810ddd12ae17b86c684b3346c70180690d5e1a5412c86ad00d619f42cf84ad0a521aa20fac1f514010b2e03289f703e207d44fc40b98172105a12ccd1b09561aa434a86af00d2019c03282e90c66380c161851d05961a2417c864b0b621aac26884c71752088c71d825916f20aac2d584fd0d4a17ec2b38b7507aa1a5a2d8c06b071a1a7c33e84e70d36174c34b8b81041e198a255c06b00d212ac3358e03095912ae357806b00d20bcc255864a8b2f1204256459585de1c2a030c5f70c0216642ca85a700c10f4604783ff06ce0f42251c2b3094509861308a1f1c122a6a251c18f06890ff61038e90878f) (ReplayFast.packedGroup 6 0x2e417b88b705cf3584317861b06c2179c2f982e2834b0334055803f1a3a0b240b981a504a7094c165c0070e5d0b261078da5017e31240ce8ddf002e083c6d286f91892135c1188b4709f9069620d80b9059211ac67581a48593106c05c82c91ac218bc57483610bce042c14789b68593106c05c82f71ac218bc57483610bce042c087871d051f028c1f38177075a1192129c41b0172115c120872c834b069439741a785ee214a0a8c55b039d02ae0558151032f12644514151815600fc0a880d3032e22b412987ab062a0cb43f581b70172069c23585371a8e169c2d788c70316073c70584d30216052c723853e834f1cbc4db814d039e069c7194253862a22b405c82530a762acc0a5814d0e5e028c61c4253862a02e4107872f029a2aca0cbc0ab02a2065c129825b85de0cb43f04253865a0bbc20d80b91b060a3a0cbc0ab062a034e069882e82a302ac41388bf062a0544295819681573a2c055817382e622b2055c03f015603341f883c30172347416586c5119221644638c270a86151c29b836f0b2616cc2d7825b09b61eac30b828b044a0c7418384df09c2160c129425b919234744638d23035e216405c85370b5e0b243f58c2706c2150c17a8d470ede1eac17388c704b6137446281dd116e001c66c8af701460a3413342e78172106c17e8ae885930b245528e331702088c0a687ab0e5e0b9626d80a304cd0b2e68e82f107e1096e2a484bf09dd033641782f7102102ae01f825b05960b94456884f0626033428380b9019a02ac22b828e819b02e406688a485cb106c01f825b09a6347417282f105ce2312178c2f710ca02e420d828e85cb02e416582e51a3a150c2fe841b092a292c5f0836105e232a417e800715d21cbc229812b072211440db851b041e1eaa17ec1af036e26dc3d58c8500c602fa178c47b083602e429482c715610b9620d84d301720b9468e85470a6e18842d782fd05e2216429588650a5d0bc6552822305e2397446242fd8fce0b9e5d883ad01510b9620d80b908f60b94164852d1a3a2ac2172c0b90f921fac1898529019a1f8a165c0b9104620bc20d88351a3a0a3e7338ae884b7229c41388530626096c45c84d317620eb420d80a884b7209c18988bf0172159a0fcc0a302ed065e19687e4829f0a040d5835b1c7503ce5cd81c3175100fe01f80f3110e053c0cb884a83cb0c5c6f24197912a0cb46db414f802e222420d881f0d6a225405c8313029e05fc448862f0482166439382cb0a1214ac1818b810fba088c3cf833509b218746de80c082ff005c26884810712392417e8ad707762fdc25784ad1bf6007c1588e8f168a13f20a7c895111e14a418982ca81e700fc0a780f302fe07e4196832f03ca096c44b81971159096e00b832f065a096c44f86bb0fbe0b246fe82a517021e8426c8bbd01be0e2c58a826484b70b941968b4b0fd214ac12d41e589020e2456b81e5077507e60bf82ff002e05fc0fc828f113e1aec19687df059237f45c087a11bfe128c25a428f851e0b965a588c6851f2d2c460852904b70c9445941f9802e134433d8dfd0572046c27e8e55096907960188d6482ff0c5445f832d0fca14ac0a8889a81e7053c07988a7112e22b442783131aba02e4452845705c903ce0a781f901e63a2c1828b4b10ad03ce745803f03f20dd41b581e5092a12041c48e4905fa0eec56b835b050212bc01784ad1cae056c19b82e7138225644da896305be0fe4079817f0ae907960fc81e510b22154294832510a107960f2814e8453005c26884f9023619ec5c741e586260dac05c86350bf630fc525850503ca23120fcc14f007e226c429841b062607e455b88ba83f322fc189841b09a2089c0fc88b907120eb422f85ad0c3d089e66b88ae82a302e427a414f904e2084411882f06d6053c410832d106a1efc64d85e30c52300a0a7c82310420dac41a8d1d1ac104ce0858ae8807f00fc44a881f110e0c5417b884b059614ac19687dc807f00fc05c8133112e208435c889f11421adc44d83b1029e213418a862f199a179c11287a108c6053439480170d760a7412d414f87620c4c3178c27199a12f42f3836306da08a411384df051e118c0a781510ac90a3e202828f17b904ce01f813306020dac1ca88ad1156309c189884f065a065e3f0852b032d0e5601f813306020c5420d836b184e0dac05c88c71a123072182c41b06d602e41898543183a17f41b58c5d1a12231a180c8a71176106c18a8ab6826720ac4138823105e106c41a8d6a807f00fc09984811756056c5f8802f0a4a0eec29c84c6826704cc44a881f110e223c2948300826700fc0998315029602e42d44279858e0c120f2c325116100fe01f851f04f20d6c0f2844909590bf6636839515ae079213cc03f083202e413c8895103e22341d7888e84f300fc09982fd1136228c44e83150a52106405c827885fb00fc28f82fd0a7a0d6c26342fd807e12c4099851b08320dd4236836b07fa130c05c82fd0955130e05c84c319fe2152261c0b909d212ae60e88c508ae22c2236cbbb0b3d0ff625883171a3a14fc26a859f0f520dac17ec2fd14c504ce41385bd104100fe00b803f0a7614f40998481176214942648ad7121e395c5fb82811c7612b41fe81dd066e33cc2364133817204cc4448895103e221c446888f092f106c1d7c529062a09e61638c428267))))) (q (q (q (ReplayFast.packedGroup 6 0x1eda324c369001918ee2a188eb17c623a221fc401087d11fe48389050c9211fa0fac63b03e9195e40a883f03061c62324c649120d1836200860c8cab14d4298884689971eec61387b6838713240e184ca8ca70064329421d85d204bc10e465380560dec6fc45638ac6030215ec2bd042d19462ec800c8c9b134c57c4313906e0c4c434435586aa131a325c03702b118de561863684ab140c12a4649908608943db44298a862f6460e85fd0851191673788e51ce5047e08f82628c8317842f185fd0c5214bc282848c8c7718ec474863f86ca0da446d463b86ce0da446846179542185a31bc21309f518ce2998535107918c6299853510710ee61dc8b9e8c5b0d5c228462786ce0da4465462580560dec042808b016e105c1f2461f954223841ff890286c7120467c8363006518762408c608c33186430e83a3073e287a30eca13074a2a4a1f1c3e306aa098230cca95153e0e8451046179192225420188b68c2b01c4006461180b20dea14cc299162201ba01cc0cf04de0a442cd85530b0e1862000c039006e0002307c44b170a0002305c3691a76317a2fac3ff11c117b65b483448bb3150c2fe83690baf12342888c1c8b8314d45ee40d59946175c69585c119aa16e406a45d799aa175c2ec8c270bb70d842e545d98bae119c2938ac50581175e2eb85310636150c2fe8e2519aa36d406a45d785de1f2c3e985d90e120c8c2eb8c268bb31f440558ae30f99175e1b387c88207188431185f90205174e246851108650a3e6188c9b02160a3a2e6c089010a099a2e5c45d083a076a2e4c2f109f9170669f84571a55045e4b382f11cb2030207fc1171bd203fc1c345bf86de13f207fc2d1046603fc1884067817e019c172459f84ce34641344005990a0c1400241f183e202fa21fc40711a9106620c843e8583167c37f417389ae05ca146c329058102ae22b80aa84830c2c14642018a6a0902059c5270165040629a810080bb017457f4159840205620b1c4d502c516f60678e388ae703a473b45718ae6386a260c5711b9d0f9e17284c107cd15c66e8857108b61eba2dccaad0a0e35a22d9c4db013a396a2d8cbc7065e0b8c27f42f386660bca2d6c32106361cf22d4c31b062a205a2cfc7870f210a3e1b0828e8b2b0c6c40d458386360c5440a45758a5614a4402416d82da04fa2b9c2ef05ee1f52272c4e504c515ae06d82648acf136c57c456581be35022adc45d0875147e17787468a2f14342164509855201e4110450181ba035a0f3c77703cd13d6183817889e714d4298881889df0cd450e80c083cf079c13d826289cf060c6e544e59a820992270c04f0289137e20780c0899f0c8c67544c385e214020d5c1ab0995110625f803285970b2c27c443b88ce110421d843906e20e1a220c467083e09d41c3837308811086131842104c912fe726843a897b14f427d44ab8ad62bda18fc31f15dd12661678df4890706bc08581ce844f0c6c113446d85de360a1b1c42306c511962018c4c81a711ac069444d814611ac0ba428f88d60a3a224c265033e108602981c4829f13440a7440585da1dba1fecb930a4e107471d80f28237046c0bf84b487930a4c29384690b610f1e1b0810b17a1053e0a780f2832f0acc15080c0801b00340cb832d0fd61b24176814d0edd065e177800d05f20cb43a384a30ce60c5a0a6c4a3062d0036006833101a900361e38811001a1c740cb80b90c5e16640a6884e878f00340cb80b905ee20bc397862f0b3222b40a6c14d1c150f1614d82a90181065e38b819710210ede05d819081ab105406a4025804a0f241e283cb13c90b061968643062d0036571800c83e30b0464241579c5e0de2032c26304ce037415f400d801a0ca4032800d10b20cc40f84017802e055a1d7c0170ae50e5600b84f280af005c02b4389802e11321c3c017076d0dbe00b8d4a8167005c059436d802e1e221b1c0170fad0c9600b8482852f005c14b431d802e2d4214ec01705390c5e00b8dfc860f005c6e04305802e374a180c0171b990bfe00b8d7e85fb005c5fb42f3802e3012178c0170c390b9e00b8ae085c7005c5da42cb802e2e3a15cc01716a50a9600b82a48183005c0604033802e00ca13ac0170841096e11b80f280cb0034198806484a7121c6c7422786461c720f8c2ef0f9106960f88bbe832f0c4c18c871c82ef13bc2a48cbc81a7005c0518be5190a38640bb40ab86d60c942828507187a123201fcd0f08ed00360068197002e003401f80ab09ae034c11384570d920692113c01709ae1afc0d2cdfd02e7103c15c84fc82a311ac04d8de681a705cc006803f0156135c05c80d3034a0f1c0a886bd115a18d43118af311520e1c257832d0ed60bcc3f04151834a00340b980d302a200340b980d3034a106c1e38227065a1652113c0b90481054645f87ab136e06dc0a841a5801a069412d88ac834b00fc055800d01a60c540d288b70836135c05c82e6834b0c5420d84d70172186c6b085e90be60d8417782e3065a1f8a0b9c0ab001a033600b8c331782063c6fe400d9d1603340d28275001a05cc1298d5f115905ce13a80b902e6213c4528aef0e5505ce13a80b9083605cc120871c82e70bdc165400d82e600fc05580cd034a09d405c82f1001a0b1c11381b70a6e169c16e842b15910bc620d827509ae02e417882e710a10bc620d84d704ea) (ReplayFast.packedGroup 6 0xac042808b016e097c5ce87150722105c1c6837b02060f9434c4109804a042428481e682130cc438a8209004a371c14d80b3021206ec15584bd07290a6e2338c1682130e3422e841d0a4e04ac05981bb037a0e5429e846f0662042400683c5069a0d64208861901b20994263866484eb0cd426f84f8821300cc13a8108824f13542d04109859e049c08a8108804b009414d82bf06560ba426c833509be172219ec12b077a01341808adb15ed0cae095845d071a12d434b838f059a0c0434a838709c10ba6012829b057e02ac5e0832b031e030215fcc3301ad0a6e01284b6820f00a400c81c48157102c3af80ab0eb900961968025020e2e74121c2ab09b60cd410ac4df09f9041e083802509620afc109c1dd0256380424c81170b66079a08bc4c50711041e01284db08ce172c1c68c1706e20dcc2508cb5095e307c1804025804a2e7415584af09b204ac1098107001a0cd40608117060e026403c81af0376081c07682651bd638041fd8243098e0eb410a829a81230bdc048429b9b8e306c14d8e1d0a5216a214dc57b0c4e024419e8472842b0d9c6288492804b084c6e3810703da1044174829b0552084410a837502ba0914060808701120214045869904ce009429e8dbe85d312c410981dd02560cd4174821702e201e406042e983ba0ba47008d531b8e06bc0de84a3093e1a6418084c5871e12b224fc00d0d36124c2ff85c7093d128e2ca8c1a893f10041d383810959084e5718107816606bc0dd8211040e084c6f581070e2a371c60d4107825611741c68147028a2b940838387072a0e3c29e84c481230da41b3885a804b1a6c012809114890c76251832b01810afe00c862482eb137c33441718112127a05ec46b010e00ac05e8df902e20dea07cc0a309a611ac03382e5017e2f940ba8231046a33f407c82bf1876319c1f642e7827604f45f2418d831a0b9a04dc6b7013600840c580a306520c72289c6350a262ce204dc02115c600840c5834501360a8428b874b01561ad204dc0210316026a0c6c18d062d026e010809b05cf0ca432182e6813700843c3864301360c762358c9d02ea044c0ad42e788d60ca45b1834504fa0b9c0ad81130639026e04d831687c712c41f1446d854e2c7a02bc3bd00ad112e0728af4882b1a844e243bd8062344a17fc5350779008617f8d3f0d520bbc010841505fe0354225846d01aa119c29384d308ba0a7c60f83b888970bfc37f830d1a99105617f8d2b01aa0084225841508db383c0508571035e311220ac2ff0dfe1052225c2ff0e2a34ac20ac64903bd0bfe177832900421054225852708ce2b14010867f0d06172c006836108b60bfa225c46d082b19fc01084150d062bc42a185050bfa176c24644158d0619fc60d8af10a0e0b645748677029a1d2a1dcc4d308ce2f342ad83af0af90bfe3c58ac8816b15bc20a40a1846e02d4050809d0772021417f82f2853f173c14f8336882b151c60c81b70cbd008620a82ef016606bc3f6870d064600843ee406180c2309220ac2f70be2112c1918414889717c405981af06461aac225462396e6387a2f8c2ef0e121c442f883290cfd17c635d870a81671ae40598861044f0bdc113458183ae2bda113c6b901661c8c191887110a635e422d85f10be6188c29785030c3502ce35c80b3044e1602028c0510b3d089e35c80b30e420c2411340b385ee1af435c80b3001a1c7c42f885d08b614cc578850704020cc440940b385ee1af435c8103071a00341b386bb184e1a8c43a886b15ae14cc0d088730ce602ca081cdc702051afe1b584328d7b1ae406a86bd0dfe058c38a46bd8d72102420acd3f0d76105235cc32d0d5a1ae43a746bb88b6095235cc32d0d6f1ab435a85170612003235ac2f905de1d22225c44b18351326268828109911abe22d8cdc8aeb0ca42ba8af10a6a0bbc3e246ad865a1aae194864302991aa622d800c8b630ca415a832d095e190c2d846a589a21a92186c1b718350956186836704a91a962578bd28b2336a44b6850315b1040e34d8103001a14bc281830c8a1f34bc2878ac88a2b14545db44f58a5e2bc431085330a6a18c462b883285430acc15086f70181107e2408bf48773121c1dc4069883e01a218ccd7d09e9080618c82008167117405944e98a6a13a2205c40b0b211a861cb89bc82c7058c00d8bbf0a4205545e5469f86460c5438c469b86ce003234bc38d09422bda327c45906ca077a0f3c335018105c600c830702e1019603281e6885b10b46a244f385ee13ca06bc2f705f2193a028c05101ad1a5620e845d002d077e0ef86210a5e140c6c641df8bba077a15ec3b705791a3e095813e8adf0c84191856e8d132afc72846838a6614d43e0467f86460c5438346759bc200ca28bc2f91b09112e17c82ef0e9a116c3a3407d80fa112a212c4251a5214920efc5170a8d01963bb81df00c9035e08f80d70176090a2c6c8d1011e1ec223fc67508fd0a1e143858c8cf312045fa86788cfb12047304679890214941ad8c3687c311745e84287850e221414383e08ceb236c47a83b1120d19ce29e8bb08ce3218c44183b110dd19ae00684550bb119a626884fc8ccb30546ef43e185121e7214fc4d901760a7c14084e504ca0f8427e466391fa1cdc0c1887e8cc32f9c5cd465f8a6614d43c9465b89ae19ec2dfc4df0b7d196626087b10bb2)) (q (ReplayFast.packedGroup 6 0xc8c38d40b386420c543ca405186d233fc2ec845511fd008e00180230166014405a8d730212090c07a847b05ae0c6c432856d10c502ce011800301320404084800d06620dbc059824301e6045c42088d70a6a07fa08bc369022d03ce1b488ff108a115429a8112816700341988335000608ec0798369016503ce0ba80f2821304ac0ee84af1c02129a080c02300a2000c4518335066220dc1b780c10a6a01e404888eb0342234432d82431b59024625787f680730aac0ee84af064a06f410c4025804a1232011c00300a2024401186490169008e091809100720144001810900461924001886911ce228c475840708f60cc419a863311c602f441b8b3917ba1cc416c833f0201008e324886911ce228c3d888eb080e06dc0118aa682470774048803900a2000c6f582130212192443488e711461ec441b840705161702084cdbb11dd02e624384708123014400180b9012202d4084831b10ed042618d8c7910b103e6214850b0a1a30f424840b980a2000c0848123017221dc47f84e90662210205cc0b901f233fc69c4123800621a4475833109d220da084c1090072014400181dd0246065445b8deb108214d46bb82130cb1065605c85430bfa175c0a8c455001902e6285850d017208bc6b1412390d2239c4518407174a084c3d8411788aa044c52580258a1a00942ff41098006240c464805111de1154084811397b20b6421441098a6a0cc442440f58636220205ac31b10d1024618d8884807310440288375012209140f6800303ea06ec081849503ba2a0405a8deb0b2a0c4c68e80390636219201ccbd70b86184c1d584f1067600e205ac05106ea104400181f50376040c0ee812b1c0229745408499092a26ec04881ed05be18d431785df0b320034198811714ee06540e88589159a048c5a680f51c1602d46b18836820712c454940f98a8618d42fe85df14962f544754091800601441ba8411012207d40dd89bb152235dc2604091800602440ee800d06621e440844091882201441ba8003012207d40dd8a9281230cc43c88051000607d425881030165014619680511726024407c811300a2054423384db02162b8c001800d1a0612c46bd8513035e06b4034813b04420cc46bd81e306c2018c1f141ad82320e1c18081d704390546654815080a3044c07c81150232042c0488ae3035a02641c68c1700660d6429e8d6f0e2a20ec0ef80508377185c48185f51191047e60a811e835b13541d783550719054608a8119070e0e2418081ac8227044c07cc09101f207840a840f981f205440f3800315c6340c19886550a8617f42a481bb07c1079e04884d502a2149c5d8845d06b9078e681861b0aee33fc73f873911fe2204422816511ed078615584d90ab106ee0018ae31a06077424c8361092606bc0dd807706f20db41a684ac8377085c1428c2711be21d42a0890c812302440dd81130535077e0d785128377024407cc46700bd024657180030dfe003407c81090a4e05246bd809081f303e4089c099071a0e3c1c340b38166132a07cc0f902250526198814e82271bfc04883310c65042620884b10122187c4ea40f981f2138c29e805e81f30f8437f833103ba18cc30d85f30a8617f41b08623091a11e4084811300ee0de41a680f882270af40a4410986c2114c08480b30207110c2cb40918206044c0484151883a117434483e08227150c2fe810317c206dc3d683670f550426382879d0f6a1eb427387aa820735dc67f87b881f3077425640b584f22102059c6551aed0246462836711b9000e1968091172202cc34e8457012202cc34e800306621e443458650816702445c88003003200a40e380b71bde02cc0c880b50b861aa42e5838d08ba388c1b08381001a01b41d440b58006024412f80b481af0f1c28940ab836e144a048c32d000601346e382f7001a02ac1b480908157351418687988123024428285030a0e12342ff85fd0bc610b42a14099859a1602026c04d0536156c16681e115ed013620e845d15c6149c09580b3009a2dba048c52f0c4217e42ee8493091a144417b81b705b210c43cc4065811202141324003865a000a012c5e31ac5000e04880d700ca009404c80ab09b609d4048875f004a01943ac845b01321d742dc8203015619f4707800303c602f2001c75f0eb2116c04c875d0b72080c001844318d9000e3ac80990eba0da43af845b0256276454a83310e2a36e410184810cfa31b46e480031cf6051204cc75f0eb2035c293841d070a0c242ad840a812301940ee802509550196012810315c6024406b80ab03be040c57180910156028c3ae80d702ba00941228065077a0cf4173875919ee0da417c8cb080cb136c07c82e500ca090457b409182122e74121810302122e7426c81ed15c605740128245066a13bc060863706ea024404c8cb0821307b40818ae3004a091408483c30146371c10789d9128e0b9c03e892e817b028c05e846b02a2044c18c40bd89b62b8c05e80c08213040c012810904be1a645718dc708220dd4006809104aa2a4c20085948213040c57180251b8e10441ba8335001a024454a8443018201e4130409181220032081c0250206035c08481bb03bf136c19a84df098506ee081810909b606ec6f58adb00c906ee081810905361d743ac83690ebe115c38a81de8213035c05580b308ba0cf2081c1090032) (q (ReplayFast.packedGroup 6 0x1a603484408427000c722420980061d420e8c1d10407000c0fd41f1866a135c10a41e788360a3a0f1c0030fe20bbc47340bd817a1df2083c30f1bbd032e127807c80af041c02b40938196158404941e18abe010a0efc9530a7d0776001809b0e9d076e16381b7184a08942fb859906050746001809a838f000c5fc40e381c6000c40586ed05da05343c041b382e60c5a0d8c0031a5506b60018408834f1c4c08787f88307043c2874175800633520b4c00307dd059600182a08293203c04d88068267065c2b1412b9b661dfc0d887b6823f047c08dc0030235047e17c80030a3d046e20287ea822f0bb43f7410980061d12081cb67158613f207ec0030fb503d6042808b07d1038e001857081af309c691854306c206bc30383e6801f2f2c290800e81a7035c069873481af10745e140d388ce321c08588fd0a4e0c8c06986010b4e035c56287b481af06dc00182dd058a200a069c41d03b60d8447e80d3176e1ed2069c41d0dc2076c1b088fd0772317448040bd85da200a055cae3190e2ee204cc3d507ad02460aa823c807302ec209401b805a006c0e34003865a00e400186a705ee1ba2026c56b09c900e601c80030122000c01c832d081900fe0cf811e80730c740268003007e026401c887919be0fc422d8af30c5217cc05580d6809b02f400188fd0132000c45f803f0486236c0ae804d1b2e23d205ec00311fa1cdc196887f0306340c0558003117e236c1ff810881570264121803e8133026409580ab0006104405e8ae306ea0cb46808cdf034e218407a80e306ca193c08187f30b0502f604c80ab00060cb46808cdf034e352407e886108b61644198886d0c62155432b4099807e02f404c855b0156000c322803f065a03d46a4821310da21e420d852901a502ae19680ab000621fc18d812b07ee23f446d8403007e091416f88bf0822045c026842719ae18fc1ba89bb14ba2f646258bb315d9045e001887f0636060c084c8f50a6611d2055c03f015602f61988335017902ae001832d0132156c07a83f70e6e043c43f88fd0e6e060c45f8645080e11dc2f785dd085e143405540fd86460c6c39140f599da23a2071c43f08062232069c10f0a9502ae39b8a6f10fd019e0718e12807f003401f80ab00cd00fe01f80670006024619680d2807f019c01f8003065a3404048833110f214a4033845b0a5e18a42f98621000600fc1968d011b4e03d4279854681eb0cd4001865b01af35e443040d385f21d82033c00311fa019c00182f5065a21fa033c0030efe00fc00187b711ea242419080670c8a149c04c83310ab604240a4847e80cf000c3db83350a660c8403388e90836034c39b80c1060e01e4099868e81a7106c29984ce80cf000c3db832d0a660c84571800310fe1cdc5c981831a5a236a01fc03f05f2000c47e803f0006101c0f684eb096e07043db81b105120c844c18bdc807f00fc03380ab865a000c66f4067807e000c47e403f807e0cb42d68067066202ac29a82f70ea902ae22d827280cf00fc001877e809b1cdc57188e8807f0cb401f845b0006369c198833502560264026823b015607745558e010586034c27980670f3621ec5c0881481a7165c5fa8c37071e0eea055c0030662116c43c852909e900fe1968407007d019e20380f517b900fe6b9800310fe1edc14583310b82210a011c34d08a1000e0018023007e197417a832d0d6500fe0338023065a00fc001833101560a4c164840b1a2e035c17a80fd01a61d5a06bcd17103a21a4069c535022d02ae011832d007e019c05582030a62000c681833509b20bc469181d1035e149c20e8c9f04c502ae19a833105e205d408d4067866200fc19a832d0046034c00180671b6635cc06b820309a206ac1d6830701822b8c09586331aee186c59c80ab06c217a4288810b08be04fc471844b1ab9035e0118003184a17dc2cc80d705ea1d5c079c2c71bc9035e3b2881d036608942fb859916f1034e198803f00460cb40018db31ae6348c10183fd0c6606b2033c74305ea1e7201fc331065a008c3af80d702d2000c0ef8d171a2a019c691820309aa00fc17a881d10d214d42898b391592042c23d836106d622042058e5d0462034a01fcd17183217bc3bc87570a6a144c564816508560d841b58181007e102a033c1b500ce14d43ab40679a2e34540d781b50ef20594079806706d6102a0efcae301ad05963bc8757062a0bfc29b80f30c26169c1b0836b0eea07c42418be481af0cb406b83310046000c0b281d180461d7c0018d03035a150c31a81b50bfa177c0e840d780460cb43af83310006008c2b48d0301ae059629a875705ea207206bc165036a035a0b2c02300061d943ab877b0a6e15e40b282d901af117406b41d7836a144a0e8c77903461dba0d6c5131ce203f417a810f0df506561918d74830b043c3bc41718f62043c38241698006008c0e08db3065a0aec14384b714e9035e06b8ac8824706040b4411786d603ca080c36918b2170c6d083aa81eb0cfc5e74091895e0cd41b780c109fe0394048405196ee0de421e4023865a0144011800306361aca028c023000603d412f86930a6a00ac3648391071a014436a40f583ba03d425784aa81eb1b8404580890dea1b2461b86f1030a348c14281af02e2390a030c1b700c103ce564863505b217ec2ef85d280470cb401140b5862a) (ReplayFast.packedGroup 6 0x2cc2077c45b08aa238a076c45b03c5039e293819f057e0c9c21e40b183620b24190862f0b3202c419488ed064203cc41b40b18162000c3fc40b1865202c436a831701760b24190824505be0bb43bc88e9036e311c0718275155e04ca058c329035e20dc1908535058e2e0447682450c760cbc240863914fa02c2070c16b15c9017628c8e9080a3014402e40db80a2325a069c0510c5502fe72e85390cf101ae0f680fd05da038406981ed01b614cc0f680030212202408d81b500d6052405f87f915c61c4c19180e7078e2b22035c003101214cc035871315c6062c3fc8bc106d235dc3c7406b800620240da853302ba0c8c076810b034e01ac5e840ed864614cc00181d71011039e08480030a262022070c1ed05da036c08f82f901c2114c0698003096e202422e87f90836366c121880d05421fba070c1ed021203846ff800305da1e3c190811b1012114c069853308ba17643fc40e1801a07b4084807905da07b40848003017a07b40848003101202fc22e87f881b7000c13c880281a70bb400182f90ffd02fe2038455020100961b4850b004902e605c824b049e266205cc975049225da055c1090ea5029e10484dd0f05025e3bd800305da1ffa041c0030f8e0bb43ab407f8006045a03cc261041101c60ee805786d206c2028c05705ee014202bc0570006014404d82ef0d01015e028800305de19b2028c05100ae0bac358406597960b4c0d240578db601fc04184630bd616bc65083290d2101460018684807f070c12d8be68067095c001809b004200cc006845b0006026c1b482930c82326a019cae30361005e0198127002d00ce293841d002e00fc01180330afe015c001825308ba014407b825305aa02fc05c852480a3117402b85270006005c0118253083a0142019c0570a4e000c00b802304a613544888bb1090215fc019845d0ab62b5c212403f8006008c00b852704a600fc488857f0d2900fe00180170046149c129806518c2015c26a841d08ba172c1f0803f01ee0b52032c4890c861a5202bc01d0032156c00b80030046149c013829f0e2a015c14281290c6606ec1674057803a034c00e801901b5009e293801709aa14fc2bf8057062e0ab4013809701b5009e2938003002e008c12980170a4e135429f80570afe009c019405780320aba011c0170c9a005c11b84d50385005e00b800315c603541948056802f2b8c0018065065230840328329002e008c15480fc802f019400b80238666030200bc0a70046005c03880790a7a1364161805f025e03b203cc0a700ca02ac06d801700e2149c01182690a7e071421b8079174d01c622e8065015610ec0538017001a036c0118d7b0652340c001841d07c210e4097853d01da09a41fd8411038a138c0718071035a08c46294017814e019405580db08ba10ec20e8451165e107422e80650156029c2938439002e393c185828e80e323f433184748047019419483b70182039c05380650156036c22e832915ca149c070800d004e00cc011853d1c9e09a4120829706ae01c2011c45d083a017c21c812d0045036e22e841d003e12fc34a853d19c1029e032832900ca021405580d3004e029a069c085003e015434a402788ba00bc0138694814f021422e8065015610ec05380df022200346818d7b057a000c01980d3069a0e3c30c80e3039a12d410b81af188e33a2069c45d00ca023404280ab057a10ec6bd8d03014e037c06980db001a10740388451086e2e9a069c41d0a4e286c21c81bb06c2312c0d640ab88ba107400e803105a203fc028406588ba10742938655016a015c055811500ca00740cf803f16c2119c5c380d3050a00345ef820280cb000c22e811500ca021420e8527057a10ec08c83e1002e03bc0ea86148233021422e843b057a149c717805507060e1c33a4115883a149c332406588ba02ac001852704ce099403283e1190e0ba2055c4db05e9019608a811908ba000c20e8527033e2b0c032800d038a0aac108841102ae186202bc45d0006107429385670cca0bd429f80ab04ce393c15382ff022a015a17fc52707c20ba602d8156815711742b382f505d20ab428080ab07c10bd6001841d0a4e14f425f815708710ba62b3841d0a4e0134131801108910b9e26c82f104d10b5e57d8268859f2f7410142cd855603f2157c029059904a60108174817f04a46838033060a003c3214069855e0a9c25b4063990a02fc27b806280cb107423384db00d2167c60f895700c90b3604280890a7a393c61685cc859314cc47140fb86421212040c37506f6015404040a5814a2d8405340f781ee11c407d42c387ba1042013c0271c610afe02d8b6e827f184409f41838646060a016c78d01361e3a013c02d004e10ec5ac42bd810a10ec06c42bb880e316462a42a58006355a150c67b036502e624080b883bb000c690410983ba042214dc00309510a4e0018350851f108c316428b8006370a144c0031a3d08261048784850f000c69f42798006145a12bc003013634fa129c25704a509d62408c37083e39741ad83bb0a7232e2130c00305da203a12ac84100060bbc3e14037806e00f45234215842a1e3a113c3c3044d090e0da8d98845f000c1178782847b043c2c6423b86ca0032118c0d50ce20d4420483b119cd045e08b8774845f0bb4406421d854a03f210cc2eb0006203210ac1b71011)))) (q (q (ReplayFast.packedGroup 6 0xc41a7863907d2001412e8e7b133e253c5918b0f1709010e01a803b03da00dc29383a10736010c4c5898d06ea336c23083c3127225cc4cb827109da148a021c39b074a0e8401a803b03da01e401485270082031c2588495008626f400189c109da080c0b48b1f068a008409c8ce31295010e29d85270a720dd45ac8cf700b61184018834f0c720fa4002825d093a26744a68b23161e2c6a020c03b006e029a01ac03b03da00dc03c80290a4e26ac49189891b2600d42a78b17001a0e841cd89a5134e26c423084b112ee26cc716403580ea00a401a89a50a4e0e6c4d3834d19b61844307403b8052054c0358043008200dc03c803b0266043425b89d2821b00a46c98539038210840c98245092a043407e833900ea153c2ab8b170b3a3a14148826d130d043625b80c6808701e40148157033a071402d80431356248c4d283a10019010e0218037026607dc086404382ae06fc03c819d038a016c0e0824504120574021892b09da24c2021c5390a760fb4293804302ce26e2021c4ed138200d42a8855d008625220aec0291356248c49e89a503c200d20abc0290076054e25b89b0807700ec099c4b7125d00ee01b803b021b12dc4ca403b808200dc0808209026600ec24a80791d0e2c5c2a78ac102ae12dc4e9810d006a361a099c07912fa13b44c24101820204cc48e81f712e504ce0fe81ee820300a4491897703e62622020c03700f200a4259892f1362274c4ca81f7041213b44ee4037805214e401b804109661ddc049898104c6049a049c0290a72066c08040418052010401b84b1044102060148345163e356a020c0030336073401bc0790052149c29c813302a600dc020892f12561284103892712620034134891d072613b4492820316b2015416c8b1f1be5010601b824502a604cc03c80290a4e14e402084a1040e003413481650126275c4e1827107f20e5c1ce85bd13722d5419c833b06ea02041bb854f03620f0c1a389cb0b6a35841d940938736272413884ed0b7a0ce41014041805201e46c98037048a054c09989d313ba07b428c827109da129414a815d0b3626042a980c700e900de0a981d903da04cc03c853b0a4e14e40b580410942274c4ee83f309da05744c080c71c3e332c1938037137e251c1f681df02d20f2c04981d10479057627682710a4e05741d089bf06ea336c1e18523128d057601d84ed04e231fc0db8168808301e40b5815302660574103800d02ca01044e4839b13ad0596433897c8083003428c85270a7205944e183f9072e26e45aa83750a9e15441e185b50aba01044a18377098e272c56e834b076a12ec4cf416b82a604cc03c892f1256081c498891d02cb13b40b481d11b5d055e03c84b70b75054e0ab813300f212844e9815313b905762dd800c82af14646d8415389da04fe0358208826701e401489b11356248c25089a70736003205cc029017224f449b8247127504a607482fc821b2604014853904d2049a062c283123d01e65b4800d0052149c1a2820303ba01e40d840a78052085a02cc53b0a7200340538e6900b200540ef40698052033c062893c809301a449280491239040621081c081f3016c01485270a7207041de81c506fa0f7c16b40af805217b2053c3a3137d01a601e803b12f1019e293803303e900a605380af032e00a4035810905361dfc006836900d224bc03389be80d3029c14d806b02121dfc00683690a4e01a43a1812b0642377407c402982020a6c006806b02121dfc1b480030a4e04a41c08029015a02f46ee84350bc217f42e28bb7074e1d0c2038da5041100a60148129071e040414d800d00d604243bf836904fa029c1a1806d015e149c075810d172a04fc4df4129820200a428c8129021a1292094c1010536003403581090efe0da4053806d015a16ec034874302560c8428a410184fa02bc05382b3018102be0018e62814f00a429c800301fa029c257810109c5029e142800d0a4e077410181b105760a1a03ccc79050d00a601484b100520a14293807903ba080c0d882870576003203cc02900d6000c01980e3050a146429c8329025201e4055875712260b1418a81770c5e029c2cc80ae8253065c28c851d0a4e14e4044808b1bd2133448989a3139a277425d86eb0de21b4434686d7092e1b92014cda500520ad40e084b51302049e084812a820314645bf80d51b4a255c7218980805300a428e80fd056e0bcc5fc409f923e249c24d89308053061c04f820b000609ec29c81eb0052044204fc27b000607a2012c36908aa0094089408789a20cdc13e84c9050219a428c8b9b020200e2032ccef06621c52007c23709aa027c13381bd010e003c0458064810f08dc26a809f04ce06f40438126813f021404f8065024f054c0d2411785e2045a076c45901d9045e26c8dbd018100ce08b803302e9047e05987870329046e19480fc8233063c1464117822e0454084411786520cb404d86310d3e045c08c408199ee020208bc11b022e37fa08dc00301360034357811b0006026c38185748237045c001809b06521a7c08d809b1bfe18c408cc1190019046e001809b065218c4006811b0b62042208dc7030231045e08b811b095e042208dc0030136003419486310d3e04663578af10a560a241398800822f1ab425a411582ca2c7a088c2cb09f5040604c84fc81ff13dc0f840f78562) (q (ReplayFast.packedGroup 6 0x543d9800511ea1ccc32688f90652018441e4021836e1ccc4698367011e183200dc027000b005447a88e3000a003401288f08013002447d802111e500260028009002a1ccc3ff88f511c60b1408788f100361ecc00680ef06d21b7c10280970bca06bc008857902460e2a00dc10f036e0b742d185a50bfa178c0d1800c8013002400ac0211959002647a80270ffe1ccc04b88f10f6606dc006800911f211f45c988d306ce0ffc2488c4f0e750026006832f056a23c43d981b7058a134419486a5035619a4319883d01c60eb455d847b0a5a34c41158b3b11a6042c20c400586461ccc00182ef0e1d00060068005000200a42938539006213f400a8009009e2c8400d89c70732274a00ac031001a00140008029073e010c1a28137002a253a018c0050a4e0a2c00080e50006398c18b401d8066038a004c005000200a42938015051629ac4a540058002002409a80290a72001427d800109fa00240978b6712a225fa002c009000200a400e800d003600140988135068a010c4de401d8012093400040098012276400e800d0012257c01489af13b6000428e84b7003612c41068aab000a264c4de82e1008602bc0a484ed13a10076006800913b600a44d7827112be000429c84eb09f613f408180e512fe00740f6820d132629fc03b85870b3615144a28045137a010c19c81cb0101002600080290a72002427d8b6b005214e4000853b13ba25844d889d304e20fcc09e813b12e2077c07880da8013110c00080290a7614742938539001a006c27584fd0206039409d8e15003a04f40f6820d00ee2f1c2578af700620dec01b83d902f200240218978806f0034293837b003612bc000820d0a7214ec32981030a32131c06a803700c61e1c0e48043121500de29c853b07d600a427e800101ca029401ac281018100c600080290a7213f41fd800d00da146428d8ca901aa038c018835f06c20eac2e185f914960772018cca9005e00c4014853b0a3a14e41ec826902f235ec04880d101721ed4382831f0f39002600680350012010c49f40358052010c4d240098052002413889b3132d002629183c3044e002200ec00d0002012c03d8e13003a14e40148269000601ac084829b0ea61dfc09582130241006e00084b7041a0172004c0010a4e0034021837501b224fc0048969027a04dc03740098052269400080fd00ee149c19f8e710e4a252c0af8cd112c5001600085271cd50006000800d0012114c1ce801b028a0004006800908a6149c28d839d0036114402c80ed000a01ac14581471bba062c24e8cc880370054293844f00362532004c0010a4e002448c8015122e006e01a828a801300dc08e800108a6051c001853b0a4e14e45658d830ca615cc17080c4800300340148001125a110c4938009124a0e4c1a4892b088a0f0448c806b00860d1409c82e30252245c1418921008e03c448f809f03310026000892d0012111448c40098a4e0dd401480050a72006c0008009007607b42938375078624b422189270052248c00284eb0a3214e448a80c909fa24c41e9827107f2131c291891d068233dc31c891b0062041c132403b896a24ba004c03b00d6002201dc52706ea00a4002853900370f7c27e40098a4e14e429d83750ca60f0c0008005001233dc27183bc801324540148923000a13ac48e852304e224c2000c0290a4e00040048443135e26f41ba8cdb069a2afc1e1894519ee01c4065897e80130034002853b0a4e14e403386530366010a000c00d000a13ac014800100120e8401e83971386269c565896b139209c40ac4009801a149c1ba800509d600a401d89a51596104c4b480df138224fc138864a80030034000800900520e5c4d38005139209c4275806b00520e5c4d3803d00b60ce40214009801a01d429385390a76194c0028029007626944da840f019e2704222827107f225641a08963018200240f681fd03ee25e44c5827f012500264ac8029134a00144e08271078613ac004804912f2016c0698523067225a4070893e801300a44d28005138209c4067840f09d6149c00d893f00a6002412280a3052a33442cd894b0aa6329a004c053001231a40b6401b8786147403e824500360bcc0ad4001878600a42938001134e00dc1ef894100a201f4122824f045a25ea028c029134e07b40fe80f912f5000601b8539000a00a427d83df00d20f4c002840f0a4e14e429d865316b200341cd8079088a146428e81b305e60304141815b04d612b46df80a7096a2b9473d83f503da000430780510a9e05f40bd85b7181d029e01489a9139e256c4b2827107f20d0203cc9d113b200144ed840f0a3a00cc0d980ff05e61f6c0a184af1326126c0714075882a0e8c1ce89b480e307f408084a1130101be4de80151295016e06782988087149c0384041873a003201dc9b513720e6c4924037800a00a44944035805204b41a24005801a00ec01b8029042e149c0208035124a2d641ba80790a7614e467b805b00620d3c31c83e9000a3a0c0568916806b01e4020892b006a00a4293893109da000c1018169163e0da401088ee808300d401d81ed006e01e4021898f04de01044dc8e89072e27444e189d3096212544dc803d0052364c037854f162e074c170844712b9010603c80370086263c0148d93007607b429d85270a720dd45ac89d3096212540208cf700b6) (ReplayFast.packedGroup 6 0xeb40548ae30069010e00e8045001603ec01fc533000900e620e84bf198d002e01b800f15c6001400580990f0e1344039804500fa0dac03d84c115cd00de002800f007a003c2d080350a6600dc001862f003a011423d8038807b0ca40634039808a00746238d5501c500de2d0800f0f0e0ca45d880c7075a00140548035883602c403e400f80122b8c194800f0002001402281ad0a620ec401a809f014606c420d836b0c1218f42e885fb0bbe323416d86be806b0a1c1d88203063614c434d863c801f0124007811a805b05446b040238c92011200dc0e50121006634d8044802b1a6c6264013800602f2006c2eb05490006011801300020f2400a8019003a006c19c80c70662011400681b1000a00ae29981fe803700040168023002a0f2404b81b1005601e402281b7000a0a2c6cc400d85d6026a000c00d008a006400e80050a6600ac01686ff034206b400d8019096a00d400180010666135c2df4035805a000c337402d80060ca4000402b8006004c000401b8036008e00180008037006c194811b066219bc1b784fe8037000c015802300322a8c01a81cd05a21e1c00c801b062100ae26c8b9d0221008e1998023065208a401584d9057213ea00dc1551552041400d402b858200ac024802d01d6011469181af0436049a016c02309be104a015cb8900470ca412f866e8037122c00d4001805a008c0248037004601240158001065e196a000c023009200ac268800109fa0a8c19b4001804601240008660805b008c02480cd010d008e0068039007a00b403d8045003200745c98099004634c201ec02d008a00ac01f8019003a06dc6ca800d17c217fc2ea803d04aa01741e88b9300e900b6021803f005600b400c801d1b2a003402281b717c217dc2cc80f300d203dc02e4043807200fc015807d008a365400684c101a6182a01fc03300723754023403d808a06dc6d582c70b56079201cc00d008a033401680171b7206c201ac01915462ea424481cc806701b417580a4805700ac0748126805b035406680b2805701ac0228019003a11ec24785fd197a016a00cc033003200d4196800d0072011401581c1024e010c0258005077e11f461285f70bfe180c2ea807f06ce0ec43438d9d14e60f3c12480db05da00b2015c039006a39940154039819a00d60198035002605fc0198019006a136427d84fd0826037c05b8013095e01140258039035e0b9a01cc0d51a4500d600c80350cf60b0401c84ff095e03240228d23009500e601a80b70066104a01ac0fd0057006425784ff00662b2c0158221043e066c1938dd6805700e45c4401980320dbc10e4019801a00cc00c802b011602dc33d8413000a02bc02480c5008a0de41ff8a8c8067135c01a84e30cf600cc155804900ee351c022403581fa05cc14640338066135c27e84fb081e12bc17e80451c920124298847d04ca03b40938b388067135c04284e3006613f426f832f01f900ce042827d01ba0302012c1b70131008e1d880048027008c00980cd09b200941668262804b009400980cd035e0ccc198803500922e740668117006500d626c803e806701140d680651a8606c2012c009008a00340028013019a00940248e49003a11ec02b8035014206bc24885ff0bc6368c0198df0806b03340d8402589720092009c013055603a2012c005019a0124298856700ca18d42ef8287008a368c0d84013804a0c3c009844d046e0a0404484d9006a00f40604013846e0124022847d001a088c06684d9000a06b4343836701f2181404685fb002503e623e83b10d0e0d9c1bf40e9819a03f2012c02501d20aac08d40e9804a03340e3402589b2009427e40358092011423e80cd00ca14c459c4025819a03a40c886f909b2009401a826481ef0da40c1409d813a0c5a009c01304d103c6175806c806700cc73c40478066011a022c033008903be01987fe816300cc05840ed8066047a041c033010501fe019807e81cb00cc0c240e38066085205ec0330179038601981a681b700cc6ed40d58066345a059c0330165034e019817081a300cc0ca40b5806602d2067c033037501ce0198072819700cc73840c98066390a063c0331ae5031601986cc817300cc32340af80661b82056c0330da9029e01986f4814b00cc40e40a3806621da04fc0331109026e01987ee813300cc3d640978066218a049c03311ad024601986fa811f00cc39a408180661c1203ec0330f6101ee01987b480f300cc3ce40778066199a03ac033106101c6019879480df00cc424406d80661f1a034c033106d019e019869280c700cc3c7406180661c9202ec0330e35016e019875680b300cc3ba405380661d0a028c0330ef10126019804b0092220c378814c809700cc117404980660862023c0030fe901160ee800310120bb43bf86e90299010e1508329006d00f60d780f6807711745d14007800e0012000c001013100de000814e806300041b14029800206e2013c00104ed0096000816e8043000460a401b80021492004c001041d0016002800305260bbc04d87fc800b0014004829308da025a004c00906520a4a004c8f50f660c8400488d30c6618d42fd800d06ce2eda00ac001171900260048001000a11ac00a8ac50f65005647a883d062a1b740028003052606340ed88f88013000413b80058526000c006801511ea002400d87b30042))) (q (ReplayFast.packedGroup 5 0x11f429a801f01ae003a008c00300d6006c01e4007817202b40038066801f000400780a7002a053409f400f802e01ac010800f015a0094028400f8022003c18a8012804b053400a4021802a03140a68058802b005c00782fb01aa004401d81ad0362004e29a8151188100461438013001e04640088115011e01ec29a8001008a024c06780148033367c022400f801e00840128019000601b417581150149006601f800f000201bc038825500ea017400c8464801f00b40078075005e035402480450d36309a017c00f010600ae033814c801f0ca400b8005035a003c1438065005606c2016c0050a6600e426a803706520194707801d0a8617f40228d33008200bc016805880830ca401dc001040500be00e847b00ca150c1438403005d00e601c81190022020a01cc0a5000603c2016c0451c1e007423d832900ca0cc40f68001040606b41438403005e150c01c82850a82184c0168c18807308dc26a84b9048a13940268353012a02ec0618565194a26b44c889a10b1e25ba017c5fd0a92123c2c284f0804b046c041402180160ca40238329001a005c05880050a6600d414584ce802f005c010841d08ba039a010c02507f6000401080ce804b00e457180250b960f7c1e983dd1726172c1b0846700be011460f855b0076099c0178233009202d4613403b88ce307c2ad85cb06c2017c0228031184e01241d784cd0352318201cc02500021042017c4db0b9a08d41d7826707b61332012c0250043119c2e58361083a011400b8031184e012426980f50ab6008420f80050b160072012c02f15c600e41f0803b021614f40028533002e0344022861b0baa009434d83cd184e01041d68bb1009100960128512807300e400b8030807300e41b08045184e01247188b73000600142998cff003a187419482d480730d84571801700720012020c001096100e6032804504b217ec5db8046805f29e4022804f007200bc53c80450d362a4c1a6801715c6117454f8a9b0082287c06c8a49008a10740db80810086294409784508073117401c8a79008a012c549869b009f005c012404b95c62a7c21b8e3106f229440278055143e29240208a9b0086023c02b81810095015e227814080972754533847502320192021c16102aa299201ec2dd00d60b140554031807a02ca016c1af02c500360068060804f11ac0d68287003e0014013802b847600b2013c4690361007e06a800b806e001400787870a7a00c400f80270652011400580c715c602c41dd802b003a30dc17e830f03120492015c533005600946234031809637a40078787008602fc11c803080970ca40078787018e010c1858c37000a) (q (ReplayFast.packedGroup 3 0x375408a80528007002c12a800f001600240348029107600c43358044800300fc00981b10002000c175800d01c203bc299823f0bbe008c6f840138002019430d85e3019606c400980230865004e0d8841b00090006001800b000207ec0d880330a6a007c00980450c9221940894013803e00cc29a85430b26005400d801305d6018c112802104a1004e009804480430914071401b803e14d429b85a70a86164c007802700920bac00d82230a9a052c01080e3003e14d430d85e30c5e179c007828b03cd00860e78251021607e4031401b801e134c29a801f1cba007400d8c470089006e0d782e501c5005617580ee8027) (ReplayFast.packedGroup 2 0x2e001c0008003000a00aa003c0030106001619480008007000c18a85350a6e169c17d8001001e001426d8007029a0a7400881af013a09a2002c0050a6a000c18a862f0b32179c2a185fd006a117c10083ad01020b1c5bc8b810446012461b80190039000e000800f00520024024800300d6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21444 : (runProg 6 (evenMask 217) (s21444,get4 s21444 0) p21444).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6475 := (m.poolC false [20, 39] [60] 0 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  intro h26 h28 h46 h52 h54 h64 h76 h90 h94 h100 h107 h114 h119 h124 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u111 := (R (R u127 (R (R (R Z3258 u119 119) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3259 u119 119) u123 123) u125 125) 127) u128 128)
  have u79 := (R u111 (R u95 (R u71 Z751 71) 95) 111)
  have u31 := (R u95 Z1553 95)
  have u47 := (R u111 Z2401 111)
  have u112 := (R u127 (R u111 (R u107 Z2433 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2439 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2444 107) 111) 127)
  have good : Claims4 f s21444 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5488 u112 112) u114 114),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u28 Z987 28),Z6813,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2042,Z3783⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5645 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u95 (R u71 Z1169 71) 95),Z7607,(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,(R u121 Z2544 121),(R Z4347 u114 114)⟩,⟨⟨(R u65 Z427 65),(R (R Z5848 u112 112) u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1464,(R Z2930 u128 128),(R Z4925 u100 100)⟩,⟨⟨Z758,(R Z6394 u52 52),Z758,Z758⟩,Z1765,Z3489,(R Z5185 u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z5522 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1022 u92 92),(R Z6879 u52 52),(R Z1022 u92 92),(R Z1022 u92 92)⟩,(R u121 Z2119 121),Z3859⟩,⟨⟨Z292,(R Z5669 u100 100),Z292,Z292⟩,Z1213,Z2649,(R Z4442 u112 112)⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z5982,(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,(R u62 (R u26 Z1518 26) 62),(R u121 Z2962 121),(R Z4984 u112 112)⟩,⟨⟨(R u65 Z847 65),Z6475,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1831,Z3566,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5570 u112 112) u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1074,(R Z6980 u52 52),Z1074,Z1074⟩,Z2188,Z4062⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),(R Z5698 u100 100),(R (R (R u71 Z333 71) u79 79) u103 103),(R (R (R u71 Z333 71) u79 79) u103 103)⟩,Z1234,(R Z2744 u54 54),(R Z4494 u100 100)⟩,⟨⟨(R u76 Z594 76),Z6074,(R u76 Z594 76),(R u76 Z594 76)⟩,(R (R Z1630 u31 31) u64 64),Z3318,Z5063⟩,⟨⟨(R (R Z912 u90 90) u114 114),(R Z6626 u119 119),(R (R Z912 u90 90) u114 114),(R (R Z912 u90 90) u114 114)⟩,(R (R Z1923 u103 103) u109 109),Z3651,(R Z5423 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5602 u114 114),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1123 u94 94),(R Z7306 u119 119),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R Z2318 u46 46) u47 47),Z4196⟩,⟨⟨(R u71 Z365 71),(R Z5750 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,(R u28 Z1349 28),Z2829,(R (R Z4668 u112 112) u124 124)⟩,⟨⟨Z657,(R Z6226 u52 52),Z657,Z657⟩,Z1712,Z3380,(R Z5121 u114 114)⟩,⟨⟨Z958,Z6718,Z958,Z958⟩,Z1965,Z3712,(R (R Z5446 u100 100) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5497 u114 114) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1002,(R Z6837 u52 52),Z1002,Z1002⟩,Z2052,Z3818⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5655 u100 100) u109 109),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1195,Z7799,Z1195,Z1195⟩,(R u121 Z2551 121),Z4370⟩,⟨⟨Z436,(R (R Z5860 u114 114) u124 124),Z436,Z436⟩,Z1472,(R u57 Z2941 57),Z4953⟩,⟨⟨(R u76 Z795 76),Z6406,(R u76 Z795 76),(R u76 Z795 76)⟩,(R Z1789 u43 43),Z3503,Z5212⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5527 u100 100),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1041,Z6887,Z1041,Z1041⟩,Z2145,Z3863⟩,⟨⟨Z296,(R (R Z5682 u100 100) u109 109),Z296,Z296⟩,Z1220,(R Z2663 u123 123),Z4450⟩,⟨⟨(R u107 (R u76 Z523 76) 107),Z6006,(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,(R u127 (R u95 Z1583 95) 127),(R u57 Z3020 57),(R Z4992 u100 100)⟩,⟨⟨(R u65 Z854 65),Z6510,(R u65 Z854 65),(R u65 Z854 65)⟩,(R Z1842 u52 52),Z3589,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5584 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R Z7029 u52 52),Z1079,Z1079⟩,(R u111 (R u107 Z2226 107) 111),Z4130⟩,⟨⟨(R u7 Z337 7),(R (R Z5705 u100 100) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,(R u57 Z1248 57),(R (R Z2767 u119 119) u125 125),(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R (R u76 Z598 76) u92 92),(R Z6098 u119 119),(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,(R u1 Z1663 1),Z3335,Z5091⟩,⟨⟨(R (R Z916 u90 90) u114 114),(R Z6650 u119 119),(R (R Z916 u90 90) u114 114),(R (R Z916 u90 90) u114 114)⟩,Z1931,Z3661,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5615 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u94 94),Z7490,(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u126 Z2393 126),Z4316⟩,⟨⟨(R u71 Z369 71),(R (R Z5777 u114 114) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,(R (R Z1391 u92 92) u123 123),(R Z2851 u63 63),(R (R Z4688 u114 114) u124 124)⟩,⟨⟨(R Z678 u46 46),Z6318,(R Z678 u46 46),(R Z678 u46 46)⟩,Z1726,Z3386,(R Z5128 u100 100)⟩,⟨⟨Z968,Z6735,Z968,Z968⟩,Z1974,Z3739,(R Z5450 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5509 u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1009,Z6859,Z1009,Z1009⟩,(R (R (R Z2077 u100 100) u103 103) u112 112),Z3825⟩,⟨⟨Z268,(R Z5659 u100 100),Z268,Z268⟩,⟨Z1203,Z7808,Z1203,Z1203⟩,(R (R Z2585 u54 54) u58 58),(R Z4415 u124 124)⟩,⟨⟨(R u26 Z460 26),Z5935,(R u26 Z460 26),(R u26 Z460 26)⟩,(R (R Z1498 u94 94) u125 125),(R u57 Z2945 57),(R Z4959 u112 112)⟩,⟨⟨(R (R Z808 u79 79) u112 112),Z6431,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,(R (R Z1814 u100 100) u103 103),Z3519,Z5222⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5540 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1053,Z6893,Z1053,Z1053⟩,(R Z2160 u58 58),Z3874⟩,⟨⟨(R u7 Z314 7),(R (R Z5688 u100 100) u112 112),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1224,(R (R (R Z2713 u100 100) u114 114) u124 124),(R Z4463 u124 124)⟩,⟨⟨(R u76 Z577 76),(R Z6026 u119 119),(R u76 Z577 76),(R u76 Z577 76)⟩,(R u127 (R u95 Z1592 95) 127),(R u62 (R u57 Z3129 57) 62),(R Z5019 u124 124)⟩,⟨⟨(R u26 Z875 26),(R Z6526 u52 52),(R u26 Z875 26),(R u26 Z875 26)⟩,Z1879,Z3613,(R Z5275 u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5591 u100 100) u112 112),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1098 u54 54),(R Z7165 u52 52),(R Z1098 u54 54),(R Z1098 u54 54)⟩,(R (R u107 Z2239 107) u123 123),Z4150⟩,⟨⟨(R u7 Z341 7),(R Z5715 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,(R u121 Z1279 121),(R u126 Z2800 126),Z4576⟩,⟨⟨Z618,Z6154,Z618,Z618⟩,(R u65 Z1694 65),Z3352,Z5099⟩,⟨⟨Z941,Z6674,Z941,Z941⟩,(R (R Z1950 u46 46) u54 54),Z3674,(R Z5436 u112 112)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5632 u112 112) u114 114),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u7 Z1139 7),(R Z7510 u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),(R Z4322 u100 100)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5821 u109 109) u112 112) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u28 Z1401 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4716 u124 124)⟩,⟨⟨(R Z699 u94 94),(R Z6342 u52 52),(R Z699 u94 94),(R Z699 u94 94)⟩,Z1743,Z3427,Z5138⟩,⟨⟨(R u28 Z972 28),Z6750,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u7 Z1984 7),Z3760,(R Z5466 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5517,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1018 u92 92),(R Z6867 u52 52),(R Z1018 u92 92),(R Z1018 u92 92)⟩,Z2083,Z3830⟩,⟨⟨Z287,(R (R Z5665 u100 100) u112 112),Z287,Z287⟩,⟨Z1207,Z7823,Z1207,Z1207⟩,Z2630,Z4428⟩,⟨⟨(R u76 Z481 76),Z5962,(R u76 Z481 76),(R u76 Z481 76)⟩,(R u62 Z1510 62),(R u121 Z2951 121),(R Z4973 u114 114)⟩,⟨⟨(R u1 Z823 1),Z6450,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1823,Z3546,Z5237⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5560 u109 109) u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1067,Z6897,Z1067,Z1067⟩,Z2183,Z3878⟩,⟨⟨(R u71 Z319 71),(R (R Z5693 u100 100) u114 114),(R u71 Z319 71),(R u71 Z319 71)⟩,Z1228,Z2719,(R Z4475 u100 100)⟩,⟨⟨(R u76 Z585 76),Z6050,(R u76 Z585 76),(R u76 Z585 76)⟩,Z1606,(R u126 Z3204 126),(R Z5049 u124 124)⟩,⟨⟨Z887,Z6610,Z887,Z887⟩,Z1903,Z3644,(R Z5305 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5596 u100 100) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z7201 u119 119),Z1103,Z1103⟩,Z2256,Z4179⟩,⟨⟨(R u71 Z361 71),(R Z5738 u114 114),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u28 (R u26 Z1302 26) 28),(R u126 Z2813 126),(R (R Z4642 u109 109) u124 124)⟩,⟨⟨(R Z650 u109 109),Z6202,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u65 Z1701 65),Z3359,(R Z5115 u100 100)⟩,⟨⟨Z947,(R Z6694 u52 52),Z947,Z947⟩,Z1954,Z3691,Z5440⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z5638 u114 114),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u71 Z1158 71),(R Z7559 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2507,(R Z4338 u109 109)⟩,⟨⟨(R u65 Z418 65),(R (R Z5833 u109 109) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u28 (R u26 Z1409 26) 28),(R (R Z2925 u119 119) u128 128),Z4908⟩,⟨⟨(R Z704 u94 94),Z6370,(R Z704 u94 94),(R Z704 u94 94)⟩,(R (R Z1761 u100 100) u114 114),Z3458,(R Z5155 u124 124)⟩,⟨⟨(R u28 Z978 28),Z6795,(R u28 Z978 28),(R u28 Z978 28)⟩,(R u7 Z1996 7),Z3776,(R Z5471 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5492 u112 112) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z997,Z6814,Z997,Z997⟩,Z2044,Z3801⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5648 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z7641 u52 52),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,(R u121 Z2547 121),(R Z4362 u124 124)⟩,⟨⟨(R u65 Z428 65),(R (R Z5850 u112 112) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,(R Z1469 u31 31),(R u57 Z2938 57),(R Z4931 u114 114)⟩,⟨⟨Z774,(R Z6395 u52 52),Z774,Z774⟩,Z1771,Z3498,(R Z5188 u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5524 u100 100) u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1023,Z6884,Z1023,Z1023⟩,(R u121 (R u107 Z2123 107) 121),Z3860⟩,⟨⟨Z293,(R (R Z5670 u100 100) u124 124),Z293,Z293⟩,Z1215,Z2655,(R Z4444 u112 112)⟩,⟨⟨(R (R Z517 u12 12) u43 43),Z5986,(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,(R u62 (R u26 Z1519 26) 62),(R u121 Z2963 121),(R Z4985 u114 114)⟩,⟨⟨(R u65 Z849 65),(R Z6486 u52 52),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1833,Z3568,(R (R Z5250 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5575 u114 114) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1075,(R Z6990 u52 52),Z1075,Z1075⟩,(R u111 (R u107 Z2220 107) 111),Z4064⟩,⟨⟨Z334,(R Z5699 u100 100),Z334,Z334⟩,Z1235,Z2755,(R Z4500 u100 100)⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z6082,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,(R u95 Z1640 95),Z3319,(R Z5071 u124 124)⟩,⟨⟨(R Z913 u114 114),Z6634,(R Z913 u114 114),(R Z913 u114 114)⟩,Z1924,Z3653,(R Z5424 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5606 u124 124),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1124 u94 94),(R Z7375 u52 52),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2319 u46 46) u47 47),Z4202⟩,⟨⟨(R u71 Z366 71),(R (R Z5766 u109 109) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u95 Z1378 95),Z2848,(R Z4674 u114 114)⟩,⟨⟨Z663,Z6262,Z663,Z663⟩,Z1718,Z3382,Z5123⟩,⟨⟨Z961,Z6723,Z961,Z961⟩,Z1971,Z3713,(R (R Z5447 u100 100) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5501 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1003,Z6856,Z1003,Z1003⟩,Z2053,Z3821⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5656 u100 100) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1197,(R Z7801 u52 52),Z1197,Z1197⟩,(R Z2556 u114 114),(R Z4392 u109 109)⟩,⟨⟨Z440,(R Z5864 u124 124),Z440,Z440⟩,(R u95 Z1484 95),(R u57 Z2942 57),(R Z4954 u100 100)⟩,⟨⟨(R u76 Z796 76),Z6418,(R u76 Z796 76),(R u76 Z796 76)⟩,(R Z1790 u43 43),Z3505,(R Z5215 u112 112)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5528 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1044,Z6888,Z1044,Z1044⟩,Z2151,Z3866⟩,⟨⟨(R u7 Z304 7),(R (R Z5683 u100 100) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,Z1221,(R (R Z2664 u119 119) u123 123),Z4454⟩,⟨⟨(R u107 (R u76 Z529 76) 107),Z6010,(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,(R u95 Z1584 95),(R u57 Z3022 57),(R (R Z4994 u100 100) u109 109)⟩,⟨⟨(R u65 Z856 65),Z6514,(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1844 u52 52),Z3593,(R (R Z5256 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5587 u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z7145,Z1082,Z1082⟩,(R u111 (R u107 Z2228 107) 111),Z4138⟩,⟨⟨(R u7 Z338 7),(R Z5710 u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,(R u121 Z1274 121),(R (R Z2769 u119 119) u125 125),(R Z4546 u124 124)⟩,⟨⟨Z599,Z6138,Z599,Z599⟩,(R u1 Z1672 1),Z3337,Z5092⟩,⟨⟨Z917,Z6654,Z917,Z917⟩,Z1937,Z3663,Z5432⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5625 u109 109) u112 112),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,Z7493,Z1129,Z1129⟩,(R u126 Z2394 126),Z4318⟩,⟨⟨(R u71 Z370 71),(R Z5781 u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u28 (R u26 Z1395 26) 28),Z2878,Z4696⟩,⟨⟨Z680,Z6322,Z680,Z680⟩,Z1729,Z3388,(R (R Z5130 u100 100) u109 109)⟩,⟨⟨Z969,Z6740,Z969,Z969⟩,Z1975,Z3741,(R (R Z5452 u100 100) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5510,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1012,(R Z6861 u52 52),Z1012,Z1012⟩,(R (R (R Z2078 u100 100) u103 103) u112 112),Z3827⟩,⟨⟨Z269,(R Z5660 u100 100),Z269,Z269⟩,⟨Z1204,(R Z7810 u52 52),Z1204,Z1204⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z4416 u124 124)⟩,⟨⟨(R u76 Z467 76),(R Z5947 u52 52),(R u76 Z467 76),(R u76 Z467 76)⟩,(R u62 Z1504 62),(R u57 Z2946 57),(R Z4964 u124 124)⟩,⟨⟨Z811,Z6434,Z811,Z811⟩,Z1819,Z3531,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5543 u109 109),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1054,Z6894,Z1054,Z1054⟩,(R (R Z2161 u46 46) u58 58),Z3875⟩,⟨⟨(R u7 Z315 7),(R (R Z5689 u100 100) u112 112),(R u7 Z315 7),(R u7 Z315 7)⟩,Z1225,(R (R Z2714 u114 114) u124 124),(R Z4464 u124 124)⟩,⟨⟨(R u76 Z579 76),Z6030,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u127 (R u95 Z1594 95) 127),(R u62 (R u57 Z3130 57) 62),(R (R Z5034 u109 109) u124 124)⟩,⟨⟨Z877,(R Z6530 u119 119),Z877,Z877⟩,Z1893,Z3615,(R (R Z5290 u109 109) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5592 u100 100) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1100 u54 54),Z7175,(R Z1100 u54 54),(R Z1100 u54 54)⟩,Z2242,(R Z4158 u109 109)⟩,⟨⟨(R u7 Z342 7),(R (R Z5730 u109 109) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,(R u121 Z1280 121),(R u126 Z2806 126),(R Z4582 u124 124)⟩,⟨⟨Z631,(R Z6162 u52 52),Z631,Z631⟩,(R u65 Z1695 65),Z3353,(R Z5100 u124 124)⟩,⟨⟨Z942,(R Z6682 u52 52),Z942,Z942⟩,Z1951,Z3675,(R Z5437 u114 114)⟩⟩,⟨⟨⟨Z164,(R Z5633 u112 112),Z164,Z164⟩,⟨(R u7 Z1141 7),Z7516,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z4324 u100 100)⟩,⟨⟨(R u1 Z398 1),(R (R Z5825 u109 109) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u28 Z1403 28),Z2916,(R Z4722 u124 124)⟩,⟨⟨(R Z701 u94 94),Z6350,(R Z701 u94 94),(R Z701 u94 94)⟩,Z1756,Z3428,(R Z5142 u114 114)⟩,⟨⟨Z973,Z6766,Z973,Z973⟩,(R u7 Z1987 7),Z3762,(R Z5467 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5518,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1019,Z6869,Z1019,Z1019⟩,(R u57 Z2089 57),Z3833⟩,⟨⟨Z288,(R (R Z5666 u100 100) u114 114),Z288,Z288⟩,⟨Z1209,(R Z7825 u52 52),Z1209,Z1209⟩,Z2632,Z4430⟩,⟨⟨(R Z491 u90 90),Z5966,(R Z491 u90 90),(R Z491 u90 90)⟩,(R u62 (R u26 Z1513 26) 62),(R u121 Z2952 121),(R Z4977 u124 124)⟩,⟨⟨(R u65 Z840 65),Z6462,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1825,Z3547,(R Z5241 u114 114)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5562 u109 109),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R Z6899 u52 52),Z1070,Z1070⟩,Z2185,Z3879⟩,⟨⟨(R u71 Z321 71),(R (R Z5694 u100 100) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1230,Z2735,(R Z4476 u100 100)⟩,⟨⟨(R u76 Z587 76),Z6054,(R u76 Z587 76),(R u76 Z587 76)⟩,(R u28 Z1617 28),(R u126 Z3205 126),(R Z5054 u124 124)⟩,⟨⟨Z891,Z6611,Z891,Z891⟩,(R (R Z1919 u103 103) u109 109),Z3645,(R Z5308 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5598,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1106,Z7207,Z1106,Z1106⟩,Z2259,(R Z4182 u124 124)⟩,⟨⟨(R u71 Z362 71),(R (R Z5741 u114 114) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u26 Z1305 26),(R u126 Z2818 126),(R (R Z4643 u109 109) u124 124)⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z6210,(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u65 Z1703 65),Z3372,Z5116⟩,⟨⟨Z950,(R Z6698 u119 119),Z950,Z950⟩,Z1957,Z3696,(R Z5441 u124 124)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5639 u114 114),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u71 Z1161 71),Z7583,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u57 Z2509 57),(R Z4340 u109 109)⟩,⟨⟨(R u65 Z421 65),(R (R Z5835 u109 109) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1447,(R (R Z2926 u119 119) u128 128),(R Z4919 u124 124)⟩,⟨⟨(R u7 Z707 7),Z6374,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R Z1762 u100 100) u114 114),Z3469,(R (R Z5170 u109 109) u124 124)⟩,⟨⟨(R u28 Z981 28),Z6801,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2030,Z3778,(R (R Z5481 u109 109) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5494 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z999,(R Z6816 u52 52),Z999,Z999⟩,Z2046,Z3805⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5650 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z7665 u52 52),Z1182,Z1182⟩,(R u121 Z2548 121),(R Z4363 u124 124)⟩,⟨⟨(R u65 Z430 65),(R (R Z5855 u114 114) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,(R Z1470 u31 31),(R u57 Z2939 57),(R Z4935 u124 124)⟩,⟨⟨(R Z779 u12 12),(R Z6398 u119 119),(R Z779 u12 12),(R Z779 u12 12)⟩,(R Z1787 u43 43),Z3500,(R Z5190 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z5525 u100 100) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1032,Z6885,Z1032,Z1032⟩,(R u121 (R u107 Z2125 107) 121),Z3861⟩,⟨⟨Z294,(R (R (R Z5680 u100 100) u109 109) u112 112),Z294,Z294⟩,Z1217,(R (R Z2660 u119 119) u123 123),(R Z4446 u114 114)⟩,⟨⟨(R (R Z518 u12 12) u43 43),Z5998,(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,(R u62 Z1520 62),(R (R (R u121 Z2964 121) u123 123) u125 125),(R Z4989 u124 124)⟩,⟨⟨(R u65 Z851 65),Z6502,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1836,Z3569,(R (R Z5251 u100 100) u112 112)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5579 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1076,Z7012,Z1076,Z1076⟩,(R u111 (R u107 Z2222 107) 111),(R Z4114 u124 124)⟩,⟨⟨(R u7 Z335 7),(R (R Z5700 u100 100) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,(R u57 (R u26 Z1239 26) 57),Z2764,(R (R Z4505 u100 100) u124 124)⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z6086,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,(R (R (R Z1658 u92 92) u94 94) u128 128),Z3326,Z5089⟩,⟨⟨(R (R Z914 u90 90) u114 114),Z6638,(R (R Z914 u90 90) u114 114),(R (R Z914 u90 90) u114 114)⟩,Z1925,Z3656,(R Z5425 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5610 u112 112),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1126 u94 94),(R Z7390 u52 52),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R Z2320 u46 46),(R Z4246 u124 124)⟩,⟨⟨(R u71 Z367 71),(R (R Z5768 u112 112) u114 114),(R u71 Z367 71),(R u71 Z367 71)⟩,Z1381,(R Z2849 u63 63),(R Z4680 u114 114)⟩,⟨⟨(R Z675 u46 46),Z6270,(R Z675 u46 46),(R Z675 u46 46)⟩,Z1723,Z3384,(R Z5125 u124 124)⟩,⟨⟨Z964,Z6725,Z964,Z964⟩,Z1972,Z3715,(R (R Z5448 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5504 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1006,Z6857,Z1006,Z1006⟩,Z2055,Z3823⟩,⟨⟨Z247,(R (R Z5657 u100 100) u114 114),Z247,Z247⟩,⟨Z1200,Z7803,Z1200,Z1200⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z4408⟩,⟨⟨(R u26 Z450 26),(R Z5869 u124 124),(R u26 Z450 26),(R u26 Z450 26)⟩,(R u95 Z1485 95),(R u57 Z2943 57),Z4955⟩,⟨⟨Z798,Z6422,Z798,Z798⟩,(R Z1791 u43 43),Z3506,(R Z5216 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5529 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,Z6889,Z1046,Z1046⟩,(R (R Z2157 u46 46) u58 58),Z3868⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5685 u100 100) u109 109) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,Z1222,(R (R Z2665 u119 119) u123 123),Z4458⟩,⟨⟨(R u76 Z573 76),Z6014,(R u76 Z573 76),(R u76 Z573 76)⟩,(R u127 (R u95 Z1586 95) 127),(R u57 Z3033 57),(R (R Z4995 u100 100) u112 112)⟩,⟨⟨Z859,Z6515,Z859,Z859⟩,Z1871,Z3595,(R Z5266 u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5588 u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1087,Z7147,Z1087,Z1087⟩,(R u107 Z2230 107),Z4139⟩,⟨⟨(R u7 Z339 7),Z5712,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u121 Z1276 121),(R Z2770 u125 125),(R Z4548 u124 124)⟩,⟨⟨Z609,Z6142,Z609,Z609⟩,(R u65 Z1689 65),Z3341,(R Z5095 u112 112)⟩,⟨⟨Z938,(R Z6666 u52 52),Z938,Z938⟩,(R (R Z1945 u46 46) u54 54),Z3665,Z5433⟩⟩,⟨⟨⟨Z141,(R (R Z5626 u109 109) u114 114),Z141,Z141⟩,⟨(R u7 Z1132 7),Z7496,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2396 u109 109) u112 112),Z4319⟩,⟨⟨Z386,(R Z5784 u124 124),Z386,Z386⟩,(R u28 (R u26 Z1396 26) 28),Z2888,(R Z4704 u124 124)⟩,⟨⟨Z683,Z6330,Z683,Z683⟩,Z1731,Z3422,(R (R Z5132 u100 100) u114 114)⟩,⟨⟨Z970,Z6741,Z970,Z970⟩,Z1976,Z3756,(R Z5457 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5515 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1015,Z6864,Z1015,Z1015⟩,(R (R Z2079 u100 100) u103 103),Z3828⟩,⟨⟨Z270,(R (R Z5661 u100 100) u124 124),Z270,Z270⟩,⟨Z1205,(R Z7813 u52 52),Z1205,Z1205⟩,Z2613,(R Z4422 u100 100)⟩,⟨⟨(R u76 Z470 76),Z5954,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u62 (R u26 Z1507 26) 62),(R u57 Z2947 57),Z4966⟩,⟨⟨(R u1 Z814 1),(R Z6442 u52 52),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1820,Z3534,(R Z5233 u124 124)⟩⟩,⟨⟨⟨Z35,(R Z5544 u112 112),Z35,Z35⟩,⟨Z1056,Z6895,Z1056,Z1056⟩,(R (R Z2162 u46 46) u58 58),Z3876⟩,⟨⟨(R u7 Z317 7),(R (R Z5690 u100 100) u112 112),(R u7 Z317 7),(R u7 Z317 7)⟩,Z1226,(R (R (R Z2716 u100 100) u114 114) u124 124),(R Z4472 u100 100)⟩,⟨⟨(R u76 Z581 76),Z6031,(R u76 Z581 76),(R u76 Z581 76)⟩,(R u127 (R u95 Z1597 95) 127),(R u62 (R u57 Z3131 57) 62),(R (R Z5040 u112 112) u124 124)⟩,⟨⟨(R u26 Z879 26),Z6602,(R u26 Z879 26),(R u26 Z879 26)⟩,Z1894,Z3620,(R (R Z5296 u112 112) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5593 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1101 u54 54),(R Z7187 u119 119),(R Z1101 u54 54),(R Z1101 u54 54)⟩,Z2253,Z4172⟩,⟨⟨(R u7 Z343 7),(R (R Z5732 u112 112) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,(R Z1282 u90 90),(R u126 Z2807 126),(R Z4584 u124 124)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z6178,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,(R u65 Z1698 65),Z3355,Z5102⟩,⟨⟨Z943,(R Z6683 u52 52),Z943,Z943⟩,Z1952,Z3677,Z5438⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z5634 u112 112),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1145 7),(R Z7520 u52 52),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z4330⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5826 u109 109) u114 114) u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u28 (R u26 Z1405 26) 28),Z2917,(R Z4724 u124 124)⟩,⟨⟨(R Z702 u94 94),Z6354,(R Z702 u94 94),(R Z702 u94 94)⟩,(R (R Z1759 u100 100) u114 114),Z3430,(R Z5146 u124 124)⟩,⟨⟨(R u28 Z975 28),Z6780,(R u28 Z975 28),(R u28 Z975 28)⟩,(R u7 Z1990 7),Z3763,Z5469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5519 u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1020 u92 92),Z6874,(R Z1020 u92 92),(R Z1020 u92 92)⟩,(R u121 (R u107 Z2112 107) 121),Z3854⟩,⟨⟨Z289,(R Z5667 u100 100),Z289,Z289⟩,⟨Z1210,(R Z7828 u52 52),Z1210,Z1210⟩,Z2642,Z4432⟩,⟨⟨Z493,Z5974,Z493,Z493⟩,(R u62 Z1515 62),(R u121 Z2953 121),(R Z4979 u100 100)⟩,⟨⟨(R u65 Z843 65),Z6466,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1827,Z3550,(R Z5245 u124 124)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5564 u109 109) u124 124),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1072,(R Z6900 u119 119),Z1072,Z1072⟩,Z2186,Z3881⟩,⟨⟨(R u71 Z325 71),(R (R Z5695 u100 100) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1232,(R Z2740 u54 54),(R (R Z4484 u100 100) u109 109)⟩,⟨⟨(R u76 Z590 76),Z6058,(R u76 Z590 76),(R u76 Z590 76)⟩,(R u28 Z1618 28),(R u126 Z3207 126),Z5060⟩,⟨⟨Z902,Z6614,Z902,Z902⟩,(R Z1920 u103 103),Z3647,(R Z5310 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5600 u109 109),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,Z7267,Z1108,Z1108⟩,(R u107 (R u76 Z2272 76) 107),(R Z4184 u124 124)⟩,⟨⟨(R u71 Z363 71),(R Z5745 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,(R (R u26 Z1313 26) u58 58),Z2826,(R (R Z4644 u109 109) u124 124)⟩,⟨⟨Z652,Z6214,Z652,Z652⟩,(R u65 Z1704 65),Z3373,Z5117⟩,⟨⟨Z952,(R (R Z6710 u52 52) u119 119),Z952,Z952⟩,Z1962,Z3708,(R Z5443 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5640 u114 114),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z7586 u52 52),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,(R u57 Z2512 57),(R Z4342 u112 112)⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5841 u112 112) u114 114) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1453,(R (R Z2928 u119 119) u128 128),Z4923⟩,⟨⟨(R u7 Z710 7),Z6382,(R u7 Z710 7),(R u7 Z710 7)⟩,(R Z1763 u114 114),Z3471,(R (R Z5176 u112 112) u124 124)⟩,⟨⟨Z982,(R Z6804 u52 52),Z982,Z982⟩,Z2038,Z3780,(R (R Z5482 u109 109) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5496 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1000,Z6834,Z1000,Z1000⟩,Z2047,Z3806⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5653 u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1193,Z7798,Z1193,Z1193⟩,(R u121 Z2550 121),(R Z4364 u124 124)⟩,⟨⟨(R u65 Z431 65),(R (R Z5858 u114 114) u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,(R Z1471 u31 31),(R u57 Z2940 57),Z4952⟩,⟨⟨(R Z783 u12 12),Z6402,(R Z783 u12 12),(R Z783 u12 12)⟩,Z1788,Z3501,Z5209⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5526 u100 100) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1038,Z6886,Z1038,Z1038⟩,Z2136,Z3862⟩,⟨⟨Z295,(R (R (R Z5681 u100 100) u109 109) u114 114),Z295,Z295⟩,Z1219,(R (R Z2661 u119 119) u123 123),(R Z4448 u114 114)⟩,⟨⟨(R u76 Z522 76),Z6002,(R u76 Z522 76),(R u76 Z522 76)⟩,(R u95 Z1580 95),(R u126 (R u121 Z2997 121) 126),(R Z4991 u100 100)⟩,⟨⟨(R u65 Z853 65),Z6506,(R u65 Z853 65),(R u65 Z853 65)⟩,(R Z1839 u52 52),Z3570,(R (R Z5252 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5582 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1077,(R Z7014 u52 52),Z1077,Z1077⟩,(R u107 Z2224 107),(R Z4116 u124 124)⟩,⟨⟨(R u7 Z336 7),(R (R Z5703 u100 100) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,(R u57 (R u26 Z1242 26) 57),(R (R Z2766 u119 119) u125 125),(R (R Z4506 u100 100) u124 124)⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R Z6094 u52 52),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,Z1659,Z3331,(R Z5090 u100 100)⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R Z6646 u52 52),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,Z1928,Z3658,(R Z5429 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5611 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u94 94),(R Z7481 u52 52),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u126 Z2391 126),(R Z4248 u124 124)⟩,⟨⟨(R u71 Z368 71),(R (R Z5772 u112 112) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,(R u95 Z1384 95),(R Z2850 u63 63),(R (R Z4686 u114 114) u124 124)⟩,⟨⟨(R Z677 u46 46),Z6294,(R Z677 u46 46),(R Z677 u46 46)⟩,Z1724,Z3385,(R Z5127 u100 100)⟩,⟨⟨Z966,Z6726,Z966,Z966⟩,Z1973,Z3733,(R Z5449 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5506 u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1008,Z6858,Z1008,Z1008⟩,Z2072,Z3824⟩,⟨⟨Z267,(R Z5658 u100 100),Z267,Z267⟩,⟨Z1202,(R Z7806 u52 52),Z1202,Z1202⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z4414 u124 124)⟩,⟨⟨(R u26 Z459 26),Z5899,(R u26 Z459 26),(R u26 Z459 26)⟩,(R u95 Z1487 95),(R u57 Z2944 57),(R Z4958 u109 109)⟩,⟨⟨(R u76 Z801 76),Z6430,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u107 Z1805 107),Z3517,(R Z5220 u124 124)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5530 u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,Z6890,Z1049,Z1049⟩,(R (R Z2159 u46 46) u58 58),Z3873⟩,⟨⟨(R u7 Z308 7),(R (R (R Z5687 u100 100) u112 112) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,Z1223,Z2699,(R Z4462 u124 124)⟩,⟨⟨(R u76 Z574 76),(R Z6022 u52 52),(R u76 Z574 76),(R u76 Z574 76)⟩,(R u127 (R u95 Z1588 95) 127),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5000 u100 100) u124 124)⟩,⟨⟨Z864,Z6518,Z864,Z864⟩,Z1873,Z3596,(R Z5270 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5590 u100 100) u109 109),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,Z7153,Z1088,Z1088⟩,(R u111 (R u107 Z2233 107) 111),Z4140⟩,⟨⟨(R u7 Z340 7),Z5714,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u121 Z1277 121),(R (R Z2771 u119 119) u125 125),Z4570⟩,⟨⟨Z615,Z6150,Z615,Z615⟩,(R u65 Z1692 65),Z3351,(R Z5096 u114 114)⟩,⟨⟨Z940,(R Z6670 u119 119),Z940,Z940⟩,(R (R Z1949 u46 46) u54 54),Z3671,(R Z5435 u109 109)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5630 u109 109) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1135 7),(R Z7499 u52 52),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2472,Z4320⟩,⟨⟨Z387,(R Z5786 u124 124),Z387,Z387⟩,(R u28 (R u26 Z1398 26) 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4714 u124 124)⟩,⟨⟨Z693,Z6331,Z693,Z693⟩,Z1732,Z3425,(R (R Z5136 u100 100) u124 124)⟩,⟨⟨Z971,Z6743,Z971,Z971⟩,(R u7 Z1981 7),Z3759,(R Z5462 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5516,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1017 u92 92),Z6865,(R Z1017 u92 92),(R Z1017 u92 92)⟩,(R (R (R Z2081 u100 100) u103 103) u112 112),Z3829⟩,⟨⟨Z285,(R (R Z5664 u100 100) u109 109),Z285,Z285⟩,⟨Z1206,(R (R Z7817 u52 52) u119 119),Z1206,Z1206⟩,Z2625,Z4426⟩,⟨⟨(R u76 Z479 76),Z5958,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u62 Z1509 62),(R (R u57 Z2948 57) u58 58),(R Z4967 u100 100)⟩,⟨⟨(R u1 Z817 1),(R Z6446 u119 119),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1822,Z3545,(R Z5235 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5549 u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1058,Z6896,Z1058,Z1058⟩,Z2180,Z3877⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5691 u100 100) u112 112) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,Z1227,(R (R (R Z2718 u100 100) u114 114) u124 124),(R Z4473 u100 100)⟩,⟨⟨(R u76 Z583 76),Z6046,(R u76 Z583 76),(R u76 Z583 76)⟩,(R u95 (R Z1600 u79 79) 95),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u58 58) 62) u64 64),(R (R Z5045 u114 114) u124 124)⟩,⟨⟨(R u26 Z882 26),Z6606,(R u26 Z882 26),(R u26 Z882 26)⟩,Z1895,Z3642,(R (R Z5301 u114 114) u124 124)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5594 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1102 u54 54),Z7189,(R Z1102 u54 54),(R Z1102 u54 54)⟩,Z2254,Z4176⟩,⟨⟨(R u7 Z344 7),(R (R Z5736 u112 112) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,(R u28 (R u26 Z1300 26) 28),(R u126 Z2812 126),(R Z4636 u109 109)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z6190,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,(R u65 Z1700 65),Z3357,(R Z5113 u124 124)⟩,⟨⟨Z945,(R Z6686 u119 119),Z945,Z945⟩,Z1953,Z3689,Z5439⟩⟩,⟨⟨⟨(R u76 Z181 76),(R (R Z5636 u112 112) u124 124),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R u7 Z1148 7),Z7541,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2480 u46 46) u64 64),Z4332⟩,⟨⟨(R u65 Z415 65),(R (R Z5830 u109 109) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u28 (R u26 Z1407 26) 28),Z2923,Z4906⟩,⟨⟨(R Z703 u94 94),Z6358,(R Z703 u94 94),(R Z703 u94 94)⟩,(R Z1760 u100 100),Z3456,(R Z5151 u114 114)⟩,⟨⟨Z976,Z6793,Z976,Z976⟩,(R u7 Z1993 7),Z3775,Z5470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5521 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1021 u92 92),(R Z6876 u52 52),(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R u121 Z2117 121),Z3858⟩,⟨⟨Z290,(R Z5668 u100 100),Z290,Z290⟩,⟨Z1212,(R Z7844 u52 52),Z1212,Z1212⟩,Z2643,(R Z4438 u109 109)⟩,⟨⟨(R Z514 u12 12),Z5978,(R Z514 u12 12),(R Z514 u12 12)⟩,(R u62 Z1516 62),(R u121 Z2961 121),Z4980⟩,⟨⟨(R u65 Z845 65),Z6474,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1829,Z3563,(R Z5247 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5566 u112 112) u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1073,(R Z6957 u52 52),Z1073,Z1073⟩,Z2187,Z4050⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5696 u100 100) u114 114) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,Z1233,(R Z2741 u54 54),(R (R Z4488 u100 100) u112 112)⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z6070,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,(R u28 Z1623 28),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5061 u100 100)⟩,⟨⟨(R Z911 u90 90),(R Z6622 u52 52),(R Z911 u90 90),(R Z911 u90 90)⟩,(R (R Z1921 u103 103) u109 109),Z3649,(R Z5419 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5601 u112 112),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1114,Z7294,Z1114,Z1114⟩,(R (R Z2316 u46 46) u47 47),Z4194⟩,⟨⟨(R u71 Z364 71),(R Z5748 u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,Z1341,Z2828,(R (R Z4666 u112 112) u124 124)⟩,⟨⟨Z654,Z6218,Z654,Z654⟩,Z1706,Z3375,(R Z5120 u112 112)⟩,⟨⟨Z954,Z6713,Z954,Z954⟩,Z1963,Z3710,(R Z5444 u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5641 u114 114) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),Z7605,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u57 Z2518 57),(R Z4344 u112 112)⟩,⟨⟨(R u65 Z424 65),(R (R Z5845 u112 112) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1455,(R (R Z2929 u119 119) u128 128),Z4924⟩,⟨⟨(R u7 Z716 7),Z6386,(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1764 u100 100) u114 114),Z3472,(R (R Z5181 u114 114) u124 124)⟩,⟨⟨(R u28 Z984 28),Z6807,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2041,Z3782,(R (R Z5486 u109 109) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21444 ok21444)
