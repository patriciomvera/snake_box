import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s33408 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855211860285916020764) (lf 155653) (lf 155653)) (node (lf 33538393350187) (lf 8855446067257749012544) (lf 33538393350187) (lf 33538393350187)) (node (lf 1080987069898653840) (lf 999895880608120864) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 1859795)) (node (node (lf 647199) (lf 105565330604086) (lf 647199) (lf 647199)) (node (lf 93091568025196665124454420) (lf 1130511267736879112) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 136903762043033) (lf 3244301)) (node (node (lf 12282224793) (lf 8265006130714777223212) (lf 12282224793) (lf 12282224793)) (node (lf 105015844192414) (lf 1130500274633703462) (lf 105015844192414) (lf 105015844192414)) (lf 15906660549) (lf 3211601)) (node (node (lf 12819095707) (lf 7084387493895012302902) (lf 12819095707) (lf 12819095707)) (node (lf 13826089154) (lf 666609712812425228) (lf 13826089154) (lf 13826089154)) (lf 892973) (lf 85772107743256))) (node (node (node (lf 1409359877) (lf 7896044218846057807900) (lf 1409359877) (lf 1409359877)) (node (lf 792728653582860428) (lf 131955757547606) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311307530389) (lf 8191327237512327004198) (lf 119311307530389) (lf 119311307530389)) (lf 7986667575)) (node (node (lf 5436088337) (lf 1572928) (lf 5436088337) (lf 5436088337)) (node (lf 4362526773) (lf 1130507969470382092) (lf 4362526773) (lf 4362526773)) (lf 1558297153620230170) (lf 3211553)) (node (node (lf 48930482233353) (lf 9150503889449974857772) (lf 48930482233353) (lf 48930482233353)) (node (lf 4765294659) (lf 1130534359763107882) (lf 4765294659) (lf 4765294659)) (lf 57731273252903) (lf 3490139)) (node (node (lf 2617548835) (lf 9150503894947532996662) (lf 2617548835) (lf 2617548835)) (node (lf 114912724033677) (lf 7231817308207136849932) (lf 114912724033677) (lf 114912724033677)) (lf 909415) (lf 136349643374616))) (node (node (node (lf 7231862348606289805445) (lf 8855392004271011168284) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 62126769446957) (lf 9150621000632472748108) (lf 62126769446957) (lf 62126769446957)) (node (lf 12618104422856315822162) (lf 8560262124484747264048) (lf 12618104422856315822162) (lf 12618104422856315822162)) (lf 16712007896)) (node (node (lf 1728659) (lf 131955086458956) (lf 1728659) (lf 1728659)) (node (lf 11584834534455804051498) (lf 1130493676758532122) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 123710025162959) (lf 3178801)) (node (node (lf 102815008792731) (lf 8855274923874838855732) (lf 102815008792731) (lf 102815008792731)) (node (lf 117111747289283) (lf 1130534361105285182) (lf 117111747289283) (lf 117111747289283)) (lf 131407143297191) (lf 3408241)) (node (node (lf 11611185315) (lf 117660227125306) (lf 11611185315) (lf 11611185315)) (node (lf 6375989319) (lf 8191327223218675843084) (lf 6375989319) (lf 6375989319)) (lf 62129454063665) (lf 8265006119719660945432))) (node (node (node (lf 95118293082253) (lf 117659287601196) (lf 95118293082253) (lf 95118293082253)) (node (lf 3691421747) (lf 9150621011627589025888) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 8560262142076933308496) (lf 1777753) (lf 1777753)) (lf 3195139)) (node (node (lf 117108525703317) (lf 8855247897879028072492) (lf 117108525703317) (lf 117108525703317)) (node (lf 4094074925) (lf 138001460477984) (lf 4094074925) (lf 4094074925)) (lf 123710025179345) (lf 3309887)) (node (node (lf 121506572230805) (lf 8265060178308352278580) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023109831) (lf 1130525566756962392) (lf 127008023109831) (lf 127008023109831)) (lf 16712081641) (lf 3187075)) (node (node (lf 126456052375714) (lf 123158187999296) (lf 126456052375714) (lf 126456052375714)) (node (lf 62128917192721) (lf 7010555462912068419604) (lf 62128917192721) (lf 62128917192721)) (lf 1085497268139327664) (lf 98966515908636)))) (node (node (node (node (lf 548883) (lf 98966515908636) (lf 548883) (lf 548883)) (node (lf 59926672416805) (lf 116561923440716) (lf 59926672416805) (lf 59926672416805)) (node (lf 712787) (lf 999903577189629984) (lf 712787) (lf 712787)) (lf 991349)) (node (node (lf 1695889) (lf 117659958689846) (lf 1695889) (lf 1695889)) (node (lf 99517749035156) (lf 1130522262853320712) (lf 99517749035156) (lf 99517749035156)) (lf 136904298930329) (lf 3211535)) (node (node (lf 14429905043) (lf 112161729380396) (lf 14429905043) (lf 14429905043)) (node (lf 4362592305) (lf 1130514568285077542) (lf 4362592305) (lf 4362592305)) (lf 15637979301) (lf 3375445)) (node (node (lf 14966841503) (lf 105565330604086) (lf 14966841503) (lf 14966841503)) (node (lf 44535388872717) (lf 6493920523659648335884) (lf 44535388872717) (lf 44535388872717)) (lf 1974509) (lf 9150287705672744402968))) (node (node (node (lf 2483134469) (lf 105563585773596) (lf 2483134469) (lf 2483134469)) (node (lf 1062946280693858444) (lf 136354475212896) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 121510599237781) (lf 7969849217236121141290) (lf 121510599237781) (lf 121510599237781)) (lf 16577781975)) (node (node (lf 14026940557) (lf 123158187999296) (lf 14026940557) (lf 14026940557)) (node (lf 8120705079) (lf 1130517865075179532) (lf 8120705079) (lf 8120705079)) (lf 14832804045) (lf 3195173)) (node (node (lf 14563877013) (lf 8265105209906579554348) (lf 14563877013) (lf 14563877013)) (node (lf 13356277955) (lf 1130514568956166192) (lf 13356277955) (lf 13356277955)) (lf 108203214782563847118798886) (lf 3514795)) (node (node (lf 11208532131) (lf 8855446061760190873654) (lf 11208532131) (lf 11208532131)) (node (lf 8707800064226900869260) (lf 747674506507845644) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 131957436235982) (lf 98966247473176))) (node (node (node (lf 145136608681988) (lf 8486511165991677591580) (lf 145136608681988) (lf 145136608681988)) (node (lf 91882494649641645491191824) (lf 8855401042256591503444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 122610110881991) (lf 7969885257028256448574) (lf 122610110881991) (lf 122610110881991)) (lf 208914994790460)) (node (node (lf 46731190542357) (lf 126458199326806) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015911211163) (lf 1130507970409906202) (lf 105015911211163) (lf 105015911211163)) (lf 123160269340830) (lf 3326257)) (node (node (lf 102265185861787) (lf 7896071253637961613364) (lf 102265185861787) (lf 102265185861787)) (node (lf 117111747289221) (lf 1130514570432561222) (lf 117111747289221) (lf 117111747289221)) (lf 8781695141208057757862) (lf 3359091)) (node (node (lf 11611185285) (lf 8486421110491804434490) (lf 11611185285) (lf 11611185285)) (node (lf 14027448519) (lf 6051225691885624573972) (lf 14027448519) (lf 14027448519)) (lf 13577312604388730732592) (lf 117657945423896))) (node (node (node (lf 112710479093893) (lf 100067638165556) (lf 112710479093893) (lf 112710479093893)) (node (lf 12550840499) (lf 138000118751274) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 8560289168072744091736) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 99516339626117) (lf 7822239236948668891180) (lf 99516339626117) (lf 99516339626117)) (node (lf 4362592315) (lf 138002668584992) (lf 4362592315) (lf 4362592315)) (lf 123709958095056) (lf 3178821)) (node (node (lf 120956816408724) (lf 8486457135990288580660) (lf 120956816408724) (lf 120956816408724)) (node (lf 126458200178887) (lf 630578716770140168) (lf 126458200178887) (lf 126458200178887)) (lf 7449976875) (lf 3416479)) (node (node (lf 3959791659) (lf 8265060184905422045248) (lf 3959791659) (lf 3959791659)) (node (lf 12396716473473078771728) (lf 8191327227616722354196) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 974931) (lf 1277980)))) (node (node (node (node (lf 1335429) (lf 8855247889082935050268) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 136353133035596) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430134467) (lf 999917870841004064) (lf 14430134467) (lf 14430134467)) (lf 991351)) (node (node (lf 1140957193) (lf 136351656640566) (lf 1140957193) (lf 1140957193)) (node (lf 34638307680295) (lf 666609718516678668) (lf 34638307680295) (lf 34638307680295)) (lf 1117015867454570648) (lf 3326223)) (node (node (lf 117659959230610) (lf 126455380754476) (lf 117659959230610) (lf 117659959230610)) (node (lf 4362477601) (lf 1130500274902138922) (lf 4362477601) (lf 4362477601)) (lf 127558517031076) (lf 3539285)) (node (node (lf 53328528777233) (lf 116560447045686) (lf 53328528777233) (lf 53328528777233)) (node (lf 114912724082885) (lf 7453151215494289850380) (lf 114912724082885) (lf 114912724082885)) (lf 1941677) (lf 105563317338136))) (node (node (node (lf 11074084997) (lf 123155772080156) (lf 11074084997) (lf 11074084997)) (node (lf 7449485359) (lf 8265096220299510841420) (lf 7449485359) (lf 7449485359)) (node (lf 990910679573217428) (lf 8781623050071129653290) (lf 990910679573217428) (lf 990910679573217428)) (lf 2039929)) (node (node (lf 936845489248239752) (lf 1671244) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 8120606745) (lf 137998641659924) (lf 8120606745) (lf 8120606745)) (lf 1826911) (lf 3260711)) (node (node (lf 1269787) (lf 8855473077860397006892) (lf 1269787) (lf 1269787)) (node (lf 13624729795) (lf 1130534360165761072) (lf 13624729795) (lf 13624729795)) (lf 131407277777063) (lf 3342697)) (node (node (lf 11476983971) (lf 7822284280641524072506) (lf 11476983971) (lf 11476983971)) (node (lf 1695823) (lf 7969732107153134878732) (lf 1695823) (lf 1695823)) (lf 131957436235982) (lf 8855247886883911794712))) (node (node (node (lf 9664798852) (lf 9150666010240467468316) (lf 9664798852) (lf 9664798852)) (node (lf 132503030833297) (lf 9150593983432754987092) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 8781623061066245931070) (lf 122609976631495) (lf 122609976631495)) (lf 16779149532)) (node (node (lf 86321931657363) (lf 131956831289446) (lf 86321931657363) (lf 86321931657363)) (node (lf 1126002723126591642) (lf 1130517866014703642) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 53332690018385) (lf 3277113)) (node (node (lf 18143888236565) (lf 112162266251316) (lf 18143888236565) (lf 18143888236565)) (node (lf 1630279) (lf 1130534361642156102) (lf 1630279) (lf 1630279)) (lf 1908841) (lf 3506547)) (node (node (lf 1324087980348203042) (lf 8265105217603160948794) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 14966972619) (lf 738671705165398036) (lf 14966972619) (lf 14966972619)) (lf 132507057856721) (lf 136349643374616))) (node (node (node (lf 918820095555379332) (lf 112162266251316) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12282388643) (lf 1130484879457419272) (lf 12282388643) (lf 12282388643)) (lf 53332287332377) (lf 3178761)) (node (node (lf 6641530511650192507012) (lf 102266124582956) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 96111964126363120197550110) (lf 1130494776941264932) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 843875) (lf 3227975)) (node (node (lf 1302559) (lf 8486466143189543338036) (lf 1302559) (lf 1302559)) (node (lf 630859) (lf 693629111553441800) (lf 630859) (lf 630859)) (lf 1630363545496207434) (lf 3539325)) (node (node (lf 102815948431523) (lf 8486457142587358347328) (lf 102815948431523) (lf 102815948431523)) (node (lf 132506252353741) (lf 882790193923620890) (lf 132506252353741) (lf 132506252353741)) (lf 13651122103079349665842) (lf 123155772080156)))) (node (node (node (node (lf 1597603) (lf 7084387479601361141788) (lf 1597603) (lf 1597603)) (node (lf 97318390243469) (lf 131955623329876) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308436063486623764) (lf 7969759141945038684196) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 974951)) (node (node (lf 2214731785) (lf 117660227125306) (lf 2214731785) (lf 2214731785)) (node (lf 12819292327) (lf 1130493675819008012) (lf 12819292327) (lf 12819292327)) (lf 190221820510282) (lf 3293467)) (node (node (lf 2214797333) (lf 7896125292435443646508) (lf 2214797333) (lf 2214797333)) (node (lf 1581246) (lf 1130514568553513002) (lf 1581246) (lf 1581246)) (lf 57731273482311) (lf 3359067)) (node (node (lf 87046200935750735069642768) (lf 136351656640566) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 112713566560397) (lf 8559955859918876213260) (lf 112713566560397) (lf 112713566560397)) (lf 925807) (lf 117657945423896))) (node (node (node (lf 13221601413) (lf 8486421093999130017820) (lf 13221601413) (lf 13221601413)) (node (lf 4228243495) (lf 8265105227498765598796) (lf 4228243495) (lf 4228243495)) (node (lf 1761367) (lf 8781505959779352690736) (lf 1761367) (lf 1761367)) (lf 136905708339416)) (node (node (lf 12013707411) (lf 1884262) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 1130514567077117972) (lf 34638710399003) (lf 34638710399003)) (lf 53332690001951) (lf 3195179)) (node (node (lf 3959676955) (lf 7084387492795500675124) (lf 3959676955) (lf 3959676955)) (node (lf 15235375299) (lf 1130517868430622782) (lf 15235375299) (lf 15235375299)) (lf 131407143526567) (lf 3457387)) (node (node (lf 15235113123) (lf 8855301948771138011194) (lf 15235113123) (lf 15235113123)) (node (lf 7449747535) (lf 8781442889593360089100) (lf 7449747535) (lf 7449747535)) (lf 62129856913457) (lf 8264979098121896673304))) (node (node (node (lf 42334217805837) (lf 105564659515436) (lf 42334217805837) (lf 42334217805837)) (node (lf 131953275011216) (lf 8486511197877514797142) (lf 131953275011216) (lf 131953275011216)) (node (lf 14967038151) (lf 8560262136579375169606) (lf 14967038151) (lf 14967038151)) (lf 210014640652350)) (node (node (lf 117108525670547) (lf 98967589650476) (lf 117108525670547) (lf 117108525670547)) (node (lf 4094124061) (lf 137999715434528) (lf 4094124061) (lf 4094124061)) (lf 1585320401457315920) (lf 3473723)) (node (node (lf 18143888187405) (lf 126455917625396) (lf 18143888187405) (lf 18143888187405)) (node (lf 1468229559387799623) (lf 1130534361910591562) (lf 1468229559387799623) (lf 1468229559387799623)) (lf 197920146980969) (lf 3424633)) (node (node (lf 10847144912193109418018) (lf 8855473085556978401338) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 16040845519) (lf 882786895388737556) (lf 16040845519) (lf 16040845519)) (lf 1085498367919587536) (lf 9150539907251877609496))) (node (node (node (lf 253969) (lf 126455917625396) (lf 253969) (lf 253969)) (node (lf 1482805) (lf 1130494775062216712) (lf 1482805) (lf 1482805)) (lf 136903762043093) (lf 3293449)) (node (node (lf 7822230220957683957892) (lf 9150422824656682041388) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911309471) (lf 1130517866685792292) (lf 105015911309471) (lf 105015911309471)) (lf 15504007363) (lf 3375437)) (node (node (lf 4228112411) (lf 9150593965840568942644) (lf 4228112411) (lf 4228112411)) (node (lf 113263389532354) (lf 8560262102494514708488) (lf 113263389532354) (lf 113263389532354)) (lf 1630363544824922154) (lf 3441023)) (node (node (lf 102266125508770) (lf 8486466149786613104704) (lf 102266125508770) (lf 102266125508770)) (node (lf 1080987069898670284) (lf 8560262112390119358490) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 2023603) (lf 6862963500321660567580))))) (node (node (node (node (node (lf 286725) (lf 9150359765465805717532) (lf 286725) (lf 286725)) (node (lf 26941055131661) (lf 9150593972437638709312) (lf 26941055131661) (lf 26941055131661)) (node (lf 1728595) (lf 1071953475719790624) (lf 1728595) (lf 1728595)) (lf 1859763)) (node (node (lf 647215) (lf 1490998) (lf 647215) (lf 647215)) (node (lf 99517816152213) (lf 1130512367248523272) (lf 99517816152213) (lf 99517816152213)) (lf 136904298930389) (lf 3260685)) (node (node (lf 14429708441) (lf 8486367059599694495788) (lf 14429708441) (lf 14429708441)) (node (lf 1581121) (lf 1130507971215212582) (lf 1581121) (lf 1581121)) (lf 15235326117) (lf 3244369)) (node (node (lf 14966579355) (lf 102266795671606) (lf 14966579355) (lf 14966579355)) (node (lf 1679437) (lf 6051198665889813790732) (lf 1679437) (lf 1679437)) (lf 7584194637) (lf 85772107743256))) (node (node (node (lf 2483101701) (lf 8264979100320919928860) (lf 2483101701) (lf 2483101701)) (node (lf 1062946280693907620) (lf 136353804124246) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 121510330785989) (lf 8560262118987189125158) (lf 121510330785989) (lf 121510330785989)) (lf 16712130791)) (node (node (lf 5436219409) (lf 112163071557696) (lf 5436219409) (lf 5436219409)) (node (lf 3691421721) (lf 1130511268005314572) (lf 3691421721) (lf 3691421721)) (lf 15101305045) (lf 3244321)) (node (node (lf 5972959257) (lf 8486457131592242069548) (lf 5972959257) (lf 5972959257)) (node (lf 5033746499) (lf 1130507971886301232) (lf 5033746499) (lf 5033746499)) (lf 61029808365607) (lf 3318163)) (node (node (lf 2885984291) (lf 8265096208204882935862) (lf 2885984291) (lf 2885984291)) (node (lf 121509793800333) (lf 7453178237092054122508) (lf 121509793800333) (lf 121509793800333)) (lf 909391) (lf 94568200896536))) (node (node (node (lf 1122313) (lf 9150539909450900865052) (lf 1122313) (lf 1122313)) (node (lf 62126769446929) (lf 9150666036628746534988) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104419557713788998) (lf 8781623053369664536624) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2056379)) (node (node (lf 14161240211) (lf 136353133035596) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051482) (lf 1130494776270176282) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 123710025162911) (lf 3211569)) (node (node (lf 102814874558611) (lf 9150422829054728552500) (lf 102814874558611) (lf 102814874558611)) (node (lf 13758931139) (lf 1130512371275055172) (lf 13758931139) (lf 13758931139)) (lf 135805189808295) (lf 3457393)) (node (node (lf 12148056227) (lf 131953878499386) (lf 12148056227) (lf 12148056227)) (node (lf 7449731143) (lf 8560262104693537964044) (lf 7449731143) (lf 7449731143)) (lf 13577312605488510992464) (lf 9150449835259330035736))) (node (node (node (lf 112710479126669) (lf 123156845821996) (lf 112710479126669) (lf 112710479126669)) (node (lf 3959857203) (lf 9150666047623862812768) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 8781623070961850581072) (lf 53332287348821) (lf 53332287348821)) (lf 3219847)) (node (node (lf 99516071190661) (lf 9150395803058917769260) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094074909) (lf 138001863180320) (lf 4094074909) (lf 4094074909)) (lf 123709890961617) (lf 3350935)) (node (node (lf 121506572230797) (lf 8486421107193269551156) (lf 121506572230797) (lf 121506572230797)) (node (lf 117661570228418) (lf 1130534363252768862) (lf 117661570228418) (lf 117661570228418)) (lf 136355549880550) (lf 3219847)) (node (node (lf 15436529831) (lf 131954281152576) (lf 15436529831) (lf 15436529831)) (node (lf 12396644407632502292496) (lf 7969786154746709934100) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 958563) (lf 100066027552796)))) (node (node (node (node (lf 548899) (lf 7822230220953321111580) (lf 548899) (lf 548899)) (node (lf 90673421238059478307651620) (lf 117661435084876) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14430150867) (lf 1071961172301299744) (lf 14430150867) (lf 14430150867)) (lf 958549)) (node (node (lf 1695903) (lf 123157516910646) (lf 1695903) (lf 1695903)) (node (lf 12148048020) (lf 1130525561388253192) (lf 12148048020) (lf 12148048020)) (lf 1117015867454570708) (lf 3244303)) (node (node (lf 14429905055) (lf 116559775957036) (lf 14429905055) (lf 14429905055)) (node (lf 4362592289) (lf 1130517866820010022) (lf 4362592289) (lf 4362592289)) (lf 15906414757) (lf 3391829)) (node (node (lf 53328528793629) (lf 8486367065097252634678) (lf 53328528793629) (lf 53328528793629)) (node (lf 12249124497688531386380) (lf 7010429357724455305228) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175177933) (lf 94568200896536))) (node (node (node (lf 4630618117) (lf 7822284264148849655836) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 131956831289446) (lf 3288719403) (lf 3288719403)) (node (lf 119311307415701) (lf 7969885246033140170794) (lf 119311307415701) (lf 119311307415701)) (lf 16577781943)) (node (node (lf 11879456905) (lf 126456722931776) (lf 11879456905) (lf 11879456905)) (node (lf 8120623129) (lf 1130525561656688652) (lf 8120623129) (lf 8120623129)) (lf 14832803997) (lf 3162407)) (node (node (lf 14563877001) (lf 9150548925446248644652) (lf 14563877001) (lf 14563877001)) (node (lf 13624713411) (lf 1130517867491098672) (lf 13624713411) (lf 13624713411)) (lf 128108608643239) (lf 3457383)) (node (node (lf 11476967587) (lf 9150593966940080570422) (lf 11476967587) (lf 11476967587)) (node (lf 8707854109071898132620) (lf 882782497342226444) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16108085478) (lf 7896017195049270280216))) (node (node (node (lf 145137145610249) (lf 9150593952646429409308) (lf 145137145610249) (lf 145137145610249)) (node (lf 11216124835161333678096) (lf 9150548947436481200212) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14967054551) (lf 7969930293024530235454) (lf 14967054551) (lf 14967054551)) (lf 2056429)) (node (node (lf 46732801155093) (lf 136353804124246) (lf 46732801155093) (lf 46732801155093)) (node (lf 1126004372998078634) (lf 1130511268944838682) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 123160269275294) (lf 3391797)) (node (node (lf 102265051635858) (lf 8486367063997741006900) (lf 102265051635858) (lf 102265051635858)) (node (lf 13758931077) (lf 1130517868967493702) (lf 13758931077) (lf 13758931077)) (lf 9076843046387410583718) (lf 3391859)) (node (node (lf 12148056197) (lf 8265096210403906191418) (lf 12148056197) (lf 12148056197)) (node (lf 14966989007) (lf 6125012668180596998164) (lf 14966989007) (lf 14966989007)) (lf 132507192074449) (lf 123155503644696))) (node (node (node (lf 112711552835717) (lf 102266661453876) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148170915) (lf 138002266234954) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348761) (lf 8781650096957661364312) (lf 53332287348761) (lf 53332287348761)) (lf 3350935)) (node (node (lf 117108525670533) (lf 8264961094718503436332) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592311) (lf 138003608223776) (lf 4362592311) (lf 4362592311)) (lf 123709958062288) (lf 3195205)) (node (node (lf 120956816408716) (lf 8855392017465150701620) (lf 120956816408716) (lf 120956816408716)) (node (lf 1035945575865442498) (lf 5682263782215928414216) (lf 1035945575865442498) (lf 1035945575865442498)) (lf 7449894987) (lf 3441021)) (node (node (lf 32438747488291) (lf 8486421113790339317824) (lf 32438747488291) (lf 32438747488291)) (node (lf 123709085573325) (lf 8781623037976501747732) (lf 123709085573325) (lf 123709085573325)) (lf 974899) (lf 112160655638556)))) (node (node (node (node (lf 1597573) (lf 9150395794262824747036) (lf 1597573) (lf 1597573)) (node (lf 97318390292621) (lf 117661971955796) (lf 97318390292621) (lf 97318390292621)) (node (lf 14430134419) (lf 1044953867785797664) (lf 14430134419) (lf 14430134419)) (lf 8121147495)) (node (node (lf 2214731789) (lf 105565599039546) (lf 2214731789) (lf 2214731789)) (node (lf 105015642841255) (lf 1130484879725854732) (lf 105015642841255) (lf 105015642841255)) (lf 1117015867454554264) (lf 3227925)) (node (node (lf 117659959279768) (lf 131952938975276) (lf 117659959279768) (lf 117659959279768)) (node (lf 11806208975238779502624) (lf 1130507971483648042) (lf 11806208975238779502624) (lf 11806208975238779502624)) (lf 129757540286628) (lf 3359063)) (node (node (lf 53330676293661) (lf 117659958689846) (lf 53330676293661) (lf 53330676293661)) (node (lf 121510062301387) (lf 7674512144379207122956) (lf 121510062301387) (lf 121510062301387)) (lf 15906480301) (lf 1245208))) (node (node (node (lf 13221568645) (lf 131951865233436) (lf 13221568645) (lf 13221568645)) (node (lf 3154468903) (lf 8486457149184428113996) (lf 3154468903) (lf 3154468903)) (node (lf 972894631594852500) (lf 7674701315354766327856) (lf 972894631594852500) (lf 972894631594852500)) (lf 8121147497)) (node (node (lf 1812111379) (lf 1736788) (lf 1812111379) (lf 1812111379)) (node (lf 8120705049) (lf 1130493676355878932) (lf 8120705049) (lf 8120705049)) (lf 6510338135) (lf 3309863)) (node (node (lf 2080612379) (lf 9150666019036560490540) (lf 2080612379) (lf 2080612379)) (node (lf 14161600707) (lf 1130511271360757822) (lf 14161600707) (lf 14161600707)) (lf 135805324288199) (lf 3359083)) (node (node (lf 12013854883) (lf 7896071256936496496698) (lf 12013854883) (lf 12013854883)) (node (lf 5436465227) (lf 7969759128750899150860) (lf 5436465227) (lf 5436465227)) (lf 16040902862) (lf 9150395792063801491480))) (node (node (node (lf 10201669764) (lf 98967589650476) (lf 10201669764) (lf 10201669764)) (node (lf 132504104607889) (lf 8855473099850629562452) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038163) (lf 8560262135479863541828) (lf 14967038163) (lf 14967038163)) (lf 7986864191)) (node (node (lf 99516071190675) (lf 136354877866086) (lf 99516071190675) (lf 99516071190675)) (node (lf 4362575931) (lf 1130525562596212762) (lf 4362575931) (lf 4362575931)) (lf 53332690018337) (lf 3359035)) (node (node (lf 18143888236557) (lf 116560312827956) (lf 18143888236557) (lf 18143888236557)) (node (lf 1468220762757849154) (lf 1130517869235929162) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 66528037642343) (lf 3252619)) (node (node (lf 1324114368627269666) (lf 9150548933142830039098) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 16040714443) (lf 747678904554356756) (lf 16040714443) (lf 16040714443)) (lf 132507057856689) (lf 8265060162915189489688))) (node (node (node (lf 918828891648401540) (lf 116560312827956) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282388627) (lf 1130488177992351752) (lf 12282388627) (lf 12282388627)) (lf 66526426865689) (lf 3211529)) (node (node (lf 7822122132367603810436) (lf 7822257251347178405932) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 106115691405495) (lf 1130496975964553252) (lf 106115691405495) (lf 106115691405495)) (lf 1892579) (lf 3260743)) (node (node (lf 2214846491) (lf 8855401024664405458996) (lf 2214846491) (lf 2214846491)) (node (lf 647243) (lf 7969930263337716285448) (lf 647243) (lf 647243)) (lf 1630363545496207402) (lf 3359103)) (node (node (lf 102266125508770) (lf 8855392024062220468288) (lf 102266125508770) (lf 102266125508770)) (node (lf 123709085556881) (lf 972862187813208090) (lf 123709085556881) (lf 123709085556881)) (lf 2056439) (lf 131951865233436)))) (node (node (node (node (lf 106663500726404) (lf 102265050841116) (lf 106663500726404) (lf 106663500726404)) (node (lf 130304007577765) (lf 136353669906516) (lf 130304007577765) (lf 130304007577765)) (node (lf 12544308434414017740820) (lf 7969786163542802956324) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 974935)) (node (node (lf 3288473609) (lf 126456320278586) (lf 3288473609) (lf 3288473609)) (node (lf 16577454263) (lf 1130494775330652172) (lf 16577454263) (lf 16577454263)) (lf 190221820510234) (lf 3490077)) (node (node (lf 1677893641) (lf 8265060173910305767468) (lf 1677893641) (lf 1677893641)) (node (lf 12953567408) (lf 1130517867088445482) (lf 12953567408) (lf 12953567408)) (lf 61029942616135) (lf 3391835)) (node (node (lf 87046201075363972919820304) (lf 7822338321638029361206) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 121509793849485) (lf 8781316788803793485836) (lf 121509793849485) (lf 121509793849485)) (lf 7584211023) (lf 123155503644696))) (node (node (node (lf 11074183301) (lf 7896161312436369653788) (lf 11074183301) (lf 11074183301)) (node (lf 7449468967) (lf 8855446073854818779212) (lf 7449468967) (lf 7449468967)) (node (lf 52232775721031) (lf 7969885249331675054128) (lf 52232775721031) (lf 52232775721031)) (lf 16712122600)) (node (node (lf 14161191059) (lf 1966192) (lf 14161191059) (lf 14161191059)) (node (lf 34638576115755) (lf 1130525562193559572) (lf 34638576115755) (lf 34638576115755)) (lf 6510338079) (lf 3309867)) (node (node (lf 3959644179) (lf 102266661453876) (lf 3959644179) (lf 3959644179)) (node (lf 8338874188302428700867) (lf 1130522266477199422) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 127008828350631) (lf 3506539)) (node (node (lf 8338730055520019054755) (lf 9150449853951027707962) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5302214727) (lf 7969885229540465754124) (lf 5302214727) (lf 5302214727)) (lf 62129856716849) (lf 105563317338136))) (node (node (node (lf 9887652997286160605188) (lf 1409068) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 1080969475564863632) (lf 8855446079352376918102) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16577716439) (lf 8781695123058330501190) (lf 16577716439) (lf 16577716439)) (lf 210014640521278)) (node (node (lf 117110136283283) (lf 7527082324569524437036) (lf 117110136283283) (lf 117110136283283)) (node (lf 4362575925) (lf 137999849668640) (lf 4362575925) (lf 4362575925)) (lf 1585320401457315872) (lf 3506491)) (node (node (lf 10478020867438799962132) (lf 131953475846196) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 12027736550504854511682) (lf 1130525566220091472) (lf 12027736550504854511682) (lf 12027736550504854511682)) (lf 16175145191) (lf 3449251)) (node (node (lf 127005875298467) (lf 112163071557696) (lf 127005875298467) (lf 127005875298467)) (node (lf 8781650092566125297862) (lf 972858889278324756) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1085498367919587504) (lf 8265105198911463276568))) (node (node (node (lf 385041) (lf 131953475846196) (lf 385041) (lf 385041)) (node (lf 3557187605) (lf 1130496974085505032) (lf 3557187605) (lf 3557187605)) (lf 119311441764505) (lf 3326217)) (node (node (lf 7822230220957885309060) (lf 105564659515436) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105565935583414) (lf 1130525563267301412) (lf 105565935583414) (lf 105565935583414)) (lf 15504007331) (lf 3391821)) (node (node (lf 6375596059) (lf 8855473082258443518004) (lf 6375596059) (lf 6375596059)) (node (lf 113263389532354) (lf 8781650052977196253192) (lf 113263389532354) (lf 113263389532354)) (lf 1941613) (lf 3473791)) (node (node (lf 12483649698) (lf 8855401031261475225664) (lf 12483649698) (lf 12483649698)) (node (lf 1008921229322190992) (lf 1071946878649925664) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2056419) (lf 7084324429206577840156))))) (node (node (node (node (node (lf 548869) (lf 6862999529118679597084) (lf 548869) (lf 548869)) (node (lf 24741897609229) (lf 8855473088855513284672) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839167571) (lf 936853181466918944) (lf 5839167571) (lf 5839167571)) (lf 1728691)) (node (node (lf 1216014783430770704) (lf 112162400469046) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12148162724) (lf 1130514566271811592) (lf 12148162724) (lf 12148162724)) (lf 123709622493337) (lf 3293453)) (node (node (lf 14429905049) (lf 8855301941074556616748) (lf 14429905049) (lf 14429905049)) (node (lf 4362592317) (lf 1130511269750145062) (lf 4362592317) (lf 4362592317)) (lf 15906709701) (lf 3293521)) (node (node (lf 1564831) (lf 8264979114614571089974) (lf 1564831) (lf 1564831)) (node (lf 44535388921925) (lf 6124985642184786214924) (lf 44535388921925) (lf 44535388921925)) (lf 7584194605) (lf 8486204919017992585240))) (node (node (node (lf 4630585349) (lf 8486340029205837201436) (lf 4630585349) (lf 4630585349)) (node (lf 1062946280693907596) (lf 126458870415456) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510330785941) (lf 7010555475006696325162) (lf 121510330785941) (lf 121510330785941)) (lf 16712130775)) (node (node (lf 9731940489) (lf 116561118134336) (lf 9731940489) (lf 9731940489)) (node (lf 8120623157) (lf 1130512367516958732) (lf 8120623157) (lf 8120623157)) (lf 15101305037) (lf 3277089)) (node (node (lf 5972893705) (lf 8855392013067104190508) (lf 5972893705) (lf 5972893705)) (node (lf 5570617411) (lf 1130511270421233712) (lf 5570617411) (lf 5570617411)) (lf 65428391780391) (lf 3408225)) (node (node (lf 3422855203) (lf 8486457137089800208438) (lf 3422855203) (lf 3422855203)) (node (lf 8707854109071898132676) (lf 7969687071156861091852) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 909359) (lf 7527046284777389129752))) (node (node (node (lf 1188963496839159812) (lf 8265105201110486532124) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11215908654132681342992) (lf 8265105231896812109908) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 119311441748167) (lf 8781650074967428808752) (lf 119311441748167) (lf 119311441748167)) (lf 958525)) (node (node (lf 1220629) (lf 117661971955796) (lf 1220629) (lf 1220629)) (node (lf 11584825526706189451290) (lf 1130496975293464602) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 123160269340878) (lf 3244337)) (node (node (lf 837756402579759250) (lf 105565196386356) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 14295802051) (lf 1130517868833275972) (lf 14295802051) (lf 14295802051)) (lf 9076870068535266394310) (lf 3482023)) (node (node (lf 99517413499013) (lf 136351925076026) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 8781623033578455236620) (lf 7449862223) (lf 7449862223)) (lf 13577312605488510992432) (lf 112160387203096))) (node (node (node (lf 112711552868493) (lf 131952938975276) (lf 112711552868493) (lf 112711552868493)) (node (lf 3959873587) (lf 9150666050922397696102) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8781650092559614853200) (lf 66526426882133) (lf 66526426882133)) (lf 3227907)) (node (node (lf 117108257235077) (lf 100067101294636) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094009373) (lf 138001997414432) (lf 4094009373) (lf 4094009373)) (lf 1013431976714764496) (lf 3522881)) (node (node (lf 121506572181645) (lf 9150503893848021368884) (lf 121506572181645) (lf 121506572181645)) (node (lf 126457663250626) (lf 5460866824533992112136) (lf 126457663250626) (lf 126457663250626)) (lf 7449976931) (lf 3375485)) (node (node (lf 126456052375714) (lf 136352327729216) (lf 126456052375714) (lf 126456052375714)) (node (lf 12396716465226540220432) (lf 7969885233938512265236) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 958547) (lf 102265050841116)))) (node (node (node (node (lf 1161964990027153412) (lf 8264952078723155656732) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 90673421238057828838834188) (lf 123158993305676) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14295916739) (lf 972886377069330464) (lf 14295916739) (lf 14295916739)) (lf 958517)) (node (node (lf 13825720464) (lf 126456051843126) (lf 13825720464) (lf 13825720464)) (node (lf 1499191) (lf 1130531058946473992) (lf 1499191) (lf 1499191)) (lf 1008925627905638552) (lf 3260687)) (node (node (lf 100066162573458) (lf 117659287601196) (lf 100066162573458) (lf 100066162573458)) (node (lf 35738356162593) (lf 1130525563401519142) (lf 35738356162593) (lf 35738356162593)) (lf 129757943185604) (lf 3424597)) (node (node (lf 35736342732825) (lf 9150449851752004452406) (lf 35736342732825) (lf 35736342732825)) (node (lf 12249124496039062568972) (lf 7231790286609372577804) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 16175177901) (lf 100065759117336))) (node (node (node (lf 9463472261) (lf 116558702215196) (lf 9463472261) (lf 9463472261)) (node (lf 3288719399) (lf 136354877866086) (lf 3288719399) (lf 3288719399)) (node (lf 121510330671253) (lf 8191327239711350259754) (lf 121510330671253) (lf 121510330671253)) (lf 16577650871)) (node (node (lf 14026940553) (lf 131954281152576) (lf 14026940553) (lf 14026940553)) (node (lf 4362510361) (lf 1130534357749841932) (lf 4362510361) (lf 4362510361)) (lf 14832738461) (lf 3211559)) (node (node (lf 119307280490633) (lf 8855446056262632734764) (lf 119307280490633) (lf 119307280490633)) (node (lf 14161584323) (lf 1130525564072607792) (lf 14161584323) (lf 14161584323)) (lf 135805726957799) (lf 3228009)) (node (node (lf 12013838499) (lf 105565599039546) (lf 12013838499) (lf 12013838499)) (node (lf 8707854107422429315212) (lf 936825693675978764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 131957436235982) (lf 8264952076524132401176))) (node (node (node (lf 83572548509828) (lf 8855473069064303984668) (lf 83572548509828) (lf 83572548509828)) (node (lf 106114751766673) (lf 8486511196778003169364) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 8191327250706466537534) (lf 135804250415303) (lf 135804250415303)) (lf 2056413)) (node (node (lf 46732801187861) (lf 126458870415456) (lf 46732801187861) (lf 46732801187861)) (node (lf 1126004372998078618) (lf 1130512368456482842) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 122609909481630) (lf 3424565)) (node (node (lf 102265185853586) (lf 8855301945472603127860) (lf 102265185853586) (lf 102265185853586)) (node (lf 14295801989) (lf 1130522267014070342) (lf 14295801989) (lf 14295801989)) (lf 9076870068535266164902) (lf 3424627)) (node (node (lf 810742502000967812) (lf 8486457139288823463994) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 16040730831) (lf 7231817312605183361044) (lf 16040730831) (lf 16040730831)) (lf 132507192074417) (lf 126454038577176))) (node (node (node (lf 112711552966797) (lf 105565196386356) (lf 112711552966797) (lf 112711552966797)) (node (lf 12148170899) (lf 138003608412254) (lf 12148170899) (lf 12148170899)) (node (lf 66526426882073) (lf 8781695132953935151192) (lf 66526426882073) (lf 66526426882073)) (lf 3482023)) (node (node (lf 117110136348821) (lf 8855256905078282829868) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362592287) (lf 138004279394336) (lf 4362592287) (lf 4362592287)) (lf 123709823844560) (lf 3162439)) (node (node (lf 990878240020267148) (lf 9150539922645040398388) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1663051) (lf 666607513789169672) (lf 1663051) (lf 1663051)) (lf 7449698347) (lf 3473789)) (node (node (lf 3959808043) (lf 7896161332227578953792) (lf 3959808043) (lf 3959808043)) (node (lf 132505178595533) (lf 738675003700281370) (lf 132505178595533) (lf 132505178595533)) (lf 811091) (lf 116558702215196)))) (node (node (node (node (lf 1335443) (lf 6863008536317934354460) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 123159530176596) (lf 130304007577771) (lf 130304007577771)) (node (lf 963886882651390098) (lf 1071975465952673824) (lf 963886882651390098) (lf 963886882651390098)) (lf 8121147479)) (node (node (lf 3288473613) (lf 1523770) (lf 3288473613) (lf 3288473613)) (node (lf 12819292339) (lf 1130488178260787212) (lf 12819292339) (lf 12819292339)) (lf 6375956507) (lf 3195163)) (node (node (lf 117659959279762) (lf 136350985551916) (lf 117659959279762) (lf 117659959279762)) (node (lf 12953567408) (lf 1130511270018580522) (lf 12953567408) (lf 12953567408)) (lf 129757942939812) (lf 3424599)) (node (node (lf 53330676293657) (lf 123157516910646) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912724082829) (lf 7969660049559096819724) (lf 114912724082829) (lf 114912724082829)) (lf 1957999) (lf 112160387203096))) (node (node (node (lf 10000375941) (lf 136349911810076) (lf 10000375941) (lf 10000375941)) (node (lf 4228243499) (lf 8855392030659290234956) (lf 4228243499) (lf 4228243499)) (node (lf 990909030104334484) (lf 7969849220534656024624) (lf 990909030104334484) (lf 990909030104334484)) (lf 8121032793)) (node (node (lf 1220755) (lf 1753174) (lf 1220755) (lf 1220755)) (node (lf 1405158271735988248) (lf 1130494775867523092) (lf 1405158271735988248) (lf 1405158271735988248)) (lf 794719) (lf 3326247)) (node (node (lf 1946378259) (lf 100067638165556) (lf 1946378259) (lf 1946378259)) (node (lf 15235342531) (lf 1130512370872401982) (lf 15235342531) (lf 15235342531)) (lf 128108608413863) (lf 3391851)) (node (node (lf 15235080355) (lf 8265006138411358617658) (lf 15235080355) (lf 15235080355)) (node (lf 5436465223) (lf 7010555458514021908492) (lf 5436465223) (lf 5436465223)) (lf 1974385) (lf 102264782405656))) (node (node (node (lf 10201727113) (lf 100067101294636) (lf 10201727113) (lf 10201727113)) (node (lf 105564995944592) (lf 9150621005030519259220) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134471) (lf 8781695121958818873412) (lf 14430134471) (lf 14430134471)) (lf 7449862207)) (node (node (lf 117108257235091) (lf 136355548954736) (lf 117108257235091) (lf 117108257235091)) (node (lf 4094124085) (lf 1130531060154433562) (lf 4094124085) (lf 4094124085)) (lf 53332689952801) (lf 3391803)) (node (node (lf 15944730714125) (lf 117659824472116) (lf 15944730714125) (lf 15944730714125)) (node (lf 1468229558850871362) (lf 1130525565817438282) (lf 1468229558850871362) (lf 1468229558850871362)) (lf 197919610052710) (lf 3375481)) (node (node (lf 1324114369164140578) (lf 8486511182484352008250) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 14966972615) (lf 792714901499150356) (lf 14966972615) (lf 14966972615)) (lf 132507057660081) (lf 8486457120597125791768))) (node (node (node (lf 918828892453732493) (lf 117659824472116) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12550824099) (lf 137997836353544) (lf 12550824099) (lf 12550824099)) (lf 66526963769369) (lf 3227913)) (node (node (lf 7822230220957885309074) (lf 8264979109117012951084) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 106115691405471) (lf 1130512369127571492) (lf 106115691405471) (lf 106115691405471)) (lf 1859779) (lf 3293511)) (node (node (lf 4228128799) (lf 8486511179185817124916) (lf 4228128799) (lf 4228128799)) (node (lf 614467) (lf 8781587002582412951560) (lf 614467) (lf 614467)) (lf 1630363545496010794) (lf 3383707)) (node (node (lf 11544125602) (lf 9150539929242110165056) (lf 11544125602) (lf 11544125602)) (node (lf 132505178579089) (lf 7969885237237047148570) (lf 132505178579089) (lf 132505178579089)) (lf 2023651) (lf 136349911810076)))) (node (node (node (node (lf 1089541) (lf 7527109337371195686940) (lf 1089541) (lf 1089541)) (node (lf 130304007577741) (lf 123159664394326) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308436063486509076) (lf 7969930278730879074340) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 974903)) (node (node (lf 5435957257) (lf 131953878499386) (lf 5435957257) (lf 5435957257)) (node (lf 16577388711) (lf 1130496974353940492) (lf 16577388711) (lf 16577388711)) (lf 190221820444698) (lf 3522845)) (node (node (lf 5972893717) (lf 8486421102795223040044) (lf 5972893717) (lf 5972893717)) (node (lf 1581232) (lf 972870985852846122) (lf 1581232) (lf 1581232)) (lf 61029942616103) (lf 3440987)) (node (node (lf 87046201075363972919787536) (lf 8265060179407863906358) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 121510062301381) (lf 6051225687487578062860) (lf 121510062301381) (lf 121510062301381)) (lf 7584211047) (lf 126454038577176))) (node (node (node (lf 13221666949) (lf 8265096193911231774748) (lf 13221666949) (lf 13221666949)) (node (lf 7449600047) (lf 9150593979034708475980) (lf 7449600047) (lf 7449600047)) (node (lf 52232641470535) (lf 7969930285327948841008) (lf 52232641470535) (lf 52232641470535)) (lf 16712122584)) (node (node (lf 1269907) (lf 2031736) (lf 1269907) (lf 1269907)) (node (lf 34638576115739) (lf 1130534358286712852) (lf 34638576115739) (lf 34638576115739)) (lf 778327) (lf 3457325)) (node (node (lf 10404224882845128286226) (lf 7822257255745224917044) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1613893) (lf 1130525565012131902) (lf 1613893) (lf 1613893)) (lf 135805726941383) (lf 3285391)) (node (node (lf 1351717) (lf 112162668904506) (lf 1351717) (lf 1351717)) (node (lf 6375989323) (lf 7969930265536739541004) (lf 6375989323) (lf 6375989323)) (lf 62129722695761) (lf 7822284261949826400280))) (node (node (node (lf 9887797112474236461060) (lf 112161729380396) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 131954281685136) (lf 9150593984532266614870) (lf 131954281685136) (lf 131954281685136)) (node (lf 16577650887) (lf 8781623067663315697738) (lf 16577650887) (lf 16577650887)) (lf 210014103650366)) (node (node (lf 86321931657349) (lf 7822230229749414133804) (lf 86321931657349) (lf 86321931657349)) (node (lf 4362575917) (lf 138000118136864) (lf 4362575917) (lf 4362575917)) (lf 123710025212121) (lf 3162431)) (node (node (lf 10478020867438799912972) (lf 136351522422836) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 127007486173379) (lf 1130534362313244752) (lf 127007486173379) (lf 127007486173379)) (lf 16712016103) (lf 3473785)) (node (node (lf 12215181474) (lf 116561118134336) (lf 12215181474) (lf 12215181474)) (node (lf 1712209) (lf 1071938082556870676) (lf 1712209) (lf 1712209)) (lf 1085498367919390896) (lf 8486466127796380549144))) (node (node (node (lf 647185) (lf 136351522422836) (lf 647185) (lf 647185)) (node (lf 4094074901) (lf 1130500272620437512) (lf 4094074901) (lf 4094074901)) (lf 136904298930391) (lf 3178765)) (node (node (lf 12282175635) (lf 7527136367765052981292) (lf 12282175635) (lf 12282175635)) (node (lf 105565935583390) (lf 1130534359360454692) (lf 105565935583390) (lf 105565935583390)) (lf 15638225093) (lf 3457357)) (node (node (lf 6375858207) (lf 9150620987438333214772) (lf 6375858207) (lf 6375858207)) (node (lf 13826097355) (lf 8781695088973470040072) (lf 13826097355) (lf 13826097355)) (lf 925805) (lf 3506559)) (node (node (lf 1417261) (lf 9150548936441364922432) (lf 1417261) (lf 1417261)) (node (lf 1080978823360118928) (lf 855780690384781344) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 2056403) (lf 94568469331996))))) (node (node (node (node (node (lf 286739) (lf 7084360458003596869660) (lf 286739) (lf 286739)) (node (lf 26941055082509) (lf 9150620994035402981440) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 972881979022753824) (lf 696403) (lf 696403)) (lf 1126035161941164210)) (node (node (lf 1302673) (lf 116560447045686) (lf 1302673) (lf 1302673)) (node (lf 12148162708) (lf 1130517864806744072) (lf 12148162708) (lf 12148162708)) (lf 136903762026649) (lf 3162383)) (node (node (lf 12282224787) (lf 9150449846254446313516) (lf 12282224787) (lf 12282224787)) (node (lf 35738356260913) (lf 1130512369261789222) (lf 35738356260913) (lf 35738356260913)) (lf 15906709669) (lf 3342673)) (node (node (lf 1826975) (lf 9150422830154240180278) (lf 1826975) (lf 1826975)) (node (lf 44535388921869) (lf 6272559594774731063308) (lf 44535388921869) (lf 44535388921869)) (lf 7315497005) (lf 8855139800492854706200))) (node (node (node (lf 1409392645) (lf 9150422815860589019164) (lf 1409392645) (lf 1409392645)) (node (lf 1062944631225090188) (lf 131956428636256) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 117112149942421) (lf 7969786166841337839658) (lf 117112149942421) (lf 117112149942421)) (lf 16712130743)) (node (node (lf 11879456909) (lf 117660629778496) (lf 11879456909) (lf 11879456909)) (node (lf 4362526745) (lf 1130514566540247052) (lf 4362526745) (lf 4362526745)) (lf 15101304989) (lf 3178789)) (node (node (lf 10268876937) (lf 9150539918246993887276) (lf 10268876937) (lf 10268876937)) (node (lf 6644359235) (lf 1130512369932877872) (lf 6644359235) (lf 6644359235)) (lf 61029808136231) (lf 3490145)) (node (node (lf 2886000675) (lf 8265105215404137693238) (lf 2886000675) (lf 2886000675)) (node (lf 8117504253868195217548) (lf 738667307118886924) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192058063) (lf 8264916047727113371672))) (node (node (node (lf 1188963496839159812) (lf 8486466129995403804700) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 11216124826914795126800) (lf 8486466160781729382484) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14564384979) (lf 8781695110963702595632) (lf 14564384979) (lf 14564384979)) (lf 892989)) (node (node (lf 29139004497941) (lf 136353669906516) (lf 29139004497941) (lf 29139004497941)) (node (lf 105015911276715) (lf 1130500273828397082) (lf 105015911276715) (lf 105015911276715)) (lf 1008928926440472734) (lf 3309873)) (node (node (lf 86871888846994) (lf 7527136372163099492404) (lf 86871888846994) (lf 86871888846994)) (node (lf 14295867589) (lf 1130534361507938372) (lf 14295867589) (lf 14295867589)) (lf 9076870068535266394278) (lf 3506545)) (node (node (lf 12148121765) (lf 8265060181606887161914) (lf 12148121765) (lf 12148121765)) (node (lf 14027448523) (lf 8781695091172493295628) (lf 14027448523) (lf 14027448523)) (lf 13577312605488510795824) (lf 116558433779736))) (node (node (node (lf 95118293049477) (lf 136350985551916) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282405043) (lf 16845283360) (lf 12282405043) (lf 12282405043)) (node (lf 48934106603545) (lf 8781695128555888640080) (lf 48934106603545) (lf 48934106603545)) (lf 3252619)) (node (node (lf 117110136316053) (lf 7527091331768779194412) (lf 117110136316053) (lf 117110136316053)) (node (lf 1564735) (lf 138002265882656) (lf 1564735) (lf 1564735)) (lf 123709958095064) (lf 3547567)) (node (node (lf 86321998758028) (lf 8265096207105371308084) (lf 86321998758028) (lf 86321998758028)) (node (lf 126458200121538) (lf 5682227753418909384712) (lf 126458200121538) (lf 126458200121538)) (lf 7449976907) (lf 3391869)) (node (node (lf 1400875) (lf 7822338327135587500096) (lf 1400875) (lf 1400875)) (node (lf 101553901350691461298487312) (lf 7969930269934786052116) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 974947) (lf 105563585773596)))) (node (node (node (node (lf 1204357) (lf 8486313007608072929308) (lf 1204357) (lf 1204357)) (node (lf 90673421238059478307602444) (lf 131955086458956) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14295916691) (lf 972891874627551264) (lf 14295916691) (lf 14295916691)) (lf 2023543)) (node (node (lf 1187857) (lf 131953610063926) (lf 1187857) (lf 1187857)) (node (lf 4228309031) (lf 1130534357481406472) (lf 4228309031) (lf 4228309031)) (lf 1117012018962530456) (lf 3293455)) (node (node (lf 117658348617874) (lf 123156845821996) (lf 117658348617874) (lf 117658348617874)) (node (lf 4362575905) (lf 1130534359494672422) (lf 4362575905) (lf 4362575905)) (lf 129757943185572) (lf 3490133)) (node (node (lf 53328528777241) (lf 112162400469046) (lf 53328528777241) (lf 53328528777241)) (node (lf 12249124497688531337228) (lf 7305577262904345001996) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 1941709) (lf 102264782405656))) (node (node (node (lf 10000343173) (lf 117658213859356) (lf 10000343173) (lf 10000343173)) (node (lf 4228259887) (lf 136355548954736) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217476) (lf 8560262121186212380714) (lf 990910679573217476) (lf 990910679573217476)) (lf 1117028512710705334)) (node (node (lf 14027202705) (lf 136352327729216) (lf 14027202705) (lf 14027202705)) (node (lf 8120705077) (lf 1130488178797658132) (lf 8120705077) (lf 8120705077)) (lf 1008927826794610844) (lf 3227943)) (node (node (lf 118757524668552) (lf 9150593961442522431532) (lf 118757524668552) (lf 118757524668552)) (node (lf 15235326147) (lf 1130531061630828592) (lf 15235326147) (lf 15235326147)) (lf 131407277777095) (lf 3309929)) (node (node (lf 15235063971) (lf 7527136375461634375738) (lf 15235063971) (lf 15235063971)) (node (lf 8707854109071898083468) (lf 972854491231813644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16108085454) (lf 8486313005409049673752))) (node (node (node (lf 83572548509828) (lf 9150620974244193681436) (lf 83572548509828) (lf 83572548509828)) (node (lf 132504104607917) (lf 8855446078252865290324) (lf 132504104607917) (lf 132504104607917)) (node (lf 14564384967) (lf 8560262132181328658494) (lf 14564384967) (lf 14564384967)) (lf 1941725)) (node (node (lf 83417800140907063963435012) (lf 136354475212896) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1126004372998013082) (lf 1130514567479771162) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 1843297) (lf 3522869)) (node (node (lf 1286173) (lf 9150449850652492824628) (lf 1286173) (lf 1286173)) (node (lf 954875284410613892) (lf 1130525565549002822) (lf 954875284410613892) (lf 954875284410613892)) (lf 9076870067985174806694) (lf 3473779)) (node (node (lf 1368103) (lf 9150539925943575281722) (lf 1368103) (lf 1368103)) (node (lf 13893198023) (lf 7969687075554907602964) (lf 13893198023) (lf 13893198023)) (lf 132507191877809) (lf 131951596797976))) (node (node (node (lf 774704907479523460) (lf 1474612) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 12550856883) (lf 1130480481410842632) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 8781695136252470034526) (lf 66526963769429) (lf 66526963769429)) (lf 3514795)) (node (node (lf 117110136283269) (lf 7084387488397454164012) (lf 117110136283269) (lf 117110136283269)) (node (lf 4228341815) (lf 138004682096672) (lf 4228341815) (lf 4228341815)) (lf 1859683) (lf 3211591)) (node (node (lf 120956816359564) (lf 8265105214304626065460) (lf 120956816359564) (lf 120956816359564)) (node (lf 5167996995) (lf 8781316786604770230280) (lf 5167996995) (lf 5167996995)) (lf 6644391979) (lf 3506557)) (node (node (lf 10994520702001000833058) (lf 8265096213702441074752) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 132506252353743) (lf 747682203089240090) (lf 132506252353743) (lf 132506252353743)) (lf 679987) (lf 117658213859356)))) (node (node (node (node (lf 1597587) (lf 100066027552796) (lf 1597587) (lf 1597587)) (node (lf 95119232770189) (lf 126458065109076) (lf 95119232770189) (lf 95119232770189)) (node (lf 12544308436063486623812) (lf 1071978764487606304) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 8121147447)) (node (node (lf 5435957261) (lf 116560715481146) (lf 5435957261) (lf 5435957261)) (node (lf 12282388647) (lf 137998104789004) (lf 12282388647) (lf 12282388647)) (lf 5570650139) (lf 3277083)) (node (node (lf 1253401) (lf 7822338316140471222316) (lf 1253401) (lf 1253401)) (node (lf 12953567408) (lf 1130512369530224682) (lf 12953567408) (lf 12953567408)) (lf 1892455) (lf 3490135)) (node (node (lf 87045020344130017658339344) (lf 131953610063926) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 121509793849541) (lf 8191020978444014092300) (lf 121509793849541) (lf 121509793849541)) (lf 7584211047) (lf 116558433779736))) (node (node (node (lf 11074117765) (lf 8265060165114212745244) (lf 11074117765) (lf 11074117765)) (node (lf 7449468971) (lf 9150539935839179931724) (lf 7449468971) (lf 7449468971)) (node (lf 990910679573102740) (lf 8191210149419573297200) (lf 990910679573102740) (lf 990910679573102740)) (lf 13872496543863466164312)) (node (node (lf 10403094675) (lf 1835104) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1130500273425743892) (lf 1531963) (lf 1531963)) (lf 6510338135) (lf 3162411)) (node (node (lf 3959660571) (lf 8855256909476329340980) (lf 3959660571) (lf 3959660571)) (node (lf 14161633475) (lf 1130514569895690302) (lf 14161633475) (lf 14161633475)) (lf 131407143526599) (lf 3441003)) (node (node (lf 12013887651) (lf 8486367067296275890234) (lf 12013887651) (lf 12013887651)) (node (lf 6376005711) (lf 7969786150348663422988) (lf 6376005711) (lf 6376005711)) (lf 62129856913489) (lf 7822257240352062128152))) (node (node (node (lf 1155085) (lf 102266124582956) (lf 1155085) (lf 1155085)) (node (lf 131954281685164) (lf 9150666041026793046100) (lf 131954281685164) (lf 131954281685164)) (node (lf 135804653068487) (lf 8191327255104513048646) (lf 135804653068487) (lf 135804653068487)) (lf 210014640652382)) (node (node (lf 99516339626131) (lf 6862999537914772619308) (lf 99516339626131) (lf 99516339626131)) (node (lf 4094124077) (lf 1130534358689366042) (lf 4094124077) (lf 4094124077)) (lf 53332287299617) (lf 3440955)) (node (node (lf 33537051025429) (lf 123157382692916) (lf 33537051025429) (lf 33537051025429)) (node (lf 1468229559387742274) (lf 1130531063375659082) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 1621361844068098150) (lf 3408249)) (node (node (lf 1324114369164197927) (lf 9150593969139103825978) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 16040714439) (lf 855765297221861396) (lf 16040714439) (lf 16040714439)) (lf 132506789224625) (lf 8855392002071987912728))) (node (node (node (lf 918828892453707908) (lf 123157382692916) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 12550824083) (lf 1130493675550572552) (lf 12550824083) (lf 12550824083)) (lf 123709622509781) (lf 3260681)) (node (node (lf 7822230218758660702340) (lf 8855274919476792344620) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 106115691372703) (lf 1130514568150859812) (lf 106115691372703) (lf 106115691372703)) (lf 1859747) (lf 3342663)) (node (node (lf 6375612447) (lf 8855446060660679245876) (lf 6375612447) (lf 6375612447)) (node (lf 113813212455107) (lf 8191327221019652587528) (lf 113813212455107) (lf 113813212455107)) (lf 1630362445313294378) (lf 3408255)) (node (node (lf 12483657899) (lf 8265105220901695832128) (lf 12483657899) (lf 12483657899)) (node (lf 132506252353681) (lf 8191327230915257237530) (lf 132506252353681) (lf 132506252353681)) (lf 2023635) (lf 6641602571436743295004)))) (node (node (node (node (lf 872488965) (lf 7822257242551085383708) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 126458199326806) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311307530437) (lf 8560262117887677497380) (lf 119311307530437) (lf 119311307530437)) (lf 7986798647)) (node (node (lf 3288604689) (lf 136351925076026) (lf 3288604689) (lf 3288604689)) (node (lf 1107989974220161190) (lf 1130500272888872972) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 190221015138330) (lf 3178785)) (node (node (lf 2214797321) (lf 8855355984270085161004) (lf 2214797321) (lf 2214797321)) (node (lf 1597507) (lf 1130525563669954602) (lf 1597507) (lf 1597507)) (lf 65427989127239) (lf 3473755)) (node (node (lf 1335331) (lf 8486421108292781178934) (lf 1335331) (lf 1335331)) (node (lf 130306155323589) (lf 6125012663782550487052) (lf 130306155323589) (lf 130306155323589)) (lf 7584210991) (lf 131951596797976))) (node (node (node (lf 13221798021) (lf 8486457122796149047324) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 8855473095452583051340) (lf 1450033) (lf 1450033)) (node (lf 65427317907527) (lf 8191327243009885143088) (lf 65427317907527) (lf 65427317907527)) (lf 136905708339416)) (node (node (lf 1466515) (lf 117661435084876) (lf 1466515) (lf 1466515)) (node (lf 34638576050203) (lf 137999044313114) (lf 34638576050203) (lf 34638576050203)) (lf 778319) (lf 3522861)) (node (node (lf 87421711769747) (lf 8264979113515059462196) (lf 87421711769747) (lf 87421711769747)) (node (lf 1459208065340948484) (lf 1130531062570352702) (lf 1459208065340948484) (lf 1459208065340948484)) (lf 135805726941351) (lf 3375473)) (node (node (lf 1315075282931302404) (lf 116560715481146) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7449731147) (lf 8781587004781436207116) (lf 7449731147) (lf 7449731147)) (lf 62129722499121) (lf 7896071238244798824472))) (node (node (node (lf 9887797121270329483268) (lf 116559775957036) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1466419) (lf 8855473106447699329120) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 8191327260602071187536) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3187075)) (node (node (lf 99516339658901) (lf 8264952087519248678956) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362575901) (lf 138000520839200) (lf 4362575901) (lf 4362575901)) (lf 123710025212113) (lf 3277119)) (node (node (lf 86322065875085) (lf 7822338320538517733428) (lf 86322065875085) (lf 86322065875085)) (node (lf 127008023044291) (lf 999917872384557144) (lf 127008023044291) (lf 127008023044291)) (lf 136905372803303) (lf 3506553)) (node (node (lf 15436406946) (lf 117660629778496) (lf 15436406946) (lf 15436406946)) (node (lf 62128917192781) (lf 8781388850795878055956) (lf 62128917192781) (lf 62128917192781)) (lf 1085498367650955440) (lf 94568469331996))) (node (node (node (lf 385055) (lf 102266795671606) (lf 385055) (lf 385055)) (node (lf 3557072917) (lf 1130507969201946632) (lf 3557072917) (lf 3557072917)) (lf 123709622509721) (lf 3195149)) (node (node (lf 14429659283) (lf 7822284272944942678060) (lf 14429659283) (lf 14429659283)) (node (lf 105565935550622) (lf 1130496976098770982) (lf 105565935550622) (lf 105565935550622)) (lf 15638225061) (lf 3178833)) (node (node (lf 1302683) (lf 9150666023434607001652) (lf 1302683) (lf 1302683)) (node (lf 13691871426) (lf 5682263784414951669772) (lf 13691871426) (lf 13691871426)) (lf 893005) (lf 3539327)) (node (node (lf 26941055131685) (lf 8486511185782886891584) (lf 26941055131685) (lf 26941055131685)) (node (lf 1080987069898670224) (lf 972874282441244704) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 2056371) (lf 7822194192156302082076))))))
set_option maxRecDepth 524288 in
private def p33408 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf1c6ad4dd3877e0f0c5a446699ba636e43598d8d0cd22a1437a8db69ba715b45844dd18dee19ae042866b0d21363635586b30cbe19a433886f51b19373e3338dcd8d1602126e5cd830462190c5628b17163629ec1e185bb13b204e46e4c0850d0e1a2c32f86670ce21bc46c6cd8d0091371e1908dc5810a0d543458dc38ea61bc26e0c21703ed36fe35987230de936f61e884cc9b77067c0fd4db9834e074a6dbc32306a936d6293832306b536ce08b804e9b63149c1aa4daf802a07ea6d6c459099936ae1df83c3165233445934da999a22d3a6d3cacd19a22b3a6d2c031193d363e6c780849b4700c40284da1805e01326cfc3c701193676321831d05320bea502c5a11409366e1888ae49b332b746cbc56d15cd36562cc88ac9b271d4c3454d9180a229f26c7c68f04921b1e33486c69b1b00141aa4d838146026c5434d45808a02146a286708d2f1cf434b4d2f8c86021c6974d7b8c8607a42d0889a9ad7190c6b1c1b103f5354633186431aa20c040458189030207745b18ad700320e046bd4d518532198e3318d5115dd198e6b18afd161e06843318d831ad6190c6c68b3104262c841198d8f030a0c0414681d10d5e1d4c345808d076202126c7c66315de02640508a8f16ba00b464f4d8d9ac62bf458781a11ad607f46c68d8b013e2bba6c6cd83076234f4046818916c5362e1168643010a352c34583030cce0bec357828d03a1358e0c286631ad608643f04d619ac61aaa68dc7610d551f863218d2e8cc735ac32587e1044e06146b58d8915de2ab40fe864305fa0c0c68d8663029e054c6b48ad68cc7024c6a881970d42198c33f805b003a009c00f8abd1ac22a3a68dc1170232047c55e8a8f0076334a3f0cd6b1b12190c10881fb0022005400c8d6515ae1f8417e808b03120e0468d47e19aca2bf46b581fd0bfe0c0c1428aad00522bbc0498d510c9a2b5c0b5815300b61f8433f827f0cc62af435080f1022e065a6c4c64b1b0f190c1128d85845206ac0fd4d839ad6190c04382fd049a0c72656c38319a20e641ca8b51168e2d741da83211afe2d8c1e884cb099a133c21c8cac9b031d843764d7f876a05ec04286870d16197c33386ff0de20f8c25983529afb1d8c3444d6b830a35aa6bdc49516b135ce1158311013e35da6b5caef0c8635ec6b98d6b1a5d35ee57781170232047c55e8a8f005e0134698c6431a6135ce6af8b211ace0a645878233034e0a345778d510c8635cc04782fd060635ea6b9cd5f1642359c14c8b0f04662bbc6a88d731af135ee0e881970d561d8434f4d798c860bf40468303076235de0cb8d75810a351434f4d7395de19340498099155a2a3c0168d5300de35c60b48d6f824e013a6b6c02d00a135ae0a78d6915ae35040a980a7155935a632181489acf190c1804d658302345a6b1c7610ce135860938cd29abf190c0fb4d5d81422d726adc39506f9356633486b29aaf1ddc39ac7690e69355635980850cd21a3a6a9c6431a9935460b8864302e6353456b4d4f834e07426a6c0bd0299352e1228d49810a351e3608d458ec21a1a6a1c0a3048a1b0432f8687010a0ecc1da8d3a9a83053c0a88153157a2ab469fc03500dd34f61e083bd1a772d446688b589a5b34b40284d398352077269bc1a903bd34d63bd87438b8a19b633687429a67190c02880871a6302ac697c31d05f934b632585fb006200cc2894d2b80660142694c0a5009d349e308865918f731ec31b4d25896a1362691c0131a4300640e64d1f8066327a68ec0a500a1346e5ac8d19892a2d8a68bc6430299345632185b301160bf2689c4a9085d344623c863c9a1f06cc0da86068cdf19bc3af406380c60eba0adc13702b53436308865a9a1715ec32846cb8ed21b2a684c0df1a0f099c1434d0584e2006a681c6270c7933de67b84da9a03332400d4cff8c4a120431e4cfd8c3a196a67dc0df19f309a41434cf78e161da43924cf581c205a2679c40b08f612ac070843099e309a4677c0e7050d1d363a685f08e1b1d6c3864ced8c4618ea675c7210e521b6a38cc7750e3118e638c87750ea9157e2af863899d317c438e875b0e991c4e3ba871299cf190c16682cf04ea07d2366c75b0d993396129808c99c712b4031816a99c31884235844099bf12a42c78347074910063b987750e7d0fe61fc808908013376286864f085d336e0078017069d33660d681ab05a1335e1688cd5835607d2669c0ab009933461e78ccf86620e02666c6ab0ec21b02168c64305a11b763b086dc999709a41424cc9835a06bc3034cc7879e0d8a662ca8b19870f441c04cc18bb232fe1ec808c997b02ec20a4cbb894a0eaa65cc6230c7d32de1d983e6996b02d40794cb3894a0eba658c5930ca132be0558050995b0d4c1f18cab8dda32a63b086fe994f19342764ca587960ffc04384ca99472a1424a8a8a99430f24264c32906c91316264808b0989327e0568050993b0f241b24c9b815a013a64cc3c906c5325e20884130c0a0a1464ac1cb0386006a649c4ad0ca132461b8857f191f1264646c6490e32322e3ba8764991306c40f94c878afe0dc42ba420b84161af632486bd0e8a1db2642c5fd1907164c640c4a50ca131fe1b8849e98fb150463a4c7b8eaa31e63ba87728187030c0a34c77881a103c00d4c7583620792639c4b308121262638c8a708d222a231bc6090c6d) (ReplayFast.packedGroup 6 0x12545ab4e959bfe022c58285b30a2e06140c3817115c238ac59e80991aaa0ef41e08b3719a22cd26ffc08b160a16bc0c281871aa619346ff8239045a08cc7188ae1167a2c4c5918e5b0b9e05ac55084e91b322ce26ffc08b160a16bc0c281871aa619345618adb16062c3411a822f15fe2c0472d85cf02d62a6c2748b0b1b33054c26a87f0960b06145828d419a8208ec11e8b029a832c3c11c8b40960b36640c2818702e2190c5828b0f15de2d045b18d3d010a1a1c3b086711a822c840fd81ab15fa047c74c4d419aa62b5c0b88d3d010a1a243b186b90d2a022c04382bf034e07bc0fe8d41027a0024000849516b233441be8b51070637645568d5b1afe2d72582cd99030e2c145868dff077e0f0c6d4cda916a937fe6ff8b1f02e2022c042868b0ea61bc42b68b5519a20e045a7831f1b6137fe0b8808b0c8607ec00c819f07022d541df8d550a2e149c1b28b4e960b36640b883c5160a3a54042868b0ea61bc46ff81851d693a560c28d530caa2b22582c1851d2a0f146a98171160a2b0c5648abf158e069c1868eac9d2b0f146cc8d5302e2022c74a8ac31d762b1470c80850ada33441c0868b19162b3418f8ebf8ea63af637883549d77354c0b8808b0c8607ec00c819f1aaa145c293836515993a560c28e950caa2b8274ac3c51b3205c40428b050d0e1d8433e81850caa190c58981f71cb607f474a8aa09d7307ec0cf81d29d6f19545894dff8116190c1b6838100320c7c0fd8aff1b6235ea582c3c51b3205c4042868b0ea61abc37886870ec219f40c2808b1d6a33441be838107060c7c75b832b07ba356c75c8b051d762a940a98dfe960b2c1454d802502a6017275dc5271b713ade0458185078a05c40428eb507020c7c668868b0ea61bc475b8eb995b636c45724eb7811606141e28171010a3ad41be83830d0e1d8437f8655167213541f14eb58caa3ace24a8b369b33026404d8091013a2bbc56f8a9715d2396c6ad8d989aab35540e94eb18e461acc0e94e5981163962757c3bf078639c2737ce6f01093aa675481d69d5b08ec04d80850d0e1a2c3b087530d821abc125859703a53aae116808b0b6616bc28b85b503a63aa6666824a9d4f07ec56e474b8ed21d2c2f84ea585d221fa751c5d704b93a860fe8ab09d3f0afc1784e9d804609140228df50d8938ae321819f034e38aa74dc439099e131274cc02300893a5600f8e949d2f145c2d94e9582a6016a749c5b316613a461b980849d1f08d41158b229d1b022c1dd83bf169e2d8c745c5410b653a262b68b549d0f00940234e85847a2c82741cd6b0c9616d42ed8541162e2c9c5728b35046a026c740c30d049539fe28b83549cfb145c0ef4e7b89aa0fa273cc30304b939de04585310b6536ee6dd8b1e9ceb0f1469e4e739b26075a576caed0b9a2bba738cae719a22b92737c68d0e7a1b7a736c5d704b139ae1818e6983fa0952733c3bd01091aee39186ba9ccb17342d54e619cc22b5a727c1ab1c9d398e0c3844b021d398615f8b209cbf0e045944e5d8dc61bda72dc643042607da72cc5cd0b5d395e6eb80849cab00dc10b8e5383560732654c08507d232a43434e51814e0952727c643042207e2725c03b156f06a40e64ab38122392a010c01f00422acc5498dd5156d393604382549c97016c0238e499bea1a02723c2bf03dd3916321818105f939062d385fb0be6192c7204e439a2e02dc0b74e418a8a0f242ec4e3f83f6089a36ac7690da938f62ae863a8d0b1aec39186849c77029c10c82549bab029c10c8dd48cd719ac3834e398c921d5c3b487669c6f0b9c18c4da1810e368271ac5cf0b5d19be337870e8e371da438d47598eb61d62719c68f010938c66a98ac88e2f1c5c394877c8e171da43854e2f81be0a1a716c381166d38ae0fd8b129c53190c6a781d11b762b12713c24b0b6a16a2712c61b096e196a711cb37077e2d02710c1810601387e01280489c3b0a3c5614d5382fe354a3b2c7650c91386e1e685cb0b5d1dce3ba87731a193866562856d159d34c60438d309c2f328c5394e158c86061417e8e13847e0c72708c3cd0119383e1ec84ca9c1b0c8c0064e0b805e014a6f8c3c1077a37c2704c0b71ac92ac60438d3e955f2ac45578a9302a22a52557c15902a62aba558cab1157e055454b4e078b5616cc2da83b11b1d37de0b88add02e6354c5624d7d810a35f435c46b78ec21ada6f5cdf71bd62a72702c03100a5380e1e183bf07720ec41ca8aa71a3b00b468e4d7b9632334458b46678462021434586670d5e069c6dc8d8b0a2e35ea700c64303ee07ec0fe819f1b1537fe1be83950706007c02e4dfd9a9e075c2938b169bf702146c98d4e9bf31d4c3574df7840e080c5794df58ea619d26f9ca8519a22a0a6f8cb0919a22c1a369c7750da5360e04d80951b06356c5374def81160c021caccd106fa2a941ca8b4a9bdb027c04d8a749bd707fc54c4de99612149c5a44de78ec619fa6f2cd49048d322e5618acf0a4e334456647498be2192464587489bc7377c32d4de18c1234346efc64919161dca6eecb4b1bb62d6a3b5c76b0c91375601b806e9ae335c46ea4d939b261aba6edc3d51b5937660b98153010a01746ebc6870ec219f26eac02d00dd213632189d9026e21326b8c64d1ae205b6326802d005e05b232fc01f1b1a01240e986710016197c37683549ab7)) (q (ReplayFast.packedGroup 6 0x35ac59781711cc20214346873d0dbe0d441248087033e35ac73085fb0be6077c0ee8545051a175c73c82f09d0b1b0c7168e77057e2bb46b58b2f02e23984042868d0e7a1b7c1a88249010e17ec2f982591d0a175c2a24eaf95da35ac59781710d863984042868d0e7a1b7c34587530de209240438e9386aa145c742c1e304aa0a3418182f09cd70214346873d0dbe1a2c3a986f10d121d8c35c832106aa145c0ef81e3033e0a340f78e6b05e139de5768d6b1aa639c670c8ad6960b2bb46b58b049cc308d47424e2d965e1b0c5768d6b02e2022c1c08e61164208f47164e61965e2bb40b882351c5b02146ffc68b0ea61bc418f80191b2b39f41aa4b2f8d860f0c1e0818716c51b0e1248aed011617ec32585af1cee173c36183bb076a2d4c1c0832b0a191b0e597808b0b66145c5768d6b0d8636541aa831f06460e045734d9582e21bc43a9868b010a08d456e46c3811605c45768d6b0b66145c5978dff0b5e16d47308e2d07d2133c6ca86f10ea61a2c04282350d8536561ac835508720c8c2628d949c5b2cbc124808b0b5e173c2d9851715da35ac0b88e2c9cc3022c0b88aed1ad616cc28b8b2f1bfe09242d785cf0b6a39ec716cb1b046a37226ffc7030e0e1d4c37186f10d220d54042831f064608d41c08b18995313546544b2f9ce22cbc25881891bfd2cbe04585b30a2e2cbc08f804b0ce21d84376835506463652597c249011616bc2e785b50b66145c0c2808b167213541f487030ea61bc41aa831f064638b2124c249165e06145914b2f95da35ac1248b111aa62b1c045864d0c96190c15f8b2f1b562cc42d78e771d16178459383bb1652356c56f816b153e206e0a9881a965f2bb46b582491622022c5978b2719a22ca47458e5f8ada2cc2597caed1ad60924588823502e2021434587530de2022c7308b2f1d260d5418f83231cbd3a4e04585170a363a4a730c24915da39dc5988655030e2cb2124ceaf045e022c73085af0c962bb473b85e10b66150428b82491aa635ac0b88643157e2b7457282bf1b920eec5738d5b044a2a5c10188f09d5f0924738c18515c139865768d6b1b3a36ec124817115de3abc042868b15ba1d4c378856d1d5e022c2d08ae719a20e0433a8ae49b2b022c5aa8cd107022d3c33ac31f06a9166e6688b5484930c441248aed011616bc6ce831b0cea36546b58dbb1aa605c432586431cc2166c56b8b211a7a08946a58d4306e62d746ad8b588b3705c42cd4e6182e22d042cdc59b1a95365604585af048239846ca8b409cc3090432188930482022c2d78d5315da35ac6ca8e608ceb2bb404582490b5e367418d8d6b0c8619d418889b903d22c845898b058caa1b0a33acaed1ad6022c12485af1b3a36ec18d8d5302e20c443218d8f1372168c7308b4084932bb46b5864b160a09246ce85db1b7619d26e9cdd316a20eec5ac4675823e16d45768d6b1ce2008c02286750ea61b141238e8103fe2c4a738caed030e37c457d4249960a2bb40b8864b1cee17841248e710456080c08f8ebb03122aac0258d5b0ce22d543b08e8d1d831a1c0424ebb8096092473882030456192c5768e770bc2022c2d985b502e219c433a87610ea61a1c36280851d063a041dd8aa11d2b356c59b4e7195da2c146b586c3830e2c7a124c64b15da39dc2f0808b0b66150458285b51ad605c473882251ab6092458f8b17163206241dd8dbb1bc909263258aed1cee17846b58e71044a356c04585b30a822c142da8d5302e208ac36181891bfe09241868acd159e0eec6c746c395da022c2d9854102e22d3c5aa83bb1bc909261158b050b6a37fc18682bf04921b1436187530ec619d435c81ef00060122738cb051c2a0c6c6ff830d10b137fe0c38b3c9a7b0c3415f88ee960b2bb46b58d53011619343258b05076e0f141de83c116ae34f46bd85b31cee15042f08b491ab60e540b5822502a6080c3fe4b058b6a2c126f8c1a90ab6077a582caed1ad605c40c28b051b773a3c1178b12960b021434387610d820c441254aed82e2022c0c38185160a16bc2da8dff15da2b6c5818b0d1be2026404286870ec21b046dd8e811601396615f84d5136936ee5768adb013237fc0b88187161a37c404286870ec21bfc0458b050b5e16d42e78e7b16152bb66ff808b160a16cc28b81870c863a545768aeb013236ec72c8b2d061a3aac0cf81a71ce1396604585af0b6617ec2f98e590b9e152c5ad8cd107662d526ddc171010a1a2c3a986af0c8635546dc8dba9ce307ec58f4aed9bfe022c58285b30a2e354c0b8864315da2afc04c8b571ce23ad60fd8ead833e3552738cac51b4f069c6aa4b57877a0f046d34aed9bfe022c58285b30a2e16bc0b88aed16ae3a9c6aa83bd078239c2753c09b013a2b7c2e78ae896af190c0cf81a71d4d2bb674a8dff01162c142d985170b5e05c42fd85f30c86026457685510a960d446688b57033e069c0fd84951af52d5e2da8d5503a60edc1de86ab16a61d842e786c11d022ca2576c0991d2a37fc0458b050b5e16d40b88b571d5a2bb46a3c085061a351c1254ead811616cc32183bd07823ab41868eab033e069c0fd8d7a9d5b2cbc2978b2695db354c5828eb50b2a022c2d78aed1bfe05c43358eac9d6b2b1c72c8ad495db2bb456f4ead81162c142d785b516ae2cbc2e58e7b16552d5e04585b30bf617cc72c854b19a2) (ReplayFast.packedGroup 6 0x2a942938dc89d8f00843218b2103ee07ec0fe801903560dfc57e8383195a008c02f8aac954f04ec24a8b59154e2c6411b8e7502f63b1c042809915cd3b1e09d849516b22a9c58c82370042190c34587530d5e3b2c7668b36954f1254763809b01222ca472d8aa69d9b0c041468d4f05322c22765c65516b13b261478b089d8f04ec24a8b591cea05ec01086431ad607ec5848015033e06ac11d8af7010a008c343868b0ec21d4c33886af008a3b160e88ec3822e0a340864ebb87a63a9a759c09b07763722757c17315d533361258ccd1a9d3aa61d98db68277190c09d88949d43026c0488a9e9d2b0094597cb2f010939f604286870ec2383637f83e49c0305ac40d4dff80420f342d785cf1a5e02345948b1905ce192c32180a915ce0c6c6fdcaa7044a362e1018d3c9a5f192c32181f703f602340d58e9495730edc04e83e909660d62558c353008e10e408b810e8ccb067c00581a706aa39f458441ed829e02240a88153157234fc55341eb8ab6178209dc13b026e04e4010864303d607b459e830105fa0a3414c8303161a2ac41e685af0b6616d42e785170cca2cb2558c0210c860c0414682fd16b602746978ab116a934be5ad83b31a5e37ec58f4d2f96b60ecc1b681310c9a192c7008b2d1cb62aac1d5816b070e1faa0f6c0210c96190c15f8b1f1ad607dc74681fb161a2d540cf81ab04722bec01181ed16b60f3475041ed813a0ecc6aa80850a2e1a242d9876307ae19847068b4e83d7008432184951bfe07ac55d830105fa0a3414c830303da0f346bf85af0b6633442da85cf0a2e2c245948665813608b475441ed8c8637fc0f58abb00420bf424a813903da1994558c3d3011a16bc1298d2e8ccb2d4c1db8eb283db07ac6ff8495026e04e46c58ab1076e3a345a941eb9bfe125409d8137027200841a883c11d5e07b41ee83cd1afe2a8459b8091003e0df41c08383063e0174340867f0ea61d8c3328689001a07ac0424d7f879a17ec2f986431c360c042d982990a9507b609c8137092a37fc1a883c11d5e192c09c849507823acc1e9837d0c9a0e0419583af063e0e0c010808d014e07b46978b3883db07b46bf4eb38042190c59b8b53013a0c041468299161237ee1198dfa9d5f00846c583cd1cd62c64753c37d0b5e0fd40464d8b804219343258d8b07a60df4746838116260cac1d7808d1d0b029c6974d8b82620084326864b0c862c6459b8b531ad607dc17e809d03f62c240fe819f1b162ca472d824f02d60eac3f984e90fe20f7c3f54dff892a04e4010864b0c860afc6ff8ab11ad607dc0fd819f03563a345a48e8507923a862d7808d0b9e3a5605482289d1b190c744c1fb00320f4c1c04e8596922d4c58483d7013a0edc11c8e798b6639de28b8d549bff0afc09c83c106a212546ff83dd079a39ac58c8add157a0df404c801f0706376411782490b5d39ae1e685fb0be635ac2d785b30b96152a6ffc3c1092a0084326864b0c86365c1e9837d07020e0c00c831f06560ebc02b8dff1afe07ec55e4d7f813a35fa6ffc643045e02340fd80a71621365e3218ae7163202646b581fb161206ac11c8af7010a008c597c68b160b37d40244af38b5e3a2c59385cf16952bb65558d5b16b52b8e5568d5b16b92a8659e8b391542125474a4abd963e2a7458d84951ab62c62124cb110b9e2c6a010c021013a024404c8aed1ad62b7454b8ae91ab62b9c124856d15dd0926010809901163a9c2d7402195da354c045802104922b346688e8b1ced1a4634880848493061c12446c39cc21b0a2cdcd9715dd092657682490042166c6b58abc8b37022c5718e75169e3a342cd4ae38b5e3a2c2e78b4f076e2d2a55ecab1030a2aec11a8171010a1a1c3b086ff157a2b8c5a78b6319a23a22571cabb092a195469d4abd80420924576808b0b5e3a2c2da85cf169e2b9473d8b4a95772cd459e8cd11d652ac66bd8aa3892a2c7a361cb13046e2d02010c0210d862bb46b5818516262d04551856d166d2a8e5768d6b165e05c401086c316822c4c11b808501162a8a010cb2f0d862bb46b581711cc202140108b2f0d862bb40458e77154737fc1c04021954600845768d6b165e05c43618e61010a1a243b186b90d2a0afc09e8009000e07bc0fe8eae95472c145768d6b165e05c43618e61010a1a1c3b086ff01162c6c56e8187163e125426a8b1907c619d61c1837c8043053c5768d6b165e05c43618e61010a1a2c3a986f10d121d8c35c8249047e04dc33a8ab11546000c011802115e62a6475081ee9547061c5514ab182a62b7456c81a3040a07ba551c2490d862cbc5768d6b02e23984042868b0ea61bc458281370cea04d40a786890ec61ae4330808b0c9a192c2fe8ae302a2054c55d80b5154639e47358abd085e0d041c0801b0756067c558800d03fa0c8c0f78b18957b02d42ff828501f12aee55e8655157539e62ff80b502522a8c14280f09cd7022c043837d00e22a9c24a8aaa95472bb46b586c31cc22cbc1248171010e00f401a8a9d1cd62a8a571caed1ad61b0c7308b2f049205c4045808715de2b747358d9715c638b619583808ceb053c5768d53035237540ef81dd155e145c01d81070cea006a582caed1ad61b0c7168b05164138b63618e2d1cee2bb46b58b2f02e2398404286890ec61ae415f8e7903de07f47424e798d8638b473b82bf15da))) (q (q (ReplayFast.packedGroup 6 0x5e42b68b091bd2369a5a7c5b30a621782578c28f1a9d0dd6104823502f2021434387610dfe04ec010837516b20f642d78dff099616d45a984cf07d12aee2d785b30b9a152a1bac209046a05e4042868b0ea61bc434387610dfe04ec1ba8abb06e2092255dc02115e2199e1e583d916b909261a98e9b07c508260bc813b0c8608241e88381003209240fd8666954b392402f466780420db46bd83c3076a2c8475d8b1a84930f441c080190c8607ec01083d10996133c1c0831f06fa0e0c1b68d7b15da1bb437887610ea61bfc34583e3010a2c6c75d8e60841304ec01082490412376c6e942098cce08f40bc813b00420214343868b0ec21d4c37f86f1041235ac58c8abb06462a945764afb87d23a6c1a94aed80422bc2552c3231ad60f2c58d8ea906a610e426284cf0b3a0fa2104c667047a05e409d8aed001a2a9409d817904112bd60108ddb160d082611e80850042193432181f703f607f40cf81ab15ea0f5426684cb1a5e082257ac6870ec21a9c57a8023037d2a9611e8179026b021409a8aa495e3133421c8352954b1a1c3b086710c8607ec0d58af11533008c02441358c86149c75a400d810a04ec01086431c9e396c0fb81fb03fa067c0068661026a2d22330c64d07aa1334265808d089202bc27641358d121d8c33086870ec219f457a8aa5004604d2006c0850d121d8c33086870ec219f454c80230a4a2c2454d832300192a6634487630cc21a1c3b0867d15ee2a64191801f001b003402d4aed847a05e4042868b0ea61bc40108b1915fe2a9c55dcddb162d2a9e01083230a4e0d6c754843916361a3e1e584cc8ccf04ec1248b5906e62c846b582e71a8205e404286870ec219c43218049003e008c5568dc115f909260bc802107b2132c267868f1ad63a2c2d78b17154216d433386ed0de21d843a986ff0d160fa4042822f04911a3e010836f11361a3c6ed8aa195422d2458b83b31cd62d2a550c35107760ed458c8e6b16a5226e117823916011a3e01083d902f2021434587530de21abc3338ddb1d2e1a3a426c64b0b5e16cc2978d2f0bc11a3e3218b071d722c5a333c02107b2133421c8d970a470c8c1a9436f87b20c1e26684cb0c9a17ec2f985af0b66173c2e6854b04131124276413b8276199c1048cd1169e0c1c291836f167a3abc34746b38a4e226a347cb630042190c3478dcf16191a3e11b83c3034e14962938d5486df148c0bc836e8a47024404e8aec86df2d8c11b8cd1169e0f0c2d08dc8860f04ec3338b63041233445a783c3163e35ac586823b0a4e148c1b78b3d02f20c1a291ced104110c1e6688dc9169d0826333820901322baa104c13b0cce2d8c5aa83bf04122cf4183836f8042190c6b58b0d03f60c0411d819f051a074435987230d1e3abc04242098276199c5b182091ad60c1a104c13b0cce2d8c10483078ada2c7a104c667161a04ec5b183bf02f208f4042849706de2cb42cc8208852315ac3a44209847a021434587530d5e1a1c3b086c114da190c1258de5060e07f40fc819f035635540e88afb0a4a148c14882090e910dbe34487630cc21a1c3b0867d0cce190c72d81f703f62aac0fe819f003e04d6767805b06de003609a800c8ccf04ec0108aa7109a199c75e8abb0132024404e8aa1161e367255dc84d02762a9c3338ebd168208dc73a817b010a1a1c34587610ea619f437f86f11dae36745918abb1d8e2ce476c8aa09daf04ec73a817b109a2a9c3338ebd168208dc042868b0ea61bc434387610dfe1a7c01086431daa3b6c6e78b389d7b05ec75e82351dae195473a8235010a1a2c3a986f10d0e1d8437f867d19a22d445988ec715c62d7476cc203078e19d47674ed78caa008476a8e75010a1a2c3a986f10d0e1d8437f8cd116a23b1c5ae4ebd8122027432a8ae28ccf2a9c01086671c3f026404d809d1c3e2c3e76a8ae88ccf213409d8b0f168208dc5538cd11cea05ec04286870d161d843a986ff1db2199c35786f11d8e3b5c1e38381063e168475e466796822cd45838667164d3b6609d8e7502f621345878b41046e021434587530d5e1bc434387610dfe1a7c5538cd100423b5476c8edb99a2008432184b51d8e2cd417e830315ca047c0ce4ed996963b5e11b80210c862c2c59c81a70a4e0c0414681d8961f04ec553884d02f60afc32a8b0e968f0cac05383ae961f2c3c048809d15c52c3e58781a7046a39d404286870d121a2c3b087630ea619c437f86b90de207bc76b8b31168e080c1958aad07320dfa76bccd116a239d40108ec716ba3b561e38ed3815e0232763c4bd096a0d4c1f1831f07060dfa426c0210c863b1c4268ecd9ad63a865898dcf85320c02426cdcf02763b1c5a08aa7026219343218ed103f600641c083c7109a08c411d8b011616396c54d84e902d6366456d484d8c8607ec00c837f07060e041e381f703fa17cc66885fb0a9e39d40bd864b010a1a1c3b0867d0dfe3b3c7668e5b00da177425a8599109a0f9c585852716952d066a88b409b9f3b1c5538cd1027639d40bd8b2115fe2c4c11d8ed11b9e1abc11d80210c860c041468dfc8dd31d84374833e9c3f3a846ad8b2a968f387c5a34ec7954e04ec7688ec71ad619545904ed18042023c04d8091013a2af404683c71656396c5544ec782760b9c6a08aa71cea05ec04286870ec219f432a8ec69d9f007c02f4ecd9536) (ReplayFast.packedGroup 6 0x133421c84cb0012010c02e83790b362d046ce83c3164619a4570823102e6048404286870d161d843a986710de2011c00283528b370d4401080090c9616bc2d9859b0a2e14c42f08ebb0cfa35fc5918e8f1d662cda1bcc04306a20034004813b0bf617cc321867f1682153c1e183790e021bc43a9868b010a05cc09c86b315b519fe006804300ba04ec01084cd087200241a886f7004217ec2f986430b5e16cc2da85170a96172c59c8b2b0cfe0bf41ab83030d291bde2fd85f30b5e16cc2a585cb161608b459546958dee092c37186c88cff0c7c191838116a519a659c84e116750c9604286870d161d843a986710de20d4c104c0050091017609d8021001a132c26784cd087200240998b410b4226ba021c13b0042003426580090c860174192804304122d042cd856d0cd119f632181731b9e2b822cdcd6b0c863a82104c0210c8616bc2e78b3919ca0bf2021c05d004204ec00684cb064a00243218669001a04ec01084cd0872132c26783b5008504ce1da85af0b6616d428b867e80bb0d440068009027600841ca8b41078608244ec83790de21d4c345808502e601745878ae680bb00241a8800d072a2d041e180210412276409d83790de21d4c3458085026605cc37687610cfa0db42cd8695003e0dc402e437987860d4401084cd08720de418f8323070237a41ac49d984763b4c585437987862bb2104c00906a200341ca8b41078604ec01084cb099e133421c820906f229ac29389d9046e02140b98ada94d7003409d8021099a10e426584cf00120d441ca89af168127661a886431bd2149c1c08aff139300640fd49af8786166433fc35919560fa21bcc3c306a21a1c34587610ea61bfc37883e306a60d641c1831f06f237a2104c00906a200341ca8b41078604ec01084cb099e133421c804386460d4c37687610dfe0dc41f1400d801204ec2fd85f30c960f2c1ea83d91682010c59a8209001a2c9c2ee8d9d0b76153c09ac5a111a100360108643001204ec1ea8043166a0c0414c813b07aa010c0048b3515ca05cc321802106020a341ec8b4107a20ec4583823b001a02146c98dfc8087002409d83d916820f541e585fb0be6192c0218b39026a17746ce8b0b0a9e149c2cc88d0826b0084321800902760f2c0218b3906020a64021813b07960024574817307b22d041e883b1161608ec293800d1aaa069c58d4043801204ec1e880210c86010c09a86699b9e2cda09ac00902760f645a0856d0269010e004813b07b22d0409a823707a20f541d880430cfe37a4334467f82760f6400482498ada2d0209ac009049204d46b58d9d162504d609d83d90796192c12485dd00122d041ea83b1026217ec2f9854f0cfe04d409c85a10c8616644ec4135826a1c06118823b160119fe0218b1115fe149c6e54249801200843218ecd001204ec1ec8b4107a20f541e583b1004217ec2f9854f049226bc380867f1cb62bfc11d8aa71bee374233fc67f02e62a5a380c64d0c96015c1c383ab0e0126be3218b191bd22cdc0fb859905fa093c4ec47018c8616844e44249801204ec1ec8b41076202240108139026e1c04124867f1cb62c4c57f823b15ba047c6bc467f801204ec1ec8b4107a20ec454e867f15351c06004813b07b22d041e883b116322c2433fc23b0019092600f8323070e0174340867f0ea61d8c3788701049108261e583d516950026004808f0042023409d83d10411166e1a883950b351bae5a9856d16b91a5656e8e5b152d19965548e5b16350e562fd85f315750826004809d0122026c09d83cb0cce2d4c5958aa91cb615b458d40098012082409d83d107020cac6688b43063e0df41c1802500920cfe33987630dd60cfa104c3950276008400483d10996082415f82350c960f0c1da86650d2a0c9475d881b969e16ba34ac3d107020cac01084cb06fa0afc0f382e70c96190c18386951ab60fc4112831b1036270c47882411359206e326813102d6190c54f881b15bd1a5611a8b0b168a009402486710ec21aac578466582760f44010837d026219343218cad15c6380457743958276008400483d10996133c266843907020cac18f837d07063344104823502f20214343868b0ec21d4c33e86ff0de20d4c5a18025064a2c9c1f183950406017a192c38106560df43258ed5011a029c6594009827600840048325135e0dcc004432586a20eec1da8dd31bfe2d4a004c2090276008400483250ada26ba192c009041208d40bc80850d0e1d8437f86c105ce04ec01081ed0d2a199419289af9bb62d22332c0210996133c2d785b30cca14c4741469580420dd2332c23f15e616bc2da83e8864b04ec01081ed0996133c104823502f2021434587530d5e1a1c3b086ff057e0b9c258864315ea069c1b88375064a39dc2d485b5196e37741f8831b135e0bac6a743759bb62d42192c1ed004239e43308b5083db0f541ec8b508013082411a8179010a1a2c3a986f10d121d8c15f813b096200841ba856d14d607b4266843906a61ae434a800900160c9409e81ef05ca15a464741ed841208d40bc80850d121d8c35c83750ada29ac697868b0ea61bc434387610dfe0afc09d84b107962d4c33281ef03fa07b459485a1040216ec1aa83e5064a32420f6c08902f20214346873d0dbe1a2c3a986f10d121d8c34a8e93001204f40f68ae69a5f0dd41a88209046a)) (q (ReplayFast.packedGroup 6 0x21362d486ab82660024010864306020a346a98ac3157e047c02586710ec21aac714823304762b147468ad68b5304cc01086431b9e16a46a9809900122afa2d4c5a91aa600245678ac3045a08cc11d8ac7158a2b5c7278e5b1abe2c1c55f8ac1152a07f4568811f00463a641c38aa48b5304cc00480210c860c041468d53159e2b0c55f8e910d0e1a2c3b087530ce21abc44e4133801204cc71841ed87620eec7458b34826704cc004802103da16a46b586650cfe21340ba8d53157d2136668836d00120084321884d1a762b340a6801707020f445a64ab18b760f92426c0090042354c5638ad701360f0c04286870d161d843a986710dfe1bc44268381002e0c7c1958acb004a2ac2426c00915ae0f0c563809b078e0f445688ec715a519fe1e98ea70e0116a60f68cd1001200842d4807901022bc41e884cd070210e418f832b1aa62b2c5668025166201222d4c1ed19a200245a2813303da354c44d85a906da002456b8ac71586322c1e1809b06f116a6668800900420f4c7468381002e0cac68b8acb158e2b345618ac5004a026c02486710ec21a1c35580851b720ed428b852115a216a42e58ad483db21340f68d5300122b5c56680090042376c33f484d83da21346b58d530a492ae65948e5f162121360f681331a82354c1a88dd300122b5c5618ab90a4e0024563809b051e1bda40dcd8d03a507b609980090042190c0f68ae310361c047458acd1ad2053404680b710992bb639e868d1d21206e09981ed15c6354c40d484d8c9a2bca40dc89b001200845668ac31b5a00240108acd109a2b140d38ac701362bc45698b5710352b8e0f68133004219343218ae31ad2053405b8aed0e020234579c0a902dd2bb60f683510bf617cc2d985af0ab6152a571c1ed026600245638acf045e16cc28b8eb3157305d455f41ed8266354c0f646659d1e36ec58841ed80120f6457883cd16760f5c1d88089158e2b3c5688acd045e2bb45718383070a0e1c28b8acb152a00e403981fd0612381a099c0091c6204cc010864d0c9607b455c8d6b0cca2bcc29283dd06fa0e045a3808c95732ae409981ed004219940048021159a2b5c330867e957304cc0f6800900422ae4266843916860db41be83810706005c18f832b1a2e2b2c56b8c8b004a0f0c1ad86e98dd21bb25a1c1ed00422ae42668439026635046a983511ba6002456b8ac3159e149429383231c9e0d6c56086f503423ac255cc13303da00843328ab895eb19545aa46658c9a190c3324525801239c20f6c1ed0a4a04cc6b58d5315e700240108ad115ae3b5470c4525801207b457985251aa62b441e48acc95e7002401086430796199c1e88ad116a605342b6801503f62c6a292c13303da00842928ed516ba19545ad452580122bc40998d411aa60ec4004864315ae2b0c70c8e5b03f62a540cf80910a4907b6099800915e607b45788af51ad639845a14b4d8caa36a257ac00915e607b457881331a822d0a0f6c02103da19841e88af50ada2d225a1cd53013a0ec40048643159a2b5c6688e19159e393c72d81f715822a540fe808500460e1c6eb805e95e704cc6a98af2961f2c842938afe95e7002456b8af31ad638641e8867e95e7002456b823d013a0ec456185270cbe38641e88ab88cbf002472d865f15292ae60048ad70cff1954569467584722bfa183c5cd15a904ce09980091c6104ce5838b3b001200843268643161e04cc3328ad082672c1c59d8b0f00120084326864302660c1c7458acd0ccb35a40a6808d016e2d0a183cb0716762c3c1ca8cd1026616bc2d985170cca08d40048021060e2bc433f80850d0e1d8437f867506f22c2233ac5b5160e2cec1b883e482672c1c59d8b0f0b5e16d42d985170cca08d400483b502662bc40428af30d0e1a2c3b087530dfe1bc455c83e50cea2d5259dc099013a2ba2587c00907b22bc41eb83d30762199411a8b07169a2cec5874b4d80122d166a98acc967700245798d53159d199658386651ad62cea5a1c0a702dd2cee0048d5315892cc61a98b0b9b0219c2583c3cd1c691996332800900422c1c1ca85b30b5e0d4428b813b1af62c6c57f83b3047219845788378960f199400483d307b20f5c5858af5160e2bc411c8b308ccb024404e866496630ec40048af3161f354c5684af5801200843218acd15ea2c5a585c0090042190c5618af515fd2c1e00480210c862b3c58c8af59b5e0532579c37115d92bc60be8d5315a52bb657180850a2e1a1c2d587610b6a3832571cdd11d512aee6d58b30954f0ec4746884d1541206e042868b0ea61abc34387610d82353c73b82eb1c4d1c06325881a8cc73504380866294d70f641e68b5a8acf15ac2b387488267008426684cb0872133c09949d9963e0f5458b49af82f205ec59e489d823e01143f0c00303a11bde73980848d6705ec75746958466353a33fc3b7076636a22cdc28f03b10de604286870ec219c402480031aa904ee32181f7008709440464009804204ec004808f01320274574800d87960232004c59b008604ec010800d09961334258800906f219fc2708ddb00422b945938b4d0242366c18e8d67020a1e4233fc0211bb90de609d8021001a3b4c1bc467d80421f822cdc3dd027600840068378827304e444e437989961334326805d889613b2004c043027600840048ddb1669010e09d8021001a) (q (ReplayFast.packedGroup 6 0x149c2b389b686eb226c04f830d02f20dd41df86678c8607dc0fe8d4a86eb027c186817900122a3c33384cb113a1a9439e868d010a0eec1ba489d899e02940168db30339199e321866703ee07f46a146538042013c3298d1d1139194e18d864d02d6194c375c49515d5194e321830d1a3212545368aab0b37054c2b38818857b002453e8d1d0523192c3218d8503ed01e6027813b1a3a0084027831b157219343258643044a05ac1488a9b00f2008418d889b057a0f2c26584cf153d0af6010804f06362ae4326816b0522069c44d8179057a1d8c3448b310dd50af615f86b90ada07bc1018aac8523192c1128643164229a456e8a9d061a054c3fd8819092e160416b82bd0ca60a4203cc02106362604551889d113626bc03c404f809e190c0fd819f03ee07f40f38021113605e42cd8b0916522b9c186809f1a963aac553459b8042013c32181fb033e00442cd8087157a01440048a7914ea37b41868eaa957b00440048d908b37192c32181f703f606ac114819f03fa079c44d817900122a9c2cd83d9011a029455e8a7c8b37226c0bc8b0f157a029404683cd00f205e444d8b330d161d4c35786870ec21b042cd85170b5616d424a8aeb013e3a0255ec00914ea37b41868d4a809f00840278abd00122a14043831b15ce35b402e4abd809e021c0c38abc95372b6c6c58a9a957b008418d889d156b35b45514981957a01e2027c0210bfe17cc321804f16522c6415f829f062e3b2418489809367190c0048a850c9a2d5425e84b5136626d459d84e680bb2c64594864b0c8637ea027c05d079a008444d817900122bb453c8b0115b602b4186809f06e612540428b0d0d0e132c3b084cf0d3e066c0ce815102a6045c55a8a9b006a013a576c021063601741e6889b157a132c2678a9f01522bb415f8b3f1ada00243218a7516870c344d64b3f8042017455e831b15da0afc56f830b0c8626b2576c3cd0996133c18d889b0c862c4456e830d013e26b40bc813715d92a7e0bc864d0c9608940b58b3f057e069c54f8b43152e080c04a81ef06e635f25a1cb43057e19340b58643061a34f440c8deb155e00c40938c9a968700243218a751b1629ba54fc2bf0c862b7c54f81530616206259fc17916222a7456e8153012a0c34576c19b15da1a92596c68d01092af6010831b113605e45518abd161e1254575830d013e0dcc042868d0e7a1b7c5a24abd80ae0f7455e4aa38c96190c1128aa3161e12545758d8b15552c3e24a8b2c80bb2d0c587864d00ba02940168495167e2c325a2c28f1d3d2d0e0108b0f1136193402e80a5005a26bc59fc3d9099613342768b3b88fe013a4d7c17915460afc0d38b330d121d8c35c81ef03fa26ba599cb3116562ba45ad809f1ccd2cc61d980850146028456f49af814a35c202ec0210636193432583ab02d6017459882bf092a26ba598c64d09d22c4454e8add163e2c6c1c3830d09aa27a2587c64d113a01761ec84cb00ba133257acd2b166526be3218aab15d62d6c0a9838710390e565ac818715e900860108087030e34b444e413b801204cc53d40218012190c01081fb002204ec6578a728277190c01081fb0022002409d8caf14fd04ee09d8643004207ec0fb81fd1cb6393c0bc839515e62b2c00489af15092bce0578ad5879202324d7c009151e0efc4d743958c8600840fd8e4f1cb607dc0fe813b02f20e54565c0ab15c50e566e98009150a26bc44e836f815e003209dc643004207ec004813b07b20f5c1b78acb14e50dbe010813b07ae0f641b78a6a827704ec2d7436f86de2c1c010864303ee07f472d8e4f03ce2a8456a83950112190c0fd8ae38022014256ac009135e2a12565c0150bfe17cc2fe829f021a0454095845e935f002453c8a8714ee29bc11c8029070e025c02fce5700bd0086010836f1ce205e459b824916250dbe4d78ac906de2bc24d7c36f135d04ce0048132954b2b740498d6d1539159e15e82b9092e194c2b34a6b966e276624a8b3c913b002470b452587ae0232010c52500420c1c0558d2c860f002454281338ada2a3a010cb07026600240108a7315a22afc0558306804300841ca8ddb0012385c355c0ab01190086583813307b2008433e849515d60284535467d96a60284573465f9672028457045a9801229d40508a868a4b2c642928b21077e002453d813315ba16a432f808501262a7433ac02d195d197e59083bf0d161d4c378865f1bb6133458b843906462c3c1ad465f8cbe2c822d4cadd16322c841df81330b5202140508b1b0796197e75b8b1e8b532c841df868b0ea61bc475b89d906462c3c1aa4525960e2c6c0048a7b015604cc56e8307814200840464133826608d41198b02826719d4589402187b2008418c83070266387456441338762021434487630d721a1c3b086ff07b20224583825d04aa16d40fe8133057e2ce45708e7b16790c1e1d883d7010a1a2c3a986af011214945618acd034e0764290830704b914961d880850d161d4c35786890ec61ae41eb83d90112097412a85cd03fa04cc15f8b03166a2cfc0d3852103b104ce0f781a7161201e624a8b0c80432c645518ac48013190c01081331b9e04cc33e85a9010201e403f8133001200843558d5315862afc0bb8ad31bb62b344268d510a4a149c32f484d87b20e522d4c1330b52227442680210c86373a44ec0211c3d) (ReplayFast.packedGroup 6 0x13e326804f015607b472d808502d6004414881d9155e0dc43f541ed809e19d401085f3030a19342fd864b02d607b46ed884d0a9e3544738856d15fe2b7454e8b1702a6149c1b78371075620e20f6c64d02d6013c055864b03da2afc5698e71152a2c1c1d58ad109d213541c3883705222aba0f6c6eb0042013c0c281ec86e700c46694291805e35ba0f6c0ab011a0ec4359849506e22c3458f8aab0466054c0498dd91af200746d9404f8c8600840c282fd001219345398a75009e396c6af816b14de093c1268153011a1fcc70b859907b22a3a027c28d001229cc53a8173001229e453d82330ada013c54741d98c9a192c64f83aa810b190c0fd40219aa6008202ec031195d013e0048643160e2a1c2d483b3010a1a2c3a986af009e07640cf81a703f629ea027c0090a2e16ac2d985cd07ae2a342908a82804300846b5805d159e39c40278acd07760c8c0f68d6b15922afc0ba804f159a2b1411a8ac7013e021434587530de20c3418d829103523652148cac71ad62b143258ac1044607fc42c41ed80ba2b3c0108d6b1ce2013c566832307762b245628235160e2b440f68abe849309fc43e41ed82ea028404286870d161d843a986ff0de20d5428b85ab0b6616d41ec8e7b15a505b62988e6480bb00846b5837300ba2cdc589824916462b8404f81731ad6199402781ed166a0c8c042868b0ea61bc40b683cd1cfe16ca0b6c70107b2276202ec373063600846b5800902da2a145738d1d00b905b6010837306360dd432f816d0cd202b418d8d6b16222c8456e830d1ada2b74534864d0c8605ac2cd8a9c82db00841b9831b06ea35ac32f8567057e05b414880510c9a021c04484cd099613b423f80528acf192c2ee864316222c845348add16360c342dd85671371197e010837306360dd40bc8d6b0cca013c32f83cd0b5e16d43338669857e327c0b6c64d0c96190c017802d02da00cc55783ad06e22072333cb1115ba2a8404f8d468cbf00841b9831b06ea35ac380808907b22ad21bacd6b0012190c53d8a7d14ea0afc5a1437386e62cdc0108d6b16260dd4124437386ea0dcc01080090bf617cc32f8a850cce26cc33485d70a8a077c0088c9e8ccf197c0048a85015600841ba8b591ad62c640bc86c316a619f41dc80850dda02ac344868d0ec61cf435c86df1c8e199c73446ed9ad62c640048a850346368c57b465f86ea0dcc01085fb0be6197c05586ed135e299c4d986690bae2272533c56d1aba2bba4d7c0ab1ad62a92376c02106e60dd432f86ed136602ac4d789d18bae19a24d9c3cb015619343258051002600b4019866119320eb426183fa935f17ec2f9889d8a8a226e57181de8ddb00846b5837306ea197c05581790d86192c37686690bb2226c44e83d500a214d44c0c01306c922766e98084913702ac344868d0ec61cf435c86df0cce09540fe8e4703460144018856d15f9199e05581790606199a376cd6b0d86192c5908b1b077e1bb458b86690bb22b2c377c53503bd1bb619180850d0e1a2c3b087530dfe1bc433485b515f519a6055831904b9197e6b5813a86eb0dcc0108009160e0f6402785af0b6616d428b837514fe2cdc0f68b390cbe2cd4055832306aa1bb43b086ff07ca0e1457a437580420dcc1ec85b30a2e16bc2da804f160e35ac0bc837516322d4c33e8b49046a0ed404286870d161d843a986ff0de20fa474d835886eb05e4010837307b216cc28b85af0b6a013c5838d6b06ea02ac334831904aa07f444e82351302226c5748ae5012e0c8c54b83551c761bbc56c876303461ae4723489b960e02ac6b6889a930308d40fe866902f216d404286870d121d843b186ff0d72391c00181a306e2017c1f28af904322aa244ec6691ad62b7458d8b1701420c8c1aa86ed0ec21bfc1f283851a562c5244dc0a101262aa2334c3bb07662d2a333ce9f051a194e57181dc86eb002453d85a9150e2a0c11a83b3064637121b9ca6b004235ac1b98b5516320afc7658009150a02ac5aa8ae70c9a17cc32185fd160e013c2748b5309aa12f44e8845f02560134017802d02da2abc4114291892a0a4458f4373804235ac18c8643092a2bac58f82bf0616224a027c3d71d1500860278ac3159e0084564889b158e190c55f8175061a027c32983731ce22b5c1df80850d0e1d843608d4b1d0207f42cb8ead03f10dce564837306ea027c0ba830d0c86363c0fe866703ee2b12333c00914e6080c68e8a948ca700840278ac7157e027c56481751586226c5698b57010a1a2c3a986af051e38a224bc3cd0b5d0af60198c9a809f013c5818021164608b459b8ae102e6027c15e8b411c46021434387610d3e1b045358311049616d42dd8b39194a133c334812303390af65918ae1013e05cc581822d0622125459e82bd010a0eec59a8e2b013e3aac6ed42bd87b2027c11686870ec21b0415e824a872b0f642d7437587b20af62da85ae80f3125c3a4404f809e01e41ca8079030e00843298b0e852312542b68b6280f30084027889b02f2002403c8a8516522d64573830d013e0af47658b550522015c1ba84cb113a1a9439e868d1c0602121bac3b10ccd0af65948ae7061a00245428b590636192c3218b1900ba0afc01680a5136602342cc83cb0bba26e203cc0210636013c03c82bd0ca60a441ba83091bb62bbc5338adb0bf617cc321854f15ca))))) (q (q (q (ReplayFast.packedGroup 6 0x355c32b4ded8b5635426f5c4b50afa31c46ed4de98c2218da1c7c2e5071d2c86287850d007e2c821c7c58700b21d4437e838e9bcf18b422f4ddd84da036c1444ddb896a12626ecc59300da08926ebc4870c79374e30282849b971c4c2204dc18c3e13c43a44dbf8c1609941778d8a8eeb0f7c3ba4dbb84b20c72669ccd309b52c5e23e8b169b7331e432c4db5895a0eaa6d9c5950cb136b630182849b57128c23b8afc9b532f440a98b829b3707a42b94d97880e1062388c6cf0e2136562b0863e9b271d0c3a84ac987762b226c8cddf0cb1362e16b82c09b0b017418e4d7f896a126a6bec01f008e39247674d7b8c9e05aa337c66f083135e609481669ae308fc2e34aed95da1daa6b7cb19082d35b60aa8bae9ad306c40ef4d5f807201ca6aec5810b421cb43bb8d2c858316040f482c0836f06dc0dc86069a9f08ac7194d4b877e36d26a3c52706b1350e1de86e69a7b08e40be8dcc9a77029c10980729a5f060416481449a5b186432c4d298bae0f241fe4d19842234460d581f299ef005c6638c7701e51dce3b98754870f0e1c1c28b8c8ebb1714336875c8d0b080c3424cf5807603da342c05b0d0a07ba5d1c3711745334e393876c999b00fc00d4cc789f232fe3158606996f09342c98cad80ca0892652c5130b1e164403b4ca38786146c1aa489b8112226a64dc5bb0495323e0bf80bd02292ce61e78b38991715cc17381e7059531c6390877d0e3e1cc42cc85710bce195a10ec21d176b029c0394b6385e609bc16544bf897e168c32b4b11895a2c425aec77709e21d2a5adcb5306392d661878b4a96af31e432b4b558912190259ac4a316692d4e53d84ec969f38dc5a2c40516892d362028463096e33dc20c4b4b88c612dc7128b4989b62d1e393877c968b118c71284190e1a1de25a1c4a709cd2cfe251865095cb128c21740fb8c4e2b9207ac0fb001e03d259ec5990cb12cee300850c96730cc41b24b378b22194259ac4ed09ce0c7453d8318966716242f04b31815201ca594c03907322c86195834e963f15843204b1b8c06144a58cc70f0ed92c5e312863c894312f42504b15880a1c2c20b45758afa15d2589c1c705112c46036816e961f0d1c21a4b099612143a586c6bd04192c262fd865096071d44398857695ff1804287850d007e0cb41a74afd881610c257dc26705112be61a3851295ef190c32845758b3215d257ac72509b12bc627b801a893b12d424e4aef8e3a2bb6386841887170f7c2c1838a954f13dc5534aeb8e5e1d92574c5890ca12b9e127831c95cb158431d4ae1849e0c6a56ece390c6d2b6e13482ca95b3093c2ee4ad784c60b12569c33d0a192b46203849e8e9f0efc373472b801e0732350cce3011914a6294872b0e9d065e0cb86a100b52b3e01c8070959b0df41c0832b19652b261918ac586aa2c2c0244ac3846208f45da4ac18136012255fc4a702dd2af601283551616011a55cc5cf079a16b255ac17f017a0512556c59307592aae04485ae8333016c3508198955302ac6954aa789ea006a552c10d022a112c09746818156015229ec6810d2914de29b853d0c0d2a8e2c88226954312ac3284335866a0ccc3034a9f894a0e9254ec32f069d2a6e205842e952f068474c8d6103a12a561eb8364951f099c1424a8d895a197a545c0af1d452a260c2808c950f19ec38383e8950b061c0864a838b9a09622eac5d50ca1086e10d8650950305943284a7f8952194253ec2ff04de0b4253dc18906dd29e60c48cbe94ef03cc07d80b9050929d6190835294e7162c3284a71816a0452537c03f069d1b4e0c28e108d43379c35042c18da60b02536c1d300160d52535c3d90b6129a619483628d270a6c14a86068d0336fc1ac40cf80b6033c3498680856b0ad434a4a6787920fea2e8c5d10ca11b4e369876489930f5c26449d986420d52368c1850d6302d408642b58d621b4415a49b98dfe0f8a4d9c0a9074201ca197c32f065a181a10fc21f0ca126be6ef86568eeb1db43b8c72709b11dbe018804c8ed3043c316829e8ecf075c3b1cdbf06a91d860498dd88eb708b46664753876e39ea3a6c22f1d011d1663889e48e7b0ed41aa47398012328a140c60d05011076305841c8837182c20d44198c16106220bc60b082d1cce3ad874c8e2b1d6c38a472d8ed21d9a37dc7690df51ca63a9872c8d271d4c34946e78ec23b02372c6e70dc91b3e37386ce8d7f1b9c35f469d8dce1a72393c7290e4d1c8639487208e1f1ca4387469b8e521a6a398c7450e711cae3a2872a8dfb1d1437e472f8eea1cca371c6e30e611c1e37187068e471c8c39746d18e7a1b42352c73d0d491aa63b186a88c931dc4324476d8ede19223b3c7670c911d463b686488be31d442f8474f8e9e17c244ec2bf02f208d4178484d895633d241cc6251a210b3632182cc859f190c16742cb8c860b2a027c36d009d20de0bc8af0903b00246f9455f8c46157a3f5c331198d1bc60048a8e8ddb002454546eb80122a22370c009150d1b7e0048a848d87002454146b980122a02359c00914f91abe0048a7a8d1b002453c468b801229da344c00914e91a1e0048a708cfb00245374675801229ca334c00914fd199e0048a8c8cbf163c328459b8b26088a122c22f013e0c341224567805a34a21bac01706c90a4639186e0809f354c010804f03db190c0ecc1850601) (ReplayFast.packedGroup 6 0x1064384870f0e321d7c7808de90aa20a9474f89a895df11bc51348ad880e12fc52f846f15de3c022d2c60d03ce0db47608a2e897f18642d08579097e1cc41738ee4897f101c27886190af21cdc39d87330e42097c4568ad08323025c07f81e706da3b7425f81911d8225aa25fcec1102106461b681e7012e03fc76e8e7f0c860e0c6408ec1031725dc308846f096a3c04390871b0efa1c945b484bf09b613642d2818b032239f2786c7590aa237a2781c17f1e0539fe4bf857d1cfd33a62788ce89d9b17bc20c4157880e1cdc39d870d0e42055a4a7c81305be253a6f9c3d30b5d20f6766883c94571c3413e841892f73c04203846f15dd055e5688157083122b609882cc9093157427988ac8cd7157433540ff8c861944252809703ce0db4785897b0c1a212407f8dfb0e8a294c30c8579096a37ca424cf0b03ce18345158971144e15d476087370e761cc417187210ef621245688d2d09e21864203813105ce1ccc12f82cc945737ec780871f0e6215e45154f0589e22c0a4bdc1e71e0e255c6fd8f0512f53c2e2ae8cec9e1318642ce86569e0f25ac6fd89669e0b3c0470185789deb02bc12e48ad8c461512447c8ad0542223a767c59902693b366fd884081ff293c07f883c92e316642d08a5e8e8b16642d08a5281ff0b8c760409799a2079c1b683830b6a14b4766808b07620fb41e98af7094a0e6c1cb85dd0bb208442a8856112e2144c2ad86010c0617d407f848b0e8a3be404b8baf9d9e286c2348a12812f025c0c988351bd21d5c38d87350af231cc4234097982a2ebc6078c110b4a025c25d8e7c8e8b1d147828a0313ee3bd44ff4f0593ca37a43ab871b0e6a15e463989f892e31544289855b0c02180c2fa80ff12a625c44ab4ef5897a3bd24b8c97105ce0b34781c0bd028d03fe07f845f028e124c166810505fd3c062038dda8c73101c6ed846f0c7237a277fc4d507cd3bf600d82771df7104c30340ff88be03fc2494ef9855e28a277bc4bd14b125c675e895d0c2218dc69387570b421c6c63989709deb168463d4ecd87020ce41958ef107020cac19c86430a1a144c10b8ef507263b3277ac5d1075d3bce0518e7c9de308442894eef8ba21432296c643049e3bbc1c0833706722bdc1c985dd0bc22b8416386070a5a16ca777c3ed1ddb0f4c2ee4edf9dbe15e627885a10af115962b286569dd706ac2894ee98e1e1d7c6f44ee78b32349a772c77b0cb13b8e1a58ee18392144a76fc7330e6d3b76304860b12d93b6e2ce8d2c90470b5417188229db31cb43ab8de89daf204416c89409da311bc41a4ec18aea15f4575493990120b7c4a248079d8224e416c880697af0a94158878c97ab03340c98bd506122f5a767c46f08c6288a766c5dd0bc2156c2d94ecb8b42275240fc2d505c6207a5f4cbdb17ce13545f44ec985aa0b8c16d88189d8f15d44084ec185be0b4c4024ebd88de257273fc97f15d615d26bbc09d1aed381e2538e06800308bc000419981260662552c1871549387e1178e1e9937028c64d475b81361d6a0adc2d902b537ee2cc8dfa98e315f46384d478786351a694c0af1a5139b60578e6c894310242504e47846a391a3a9c0a10ea51d3604f874c8307060c73f4b67895a2d9a6e7c1851b9d33161758cfc801300246624ebb8c86052c00b814901160e040c080209cf714ac73d4eb98a4e206a75bc5ed093d3ad6173831a9d6717e41654eb184de0a7a757c61b0cad075600181d49ac3075c6b08044956f00c455b4ead84d20b32538c11314e204ba122c1ff048916b61e985ac9037000c40d4eab83420742753c189099535b601d80f897e70b8c17288e2974b2e946b68bf29d47128c2184ea1815e13aa74fc62b09e6151274dc8bd0aa622e274bc2d10422335a749ce93128a0ac43dd4e93855e0acc3d44ab3803e2aca748c02f016a049c079405f812e0ee402f4e8f8c0e0cbc746c4fb003531ee3088c7b0cad3a2e1948c989d070b44180452f8a5e2a52740c1b103e939fe1e884ca9cf717d42fd86011a1e077a356c6a90d5939e601c806e9cef00cc0264e238a4e388a73ac4ad02dd39ce25484349ce3101c20b4d4f89c2131a271c4e30ca11aee0e6851283df07bc35d8d4e832f024c0cb4e6b882a181a5d2c15902a22e92734c4ab15f9399e2868e618c0210d2335c4f30a190f9e33583e69cbf16741758d2c96e3013c36f4b6d89e6143a2a6c56309e6144a2a4c54d0bea15225b5c01f1a892c3e20584a9161d2da6308865696cf164c03683ae958b2b145b68b6502a62daa562cac516d205545b84ac582b205445b340038016000c5624e5b8b12143219fc025067e011a72bc6250c75393e2028416957b0c8455e47718cb61dc43be4e498c4e18ea71dc21104a938e62c881c71c6b2c6c1424e318b221452715c4f30a9538a60fd826f0599389e0d08e238476074a6bbc3e3160b2c1438146998066014a34bc013003231dc21946858a6a34da10ac1b1042a07d2341c0890b6504f6195837a80b705d41858d76800f343c0ee4001857e080c02d813d0002001c342405b8d321a5c35d86831c8e000c02d4e1f8612092a342c22b0d09387619c86069c3302e4008826b01e1385e0608455022938361f984e89c0f05ac55f80b70299380e398871e9c03102c6ffc62d0c0d37f625384e89bf715f425a8deb0bda17a46fbc5711be7)) (q (ReplayFast.packedGroup 6 0xce47768b210aa227a42bf873508c211945128a1d097e079c4d647359bd20abc3ab873513fd27a615789e892f70db413d493986da15941bf8339164215444ae863910ed17c62038d6e8acb055c04b427b880e18443058f01096a25ec419872104f61df42b285f09067182c780883319191b3e00c81f48cd70fc41be43938cd60b8c0a7860b19a20db449c80970d9e1aec57b838107260f4c7768f05122a16043b2872f1dae28b24b1c131059d1b3e49e82e3019a182c668836d0d760e041e98eed0d9e25ec431494f854a2392367c5810eca1b3c397846f1dae289249cc37f0d76053c1be83c711c70f4c56c837f002e022c515832b06723bc457a466b8c8624e44a7814f012e238c3288bf307260e5c782866b0735238e3218939129e053c04b88e30c1633441b687650e5e1aec57b838107260f4c782896291c7160447186bb0ac219441c0839312fb0f4c2ec49639dda3b5c4be494f86fa0dfc1e383d31e76053c1be837f002e0f4c045860b19a20db479b837d07a60f1c4b18f05129d258e1be837f0d760f4c668836d0eca2b5c397896295af0dfc00b801906fa0f4c1e3808b06da28ac0f38ad71e0a32b44be4939829e24e479e809706da3ce41728f0c9e7324e479e814f012e3ce43058cd106da1d9439786bb07020f4c7768ed712b13ce61b685811e1b1aec57b8381094a0e4c1e98f3911be176438e846f1e193cf61be837f078e0f4c79dcad90d753ce678088de9457051c5154939829e24e404b8edf8d763b7c1c0493986da33440a7837d01160f4c1bf80171e6e051c49c837f06560ce41be83d30116182c668836d0eca1cbc4b18eed0a263ce417f82cf03ce2b5c4ac4f3984de3a5c57a49639dae3bb44b14f37828e182c2bf8eed12c612fc0f38a2b94560b3a79ac26f16c60bcc3138e81053d3cce25b86569e63189c14f4f2f9e0a33b42d94f2d8a2a143c1a58af09e1f0a944d147358e6a3b5a427c5810ea23c3c2a8855b1db2213a795c60319ad3ca624086250c7d36562b08e5699d718946ca46cf8c1619243b68ed90d9e1c3c2a88419083a17bc19e8ceb050135be3058d6e9e4f1cbc76b4f2581961e0a791cb6305e63c72766cecd05013c86672831c9e3f0fc42ec4f1d9d023ac278dc3dd0b2a176278cc917124615fc7884f17806e01da78ac2a5133523a615288e89e2717e431d4e1d866e3872788c7511e1f1cc476b4f058ac21762776c55b1632152474f8d389dcb0a9447346bb8032004c35d4edf8112095457a4ed789e216842b84ec78b0215fc46d4eb7815e09526d9c5511b661762759c2db05c223fa73fc26f05e60b32586c05916191aee19c832b0d7536be01b80709a830abc45249ad9bce26b422f82ff1d6533ae0de851499a7117c0828492995b13cc2ad850f0a1a0724642c32b00352d0615788a2963313cc2ad850e95eb0f1c7764ad78afe3c12568cb19083929f6314854494af190c1378cc6949312dc669493f90f21684696439b87a616ca04bc0971492061404b8af70736089c0e481c1127e0ddc00d8277017a0b42524c2cb059e09dc0bf81469457051c53e49ad830a05fc167497f8c86093c11182250736087a49fc043195a023249ec4a515ed21461e383fe81ff022407f483d81120e02412c6290a9d208e2548af6904331dc21784310656207e06c801a902b12f424c480b8c3612f46f147f387020f1c1d7473b8b3212f463d4737802e0e0236dc08b07011b6636c893b05a6251236cc2db05aa26b2162cceb05890ae6045810c812f025c256806d05721b646d7814d02d51b6604580fe8daf1c6c57a4645802e004c07b457987e213a2277c41100350ae60ab8096837325fc6fd897883231874175865882af12b457b409799a2079c1b680971ac63a240dc8157103e0b8c16a819109de13c441288490a9e209c2f988331902208a0c8c40705aa0b8c32386450aee1cdc39d872109323c0425e88231042321441e88270c221ccc515826108c2379c40a41579d12079c1b681911dae062c2a881571016201476385991bf61cec406872119022b4415c8b4082af191c0f3836d05b224f42ba85991bf61cd40ab893f0e82118425284e507ba170a0dcc0971d1233440f3836d037218340c8818b0af23b043f945798c1a3b042a88851138604dc56b86d70db21b6c3ac87310e422b4424f8a57080610246f48579149211845298b038c52117a428c849138604dc56b86d90db61cc43908ad10af2294a41ec47d106f189422f45e589e2186476f41b9812e079c1b68191037224f4405896b026e15f42f1c8370bc617942bb8e03093d20de3b28b030e323ada0dcc09703220db40dc45a58be619420dcc8090c16256c2be87650e322b4409b893a8323358c1c181fd03f6004400a8019037206ac07c83810a26022404583ed07a60e5c1cc80510bba093c32882fd0d0e1b843788d410cd219f441b802700bd062e0fd81b90356143a07fc1fb00320e0204bc36d0c86025c07f81910316320478382e31079062e321818b0b4a32041718dfb106120ce203846f1e0228ac38e45a58c8632046fd89568317190c2d2818b05c620ca0c5c383102232040c545a592fe0b8c4284191812e079c1b681910c1a16947608a18915b11fc22f45a58322183404b80ff03ce0db42d28ec11be6190c668836d190222b40668832915b1834456840715de) (ReplayFast.packedGroup 6 0x2422367c8fd06e21b3a40ac4b50c1a1d9463c8b69072616641b888c08fa703840b747c19c6e19623d3cd710635178e1798eb08a0b12ac30084f709ea207c21a44a18bc61f041a384a106721e9c30684ab0a0a16643a887650e6231e438c85ed147a1f4c1a683450956190c205847915fa03645788625003609d43034505868e1e9c30686431476298c1b886510ea214143988ed719da297a3e0c4a1067212ac76f87c105c224b4497891b12e20dc441047c18f4e183425587c10b321d443b2873118f21c642f68a3d12e21f4e51c84bd1d5d17b62cc8371190e3c8c2b881e705ce17b4167813118fd1f0651d8a6306e225c43b28a5b0e3220522bac50d1e561452250c3390f4e12841a3834d0aea178e170890e8aeb1e9c30682a505621f042f187d306e223ac3a8876504de1cc463c87190ae91f4e255899d0fa62d8c17980e102de34ec18a45e3947626a41b88e7f16c604c40f385e291d70dc476087510eca079c3988c7913560b2a3d3c57d0b0224b2250c4ab09420b6c1708901054a0ac44758ed10f4d128630883390c1a1f0425082a50ea21d943988c790e3227a42cc8b690cb212f417389f7133a0dc42ba49f796c6079c7408c871d6218b451c49e99e0a26a2250c58f054a128444547c18c1a0ac415787c1140233cc2cc876513ee31e425e8b6892e3102c23c842e91bb31e439a484983b6197e2a58547093b0f5c1b143398956237204bc09707a2060c265818919cd025e13c809706da334419c849d0cbe3b7c1be83d3109224a625a8dfb123e2904498465f893a0ce404b84ab06da37ec49986cf0cbe23b615288ec8d9f37ec3068643120a194416d857b0725127619c858105c218341b683938eca1c643a88731096a12746ed81310bda17a42bb8de303ce27a219cccd1012e0db419c865f0d9e23ac49682a5125e0e4c410c929101b102425e8c7109311b3e04b83390cbe3344306836d05c216043a887650e6231e438c86cf07263c2c76b857512e2296430e84bd0cad1b3e30687650e3231e43a8873106da15d415288ce8aeb15d44d4465f96c6197c367837e8cbf0d1c2c784a191c62d8a19cc4ab0c1a190c1b68cad120224b416d857d0cbe0dfc00c8013066e0ce441087510eca203423c873118f21c641cb84a0995b18341b682e10b021d443b2873118f21c6465685758b3215d4791857103ce0b9c2f682cf0262127a250c5751e46079c1738963094126ae1738f22901b0a84406481588122052406c60d0ea21cc4321836d0ca2163c1bf8337055e203452b89aa995b0b8430685810eca1c643a8873114023b5c52f84f3195a0a844d44cad8c8609bc31588230c0e296c2018814934f09bc65644a185d612844d34ad7890e2b5a791c5990ae2179c32c4f1d8c86006c13a8e8e9e3718ac7914f0d8c86197a782c2f306313bc6195837e96af1d9430c859d096e2d5a1c9c40b07253bae38a871c9dbf163c0ab4ed196c60bcc0708e81086a17dc7584ad781c210da41bc58d15ed208e3218ad6872711e441b4097812e0e4c411858d15bb12ac57b482390460df41e983c7072619ac045837f002e28ac2c6832b06722b726abc4b50e6932b678e82ca99230b6c1708906991b18ac27d8606966b00d4053806e94bb12f425a8a5c95bb144c10885dc8727208c1c9837e94ab18042fb8a5495b307d41684ad784de380252ac1db0a9d27be3048adc93d30b9c1674823812e162c411497f890a2cd24b3c58909e6156c28648dd8b122bda42fc6290c0d203676b8a608d770f1c1e985de8acb18ac74743938b121aea04bc3930aca162c04b456587260df41e383d30a5b162478243978c8609bc313860687270e4c1b685650b122bdc4d1852d072e129456b88dd11c62d8c42f892714a2203452a485f90be16044bf48e391c607d246ec8dd12ce25a4406c5811019268e2c48f3c92ff0a944d1452d8b1614b44bf49a3934a268c406c4b5135919ae2c68ad88acb0e4c1b68589101a19ac4f784b513d2159456b88ff13e22fce2c089ac93d31624668836d06fa279c1e9857f1dda26b44f8466b901a0e4c4f4866b0b120db456b82af14a2295425a8565135a16044934ad78b123344279855b1dda14341e98343070119ae2c48cd106da0df41bf83d30d763bb433582af14a228dc52a84b5148315fc4d649e993d220362c4866b101927a61c9896719a20db425a85891482159435d88dd070216041e989e894831624668836d06fa257c1e9857f13d33bb44b489ad9dae355c39a497b894e051c168480d8b123b7a031c4ad00c50e4e2c48392812f025c406493d81961062471c4f71dd5213e3088f01096a11bc31c87210e3615443be87251097195c78d84d887270e4c425880d8d760e041bf83ed1019212e1c9809795ee025c1be83c7101b0f4c7824097895a025a1c9c3930cd61aec49e837e8cd712fc57b84a7094a238c1be44bf878e19aa1c9c3930c160db425f86bb07020dfc1f683d315ee17642568551101a25ec401884b05c23b44427497b84f620c2406c8130c72203249cc77d0e6912fe25f824f15ea15941be44bf8c1633441b68939097e25ec50182db0aca0df451e83d30afe3bb43b28f2714c125ee3058cd106da15941be83d31dda101c78084b50e421df439a8a0714820b6c64847358b42186432b44bf92f6182c668836d0aca0df41bf83d3066e))) (q (q (ReplayFast.packedGroup 6 0x15d4098886d0c1a1cb43b687770e4212d44d487350e8a26940c889f09213163c47585ed116e01e404b826f135604c4436858f04de26ac09889630c1a12d43b68721125a126c201839691d717b403c8ced0c8601e457484ad116e025c07d88eb0c1a283c51c857f0b0212d420382610c3a23f448e8b5d198923ae306872d0eda25c43bb8721026218341c989a9096a0dc44f38cc51335223e67680788bdb17b43a0c2e105b623ea2f6c0790ac23b7c2a888b70bda18340f3872d0e82223c2cc85c307be276c52089088bdb025c76f80790aba15842a888b70c1a09bc2f6813111d517b60f3876d0e4226a42f68f1906e2245a436c86d0afa16044d484b512621c8449c4a41848216642e245ed8eca1cbc39687410bda1d1452989f1147709042e248eb926e01e404b826f11d22b64327801104de2b641cb8015003223ac0828414946f24dc1378a0199ae2b644fb851092e316242b08f13135515d62c78575069625c23e0c5990f8126862cc861d0cad251603980a7063924661e8837a91d3280416848db89622462427c4f30a2120ce2c48b188bdb35742d084f1191515ae2c4851480f301e44ae80791dbe21dc2b5887106e237ec4ad8589109d15ae03c85ec84f700fc0e6407984f63b7c04b88db11d201e417089150ad6191c419456b85c23b9203cca370bce18343b28c790eda1c844d489450c1a26841c9861d096a098403c856b0cad28de51b82a5147315fc2c088e6946f0a944c7883386e220ca474c9611451236e46d8a0f146e0b844748926946f183451c8973146d28e630689731e29283e2bf8581122d236e7878a5084f7025c13d87ad1dbe17b446d8956928b0dc478048db9dba283c782894511b5283e763826f0eda1c3c3908ec7080e26a42f8841902620cf4062893719ae144c32781688bdb025c4a9427b9dbe09ec7828097141e179c306826f19221db43b2872118f21cbc5148a3b14722b640088019069e238c2c48a110bda28ba51cc76d0e4228e251dc5e70c1a1db4390826f05a228e609889a8941f179c3068a51124e28dc170897284f73c1413d4a0191c607d44fbc01100320d3a4f4c4530c0d26ae49b8cd70a1d25de2798cbe84f73b7c4bb82af115209ec45149a9880e35fa48dc57f0b02246a496c4f709ea24b213dc37104f525de04b8d4092e324dc2c7850d0a1e0d0c66c892c92df0d0c289447188e21f42492c46f08e61f2a436c57d0b022492434c869055221b24b2ccd108bd258e256858f002601a41a587f288e311c45144961854a222a49bc60309ee2b62475c0f702d120362038a508f5b255c75e89528f573a4c282c95d0fa20ab44f2450191220a844574475855e0a9444041b9975e06e219cc015082a23aa0dcca151452119450e40978a0a11d40dc8345069a025c20586250671025e23a83470c8612ac0dc8ae907f20d341a28097098a20344ad84b5128e12843d68c5f083e24b447586230b56166463244a18956038424384310bee375a0dcc50503710ce6475892c8373025c23a8347067206e42508cf30956190c328850110461eaa250c80d126e12824a3c3df12a125164ae88d9128a18242c382dd12e524de4ae846912a9236e46d82dd128d1b5e46c82dd128911d623a850584d203b4143447588ea3b7c36b84ab12e2190c5748097101a14143d6c7a908d6255239dc73b12b5141604b84ab08ea25c43218ae91dbe2034250c95b12a212844aa4475812e12ac23a840b19e610d407683391dbe06e428287ab92ae1cec3d587b08a0b208c255840b086a03ac28244758956259407089a908e91eae155893688eb259407084ab08ea258a39dc81f10e111d604b896501c203b419c8edf037211d43d587ad0262154416682e70e7520364b7896112ee0dc440649a98c0a258a4b9c37107251eb630087ab0a2204c466b447588ea1eb4236896e8e7706e439d8de90eaa31e47738e2512e51eae4b28403012e0ce40768edf135221ec43883711bd511d623a84690f5526a64b7896112ee26a41b884bd18e126a663f896092cb12ac21b896509212676053825892cb025c678886e837325941b881b892c71244217473b92de25e439d8976926711d423487c8925b09d400d814315b124863e5846d143909d613a82770035247e27b81ba85730ae41be44a187be0dc425047f38fe60eb209ec347027924662cc8b6891d7190c13a84f70c0d207e1b88dfa8e97121c32046d789562b5a250c4b30dae31ca04bc74b012d079e2bf85810afa247a04bc09709420ce41a3860d03ce0b8440f891283cf12d43a8876507261cc463c871906e2079c1a38a0e8f4b13c42d08c8b1a59025e04b874b895615ec57b46cf8b0215f449945e78afe160449045738aba32e204bc6cf0942025c30684ab096a0ce42b982db05c2179c48985991bf60dc449088fd12e23cd448c88e70c36102413086570eee1de43a5871509e2338448e87a50c46375a2f3c4ab1e1915ce19c84b50c1a1d443b2876d0e6231e438c872711d60e4c39a8371125a079e2cc86570cba179c2f482e70ae6126c0f38962925b290c7858a3e91db157431f48eb8956163c66f83ad07ba1364230842f086e1804302815f19ae2be2367c4ab0c86342c25083391dbe1b3a410c23f1d6920566ef8b688d9f12ac40a82db05c21b3c40f881505c2247c1b889291e3623b240fcdfb06e2) (ReplayFast.packedGroup 6 0x24ce49989f49aaf029c2f04d41865232fa4c6cc871d4a2202499c98d1b7e26ea490c933124134ee6f487570e163454696c417080a2b5e56b88a69a2b35044394d0b8c6e1d5463c84b50cb53416060860699e7021c17e4cf185d2357241ec0d7050d04f609e8e51107933a63168efa99c336b42874cb981ae006a41ec13d19720cac1cc883d1abd32fe135826d0035294e1a28a52997304f42c48cb9095a32fc4d985dc995b09c46564cbf98e6194265cc13d136616246af8c7f8d061772500c1091a0a38024d9c0391365262e22386068d772804238413d9316142410c8c7f16521aec09e4c7f9316086428481c1038e018403680390b1231fc2808cb9197e0d14669ccd319b303f400d4cd38922302265fc33d037232fa662c3cd07f532fe36c88b3116215fc2f84cb98b1232e42058afe9973140401c8cb9197e33cc3d54cbf8c5a0d3c1948cd29973162464885e0995b09cc00d4c9187960fea645c4bd1169321e17582ef112531fe4d085db18e734540104c7182be04ba4c5c06d1de2262a56bc2af10e9294e07689c893172b5c4c58a5301da1eaa61bc6eb0ca1294e255858914a52b5e4c5803900da34742c4834f003230dc56b81df18bb2dc43284ad7807201b41a7801915ad291625a8a44986f059414587aa88e311c450d4ad783f6088a4c5c589131612ac0708a5394a6194209fc13f02d1294e0108e4502d1262e2c4898b044600e40368d1d069e00640ef8b711342194468e816514a62b5c09749ff8b4227fa4c5c98b01c212ac5298169017a04040a649c99bba0a24135801a931700e403689c9069d25262d0898a8f7f252443b47bd8f7a1efa209c62d082609cc303488b896a222a604c4ab18ee006c06c8430980322845d7c2af10dd2da64f087ad055e22f25aec06d1b692d2606f828a95e3181414f4ad789262ace082848a93c327944ee846f13c12a16184830b17fd291625e8a448fb712d425e87da94c7298c18483111811298e61b830b1801297e01e834f01ee099c1974891915e224415387a08f1b0acc154878c930f0bac1748986940712d45014a538516140205cc0b90176181a528c2af1141292e2568aac94870a7c0c282fc948305340b34a3f9d3622ea51ccb7915662f0a4c2c26304c2261251bc4b510ed252677c88a88c7326d431c89b090d312f44a447c38b0627ba280c4750a0221f223ac47510d11efe3e189f48f7b1ef423287bd08e61efa3dec9ed08da1ef2519ca1b0fa2119c51149fd946632ea3e1c9fd08ce1f0a519cacd06ee330a500c90b08e61e8a4f5c90d08da1e8a4f3c90b08ca24324edc6290a8d24e6310840906e212f449c8eeb093126ae542845e93530dc462e49a580f226862538650873f0e7c276499f810e0bfa4cdc5f90c7925ce194836692e30f4c0464939897a24e24b1c6110eae1ddc6d9863692bf18ac2a3475d8b321d746f449398812110249bc0891e411c6638c87648caf186c38b86568b8b384c2e24931896237f2496c089099924ae244863c87e7101c2048a4a87d70fcc1f5808c92530aac3d449238b82379248ec6290c0e245e27c8e8c9213323400d48fd868210d238bc7170881126e2f7849a91d3372c3aa4887914a0aa4443484b8b160eba3d2c1a703df08ac0f7477d814616ec1188de48e7f36e439f406980d239d23a3cb490cb51cc6070848708611c961e98e1d070115c670185708e4305a40b5803501ed0ce600c833884f709ec286471f968a24aa38ec08b07f506462088c9482c31d1c26c41318e4a1ddc425409787a20df203cc191026201e445b80970e3a22ca098cedf032201e451480971436179c134816111fa16242ad88e9026226a438f87210e621df43d28a2c82c309a4321890911fa16243288161050d23f6508881f145d1c7625a840704d211bc2f6871d0ef226a4686813105ce3ab22f6c70d0bd91cee1858de28bdb239c20c4191832217b42b08edf11fa1cec4ab491392be0dc478348fd8c8609a4142828719ae141c0b086508e331c6424d48eb81d2072c14448e7818a0a1a436c4810c7d17b60c880971dbe17b44ab89511d8e12d41b889ad19da25622f6ccfb0aeb18ec3208625091906462ba85ed012e09e403c8191116e0b84323886d096a0dc44d68ced124521b61708371080e207c48985891e020b8438e87210e361c343be872510da2434231884a90db0b843128cff0c7e118420c80cb0f45212e30d84b7109515d604b827900f23b7c0c8886d0c1a025c13c80791dbe17b42bf87650e3231e40c888b7026233b42ba45ed812e09e403c81910bda22da447c4b71e1117b66768edf0bda04c4436cf13121117b6724860d111e17b4170891710da239a447c60d141e28e42c0886d9352101c30e826119d224722f6c60d10d9064603c8191116e158476f855d0bda0b84447885c8e8f1c9c3a3488f86e224a22f6cedf0ac215740f38f350c1a1cb43bb85ed0c1a25ca2f6c5ed131e12d44d045ed9aae28fa1c9c3df1431064645b8079012e064432382e105b63acc25a8edf11fa0dc47808dfb135a1c7448289030e1a157c4b38461067a39c20c8c5ed111e23ac2f688b703220e4a484c93714010e4e306890903ce1cb43bb8393096a0dc439a89eb198a267a484c097146e04c40f3886d8eda1c8439687770aeb0e4c25a89a906e21cd4519419191d617b445b8909012e)) (q (ReplayFast.packedGroup 6 0x1ee60b5816f02be02dc704803d190a00822f5c91b0db617aa3dbc4710bcb179445b416382c61eb66658a8f03b20c6239ac46f137d1b6e3048ed905ae243a2f5c9c71d9626a210fcb1d03d227120b2c37f09ea0cac2894163895a162409e816316320c6417380790bd615440b2821e8bd7321c0f688b70582179623788b283db321c2f5891b0bca275c49781ed12f117966938ed91d96179446f45eb990e269416041ed901a28f453081e904c607b22f2c2e105aa23d20b2c589163212b4287851509ea336c1a781650b65087e25685890a1e14542ec85db09ea336c05783fb069e0596045803d1481058e1278228827b162409e8163043e059425389a10bca17fc01b81c71c5e30fc6fe8ca7091e130c2608f20843f162425580ed0ca217f42ff843511d60a242848347038e01cc5988d5682cb087c0b1813d1a3a05940e181c7006e16242f586510bfe1a240fc8e2f0d5e124c37584710d7607a409187b908de1eda2f5c4ad00e6021c49b416582c605942f2c5890ca217fc142416582ca0a2a10fc1630b1209a457b8165050d058e09e816315ce1cd20f6c3710bc9058e09e858902c612ac32885fb03da2be44d1813d0b1212ac32880210bf6144c01c8af90db507b609e858902c612ac3288d1d06323a1472a86af006e16d43448ae7063a073403980190352057c1c1868d16e219d41198d5b070200240b986e10b520ec477f4163827a34742c48c8703da2c6459484a7095a058c5738319063a0b9c0538d5f00e6144c28a80110c0615440fc8cf1043e17ac3d686bb08e20ac41708d5d0f3917ae64388dd119e0b062f38915096a271416b8de30bd60b0246ecd271bd21d5463c893f05622372594c58903da04f432885fb0a262ca40108d1d063a25166e78b7083db04f401b81ed095a2b9c4a241ed806e04f468e85890ca207b4573831d039a30fc00c81a91bfa330c5b841ed827a1624328803703da268c01086db9d0a2b9c03941ed827a162432880371a3a01b40e68015003206a40af86db0dd606e418c8721020a07b236dc48b0926041418c831d1ace1b6c5b84cf18916124c08281031d05237e16b88de82bf006400a814d1aca022c0a1c381004104f609e81430956057c0768baf886a1746302828682bf050c09e85890ba21cd4033850102be144c27a84f71a75057e1378067095639540e082d102be2da663b843495030a7c0c2810e8ba3050c3d580e1028612ac09e8435081e05a40bf814c828716242e88643028609a45408286827f04fc15987da832318e46748190828717443218589134204f44b3873500ce050c2a8850116d209bc5d78513115617d427a84f71ad23ac4173801b01fa22844998504975f14041378b690f7e154410b82cb05ce22f44d2c6111a15050e03385890a1a145430184f509ee085c1688143003522ae168816315ed1cd63218589134917462c488ab0ba2129c39a89a10bfe23ac61f8baf01ae037c2768e631bf92ebe2538d5302d11cd62e888ab1a3a1cd423087ab094e13b409780dd187d1cd62e8813d0b121cd428985fb13411cd62c4813d12ce174425388ab006e073461f801909ee14342a884e909da12c439a850508fe24b40398cc3074924b6043892c8e6b2ebc39a4c878c1a3b7261fc3f1166117462e8813d0b12290c71a803710792dde24986ea9407224c304898905de09946c58858911b1824154885510fe22344ccc2dd19e1252668482670ed118e61338dfe8ba3006445580130b1204f427a8513039a14344b38d1d03f217440dc89e1082235c431c82fb1a12099c31686bb08e2181c15986af03d21e3a31cc9e11292261c31c8890930f0aa44cc49498372347468482671a0e18b4238815f0c0e0acc35786690cea0afc3c745d18032004c0e68d1d1ae217446e582fa92670acc69388dd8b421e722e8c019002615446b881cd11ba17444a48933120d25266f4875518f204fc63d8d0d190e25223adcc4d0eb60a3c61046399c5e17fc64945d1803215442568d7f1b5a07e468e8d091a0e124c0af86eb0ba20e941b68a030c7204fc6268c2d057e2fda3adcb77185a30fc3ad8c2091bb154468e8ddb1116261c3348c92911737a41548755111a222c46e4ddb9a3a372e68484930dd6324a6d6c187099535fe1f68377074935c6598807317e7029c63f4a03920e280c5f98a06827704ec36f48ab827a38e452147359bd21d5463c873511552bd657a837c948722845d788bc827b162409e86431542290a69dc4ab003603640a18168948704f432185891342290c03c4999932226542378998948704f43218589134200e40368061069e13d4521850f043233162f08cc50bb5290e09e85890a12332c2a8803900da0d3c32189a1067a1404137832f0c5a06e469d88bc843f0594097413f896a22a209ec0390b1204f458c855b1486129c6bf80610382087c6b88e41068a006c04680d9027d35fe4d98d7e9ae32ca42c480610432087c2f085db0da60082521cdad03fa26cc09e855b0b122c6401c8a43038635c42f04db38bf2099c65f80070652152a521c5891632073428081ad035218ac5214dad9b5a216a41ecc95197e20f26d6c13d0ab6162458c806d00c2070410c8dad1b6536e63158db5995a181a6d9c55b0bbe0fec1e485491d3e07726d6c5a707f617826bfce510bc135c601c80a700e60d0c65f883d0035) (q (ReplayFast.packedGroup 6 0x7b20afc64302bd25e6313892a92932d446a88cd100410ea600c8cf6874f0ea432783a6927f08bc71986c71c3d1d8e29387631c4524ce0188d00924f093404648eb807a336c07948df838e08a2448c03d069d2236136828691171214751431385ba090418947c385b21cb22a9c5530f85220624284e689b7064c26d480d8b6617623b9c7731bd11e3e3cb82b110e51e3625a8cfc8f17022c2d746bb995a33a2052c3610b4e29f2039c0a500e517be27a83450a1917ae5428c350622301a2b2c5150a1e13d41a7450589e237da0cbc02702ea065a238c53f0c0d106e203841a843f062417e413d8c56152a000c13d0b12000410f81c719960a141358e3e87f718ac63b8db483db13dc0e0850e832300f407b416388220cea000c191101a04f40b18001032230043e98504832300040b1813d0322259c0f6888107f611c41a1893f040e2242238c5891632259c01f84f30ab6336c57f85ef050e38bc2f58e0b112211c4375856487f704f40b1819103da259c00083fb0d760d0c49f82070f191aee1fd82b3027a058c0c881ed1102162458c8967007e13cc2ad8aff00f217bc1438e2f0bd603143c7879b0f2e24cc1748b450f3117be2ff8db287f704f40b1819103da22044b380010bde0d0c03c893f07f517be0b1813d032207b444089e10b122c644b3803f0ab6336c57f89871a12099c2b2849303f3014c37541ed8b122c644b3803f09e6156c28081ed0e5606b40e6862b03b60d0c14f854b0cbe042c22a8f1d05f906460008163027a087c440878b111607e40c882070926224446f8d0683231e2c2f3813d02c6087c4408079111607e4000888d092622441338a8f1a0e24fc0628e0b09ea1bac0c886bb118e0b74305876b0e1a10644e285ef05d2362a446c21f000216244bc41f983f23424238488b8f16058c09e821f110227d4483860b00f226ec2c0894905ae2baa41ec1cb10791e2e4c482b30c12058c09e821f110201e44468d090f3a1e2c4cc878e9103162444089a10bfe23ac14382851c5e014c06b81c3124e008425f888b190a32ca46fce0b0dd624fc27a834311bd24fe54781c304ce23ac49f498982c622824c3c07907f70fec42d49799c5e17fc3284949940e241c4dd85a109e2366a49fccb902dd24ce31485891632259c01f84f30ab60d3c57f835f08be29f42d38dac925f099c663492784f6224a48dc9dd08ca277a46fc5891dde0eba449ce150d65222e1be81d915e9220632189a0901b162400080ed11021d6c4064881886a18043ad84350a26103c64a480d869a20f4529475b868a103421a471f8c523bea36dc0dd00811aee47c8927125e241c174871e8bd738bc249420781be05ba102c207184e2edc1028c1a840f17ac0ff8207176517ae5d8820318310fee45288931b7e2202160c6511c8605aa0f6c58903d907e64c388bc83db259c1608b18800312b425384ab0c9a058c09e85890db607b410f83fb039600040dc891b101a13fc0fc88df08e107e625584a713c206e43268987027f099c0c84001917a07b410f83fb038607e40e586db095a129c255864d02c604f42c485b50002154457f8cc50bc2176c4068087011202b4679896709e6246c6d9883d0d76132c245832f198e14fc3c6813f0eb500060f6821f07f6070c0fc81cb0db612b425384ab0c9a058c09e8589029e17ac4b3855b1236336c662848b098a021c0478cf318822f0c6098c2f18d20534627817700022fe22f5c21f03da129c2f582b31116342449982e90f1d17ae25384ad0db607b40b18de90ebe1c9c49f85eb18f524fe2c4859513fe17741ee8d24923716244b3855b09e618a457f8db30c0d237e06f86bb02fe059a2f5c4b50bd626d238ec0870e39203666286830bb51eee0bf810e8e6b00fc28646db895a12ac3268163027a07b413d821f07f6393435d86db1a0e035c4a48d3712ce18ac52f46db91221e344c482ab0f751aee71780df04da29022f5c91b0db50fee0b181ed043e162458c8b49151e22444468a02858300fc690834e84f733cc12a421f82c6290a105c68304a907b6253807883b3022412a4163827a16240b184a703b1058e09e81630b1212ac0ec4163827a16240b181d98ca205ac0b78e09063106b630181ad04f5058e573880d095a058c0f681d908e21aec492821f063a0b5c30481bd047e283c0f4820a843f1cd44e541d983da06e44068319020a07620f6c80d095a058c09e81ed0386237c18c831d05ce07cc129893f018a035c1fd85eb0926233c48a821f058117ae0e182e70396124c2c485eb15fe25e45338c910036379c27a850d067a22cc20e870918f2322c68649798b12258c385801b116613d4569841c8bd715442ad8de91a4e1d5463c8d0d096a246c36d8eca87f704f440681ed02c6072c46f8319063a24fc06284ad04a60b9c24983010116062441e83fb06fa17ac24988cf096a2d7c16045eb8c1213d42c4861112c61c2c2f585d90a1a165419e8659083a31e4507890b137e0b5c3b245eb8aa2156c2e68de90eaa31e468684b50bd524fe0b38d071c4124de0bf80bd0219237e71780df04da237a47ac181029907b640684ad02c6162439588f519ea03740e6801909ee0d3c4b3850d0aa20c6417381ec91eb058c395880d027a237e0b3814d11bb060418c472b802a1caa406cae700f1058e09e858902c62bdc32885fb0a26) (ReplayFast.packedGroup 6 0x2a4c3924d4f846a373203ec9cb025e272c5b2807d01060ec40828117051a353c5c983b507660ee45c78b91173629a45588b8d0a2e15047438b850ce2346c0eb4d4f93962d9403e80830762041408081171ac22e3c1e08d4f172d35861468a9314d22eac1b18b8d0a2e18ac19a8025052e35845c249cb8256272a666c22d1da62e224e5cccd13962e4a666c105076a0ecc5c78bf98fd62e424e5c9cb015a04ba4e5c1010762023237fc32f19991a565498e99008a2e0c00e81a9004a006c1978b8c83e702841d986951712272c0f987031b9a05dc0b98b9716fe02f437f8dcf15c72e540958e628dff16d42dd839517351a561ee836d048f2aa41d38387116107ce1d983231b860d5428b80a1139607cc5cb817709aa1b9c37f8753048e16d42dd80890b622e6a0f9c9cb07660c8c6e183550a2e148c21c8df915c605d40b98b8b16fe323c1468299170a149c75581d10d2a2e6c5c1819f170e29ac53c803103e60b245738cf295c7272c1d980a10dce1b041918dc306aa145c1888b1904962e6c2da8a6a939708ac1168231170e2e145fc8b9a814708b41da80a301120f641e98b9717222e040bb84d50dce373437f8dc3048d1afe188819c848f0ed41f18523070e10ec73b812b172908865c480a3046216ec6b4824703fe2e1a0c1c18307d106d60d48b8315c606ce5498011003206d40d986bf036206f404480ad01562e2411081b1170e07fc5ca8b931702135c00c8a9306c6114427588628d7f11141b1808900a114f653a8dea897302740244201814617041f4418387861cf4754835904022e4425c8183172d0bb628d89cb194508362dd80a3037a08ec29383c3152229f470a86c50e06269412383e905ba0bb42c084bb0c92378c35f861b0c3a14f41064e158a4e0f0c6e18df906aa380e0058e229233027c0bb89189bff027c5c04d8f9bfe363c5c34dff83120b246a64d8f8ada33445c84d558566012a48cc5b90a3a08b46aa8de5033e069c0fe81f5170d1cbe5cb86f982ee2e02193c3b306f1060e2dd80a3076a0c9c1aa8dc30e060fa4267818316fe15de0b98b80864f0c7c6614201846216ec05183b51cfa0c8c19083270016028c1da8a910afe0e3437c86fd0e5e1d442bb82011b1e0b4c0f7472992321ca44d249cb9bf61bd2394c5bb0462028c48c824705ba146c1da872906b21bd46e187230e0637342ab858107d20bb425d8de08e5316ec11880a31232091c16e83b515221ca43818dcd07d2160425c861b05da378a394c5bb0a361ca42aa49198a3616ec05183b50d8a1b246e1870719460d644e583e9063e0c8c25b8383172224645cb42098dea19e41048ca29bf71c8c2aa4df784960c445c04deb9a3e2e326efc56d1721376e32a8b969ba301840b74457850a341c01d80f2889b0ba444b4445889a1114303445188a2115c6874b05813a2c141c24dcf876a135c1f44d7d812235f21f2c03d01f10e161c283e4901f04043d547f1819a1e023c8cd691a6e089a3c2c2d103020b2a0cac785107e032c407418f8f221fc40ca818f0fcd1fc6454818d0fe11e463cd879103261e026e5c2dd05be1ff26d9c489090213120adc19302b536a6205885e99270cf46b84bed8b5e3a7a5edc3dd16652f46202846508312f3e2c48b3e8ae32e945e7449986e215fc2b884988dc7164c64945598bf2180c2a2401f803e15645ed86e30cf52f266d48bc8974f2e9c5f6815517a136b627185e0975305545d44d9b9cba2f626bfc58f1e5935c62c7850c9acb12a41a38e61130d35762c8834d1dc1355e1138d49814e01c269dc4f70382261a692c2e50e59348632785d89a1711fc2764cfd89aa05dc0ce437386e60c7267bc927063533c61d08ace805b00b409748439086032c4094b1981462c62674c61d05de0b646c84cc58a9e001c1498606997316440e38b6c936f1644287490389520d1c21746bb8d76006a38bc90303d226da32dc61b0e2e196a653c4050c36389425b84630e2d326e253814680e7193c112402d805a01ca648c14306560082645cdab094611dc63dc03d085d31062e685ac987f163c28a4c27895610d254fc3f1153d2e7e0ac8151173d2bc62fb8af0983706a414c81dc97e30f0c75c4bdb812201225ecc17501421a425d5c3c906d12e865d0815502a22eaa5d0cba102b22fc25e5cbcb17092f4e0568c99002601425e7cb95179e054c5ed4bcd979a054c5ec476387861d8a5e5cbcb02a62f4a60ccb8d170a2e3c603c3c303421d8e190876297f306c429881de97673aec33a4bb18c2e18544c94b51810e022c1fe4b31807e2ca61a2801a963b0a6418a4b19846235244d24af981560c7257ac0ad00a92bae01881cd0b221432569c1b103b91eee05e87ba95630f3c198836a950b099c01d828694fb37441aa8a6780163552530ce7b1a6e144a529c0b50221292e0c2811287cb0ecc1f24a4183b6073251eccbf0036034c1434a0789f20d7c2a54a03880a1194774841893ff03b468349e189520eba4efcc77085d277617b83148b8b1664308831905ce2cf43bd866d0b8925966618964918315f42bf88c09397028c55841f3839a33e40f949c7815a062400645238776148a4dfc58b14fd19be3378636936b16447308512897f0df42c584bf159926a60db8e28934b08c464d499980da292a398c4ab0e6126262c98ee2930f163c57c41ed8b22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14dc5cd8235170a149c11945379b6e030405f8017152616cc28b8537171e3794119c1031b6e02340478235170a02f45bf8233077615dc53e49a987aa0f3c4d44db79b6e02f47014e119a7a2d92701cb7f0cee2e4c1e38b91079632a26dbc0bd16fe15dc1d88235170a02f45bf82331c6637346ac8dc31c222e6c6db83cf171e149c70183b106a936de05e8b7f04660ec411a8b851c222e6c6e68dc3172212545cb83d5171e149c6db4e1187b20f4c4d44de587022e42148c08d079a2e4a11ac0bd16fe030405f8233152638441468299171605e470b8b8f046a11c45cd8de51ac60f0c5c38e8d1c660a4444e830b17013a366b18b870206023c33b808d17260f1c6ef4e179c2202fc0608a93053a181c00a853b03bd150e29d85430c0d384600a81dc846b00540ef4233846600540ee8235046526a65cb8495172108d654980bd01820a7414c8b8b135208d26f2c273017a0a6416644718a7211c2687c495099a2e5a119c01502062e1411d822d04662e6c5c48b871a1e07d402185ae9a1f2e141198b87002a07ec11d8b9b07a62e441ec8b9704662e1c11c8b8b059212545bf4caf84762e6c08183cd19991ad60d8801906ca2e6c5c383cf1bbd027628e823b03a61ad4383809c8347145c00a801102062a4c33b8115021a385c3148117036e33246878b8717062e146578b650346346c3388e989b8f09c452a8c8c9b630ee41e18653172508d611a8b86933f0a344cf4d7597360ee411e8dcc95330f0c6d8476387ae1cf608186aa808f02bc0818e1117362aa45c68da51706011c5c281a10ec6194e5798b8e822719545c54047815e0c3c32940058df219dc1e182370dce19c400280470a4e2e1469b8a98808f08dc1e186771b91001633b86911cba1b9c33881031526145c39e8359000a10e40238117021e044c13980c112ed333e33b8aa917022e340bb8dc699130c0c33b8b8102ee35d467e4a6b84b20f445358b9119060f445c88ea91cba19ec33b821115332a645c14c838ada2e1a535c1030a2e29ac5c28d69011a2e1c1ec83d1165b377c5cd4a6b8a2e149c5358b9a8b630f44355452f83fe379225dc0ad07960de6081808c85e30c544504245820608c40b8c6ab1711040e25d8b9302060edc1784103991212ec5c9867702062d945c085b1171e09145c281710116021c11c8b2d0d4a061c5cb84d50616067408b8c83089e14bc1b1410389762e4c33b8103048a2e140b88ccf06f12b2e5658b828cef02845c041038a2e19dc5b285b1171e022c043836506d2004c081804c995312545cb46778a2e16c45c78171011619dc1b283291d2a2e3233bc245199e2e122d8c245170a06145c5823909762e4c5c080a10cee2d941da881b0a4e2e6c25d8b93170202840b88245170a06145c58239030e2e5c65485b50116145c2d846779d1a04ac33b4e8d89762e4c5c08187172e13545ca84eb190610ec3e581031439320e7468b948a5f004c02644bb8a5e12ec5b280871a3e368c2b584bb16ca021c0288013001e368c2978d7f16a114be5c08245170a2a4c6418b89045a027c2974c838116021c2eb825907fe320c5a8452f830e2e5c74e83c10a5e2e3a74ec4bb16ca36945c181711c6635641228b85030a2e2c1478eaa8a5f0f141de8b9b17220cc42974e47842239b225dc4bb1a7b02645c04ccf8472322225dce87097609145c28187172e012c6fa8d3d191306145c546b7836e07ea25dc187172e0f045c7808b030e2e5c1de8ccf17210bc60c38b96856f08c425d409b81360c241178e9d05e207f40ff8b87056e3222122c24516ca3a8c0808677810e0152122cb81023e3a945c08099030e2e5c0bf8b7f030a2e2c0b88087008a19c433b86791bea1adc35286c71d5a0774569819f03522e1c5c182451a9e391c5c483c5076e07f412c8b9b0b9e2e4a756cb81030e2e5c0c28b8b02e2042c0808799061612dc0ce4ea59526008c0128b83171a06a40ef81dd0c560a5c08386fe9d47021c3294e8d82462e02743c11f17012b2e2848b8c93a3084412c44bb8b72092a04ec23b07620f541e483cf172e2e4c5c8809d064e12ec1f445bd830a04522aac555171616f45c3874985322b4a2aac22f047a15522dec22b046e15565c48b9b0a3f02bc70845198a420752187c299061e27445c9430f95522e345c0829917163984050830f1596077a187c5170a6a14c45c78b9b076a0c8411e8dc4834b008c25c86790e4606945cd85b70a3615520d2c023097219ec38386711b020f4c1ec8b91172e3aa4291843d0a3e14640d2825b8ea62e020d2c089004612e433b86a50ce61aa454885b50b7a2e0467e8303061e096c3a481fd034a06fa67ec09d023e33f2742c2970c0e0cbc0608c7708290bb65c6832105d939f66d18b649ceb16ec7794e6182ea395614c8b8a9ca30a6408a8e45817e34120d1c1a30466074a24ec0af17260ecc1da83b707722e445c78b9717360cc422c849c95632a4c1d983b5076e2e445c78b9708a22ac263ec439022931d663e8c75171e145c1ac47a1972a154431f81250c6a1e82654c3b71951390e29a889b06c938a628b85210b6217345cc4e15811e012a585c07d020a045c0478089098e29a45c783231615131e0578b931702023c0448087171a0e1c743867b0e0e0f8c26784d5098e2e5a6f5c175045e1b9a585c3551616012a6e7c297053a) (ReplayFast.packedGroup 6 0x5c60238e108093011c5b281030a3e2e4c046867707620f5c1e98b8f17223aa437a8e5d1ab219ec0248ac900462e0c69b817117090126081851f1726011c5b283d317220f5c5c78ea91cba19ec37a8d59076219dc0b88b850a7e01240238b6504662a4c0128023171a2e0c69c81a9052e1bfa0b8c04716ca08cc08185191d86012a023c10302e22e6c0d98517008e067c5c481e30b4e02320cfc1b30a2e06d402381b30a2e067c5c781711736040c1da808d07a6073c5c8870306463afa023c1b302e22e6c0f98b850a7e14e40238b9901562e240568b930b82067c5c783b50a2e2e040818a930576080438187051b861b1c1ac874d087207fe7288b8a83e7067c5c7804703e62e620d9c19f171e011c5cc81b3170a07fc0f9c0ab015a2e245c982bb03e507fe0cf8b8f008e2e640d98b850a4205c45cd8b81020607fc1068b890a3e0c3c5c9808d17220ed41ec8323172e0d546558752841b067c0b88b9b020602341e680a3172507fe0cf8b8f008e2e640d98b850a4205c45cd81030b6a078c5c485c10521078e0cf8b8f02e22e6c5c081030a3e0c3c12e8b93011a2e441818677076a0f641918b9706aa05dc26a86f31b861a94381819d07c6045c73b838683672e040f18d6903be34dc7308b8700222e0c028819f171e011c5cc808f015602b45c48b93045607fc1da8922833f0bb40cf820d17060cc40d98b848663011c5cc817117361d8c5c482ed015a2e4c2e0820d17062e0419887050d8e1d345c587031bf237fc11681a104960744181899e841b067c0238b9902e22e6c3b18b8905da02b45c985c11a6e2e1411683310e0a1b1c1064331833e011c5cc817117361d8c5c482ed015a2e4c2e08dff07ae0cc41b2419f808e2e640b88b9b0ec62e2417680ad172617046ff82330a2e15045c2822d078a1b143648df90e0e074c0cf81a1170600c400d833186520cc45c6838517210f160b88b9b0ec62e240238b990a822e1411682ed015a2e4c2e0820c85db05c45cd824587ae0de20b8c047173205c428b851d170a343c0238b9902e2146c5c7851d170a145c12281b38366077a122c047173205c428b851b171e14745c28051113626020b8c171036b2e4c68f80ad008e368c42788b882e305c45c7804717321ca45c480ab0b6e34ac17641718b2a05c40238b9907922e4c2db81b517122e041ea8b9707922e4c26a8047048a23444668d2109d10916044804700ba34ac42741b582e20f3c5c88b8107aa2e5c0bb83c9172613540238b990b6e19dc1d8808904620f9c695838682e3040c0b88245170a06d45c083c5172e10ec5c58175061a12ec5c983b916322e4a21dcb81138e07745c98e61077210ea1e2cb8102060f140bb808d015a2e4c21dc311163109161228b97078a011c5cc8b81020624640b84245970209140ba81731716363c5bf4245808e2e64122873d171237fc2dc820d04661b143608df90e9e074c7138b91033e2e0c19880310035091e227810e841b37fc6fb41f3845a0ed429082010e06370c6fc8a6c808f08345c98047172a04ac57a4047841a2e4c056810315aa2e040f9820d172612ec5cb84d3024615442e58b9b078a091c21c8b8f193e00cc5c68a750de61a941a9804717110d4e6ff86be848f2e040bb84bb172d0836081820d171202ac1238353172e0f440464353896208345c482bb07ba07cc081830f17360d4c22784eb116d0d4e1db820d17122aa45c682bb0cee07cc21c8b8f06420d4c6e1870307d216742cf8cce861f0f4c35541f38466040c087812b172a10f41878b8f17260aec0f98b9709d610ec50e41f38466040c087830f172610f45c78b8103e62e4410685b117110c3e21e8b8f0466040c08a89cb02562e5408b8b8109762e5c0bb84d308760c3c5c48dff062206743518dc30a790c3e2a885cb173636945c18aa9061e306221ec7eb048e2f4c5c9424797220f74106824717110aee5c0823309aa135c5718b96841b2e04188823f063a22820f7c3b513b1073e5c083b507a60f645c88b9703e613541008b9881472e3c5c281cf170606840518b9b1c4637e43628b81062226920e7c22d0cee0ec40448233020608345cd83d307b22e445cb83230df238cc3738dcd1ab219c46e1835318fa0a342bb8e7c814708b41ec8b970cee0ec40518b6500461be459741b197360f4c5c883d9172e0c8c0cf8677076208cc0818a91039e06a40d88b83170e08ac0ff86f90a5e37340f785c11b860d4c1aa856f18fa10fc21e8529057639526fdc3d7079e2e6c5c881df0362320a377c17d1ca911461b58b97076e19dc69b8b830046353c1eb83cf17362e442288b990b6e0124582867b171a1c1c19483e909a22e54227836688a31ad4377436b87aa2a4c6f2836b08a2077a6f2c01903bd353e0818ab10119343e69b8b8295632e0408f81e31a6e2e0c0118b81015e2e4c0478e61008a37d40ef8d6915622e1c6a78e548a8708b46ff8233020637d46fc804b1d86150a2e5cb991a1e172c5554db7824a012a687c3cd06f132a61fe84a507fd075e146811303ae2e12089c29902252b066fd867894cf1d2464146918a4e0d6e3488e5d14ce0d6a53ecea917211f861e48b928aef1f8402445438fc22b0229bc3cf07ae2cb211ac54306c908ce1198b911b6e1cda119c0bd16fe08cc5c7823508b232a211ac1031b6e02f46878b7e8467)) (q (ReplayFast.packedGroup 6 0x2e4470a8dcf1bea35d2006c23302060454087807d022e000c044804716ca29a400680b1098e2fe2006c2330206043c08b81150006023c044804716ca2a4c0578d61171232645d58ccd045e13e431581ff1709000e0068b8f00060de41ea872e800b36dc5ca4003820602340018dff000a2e14116800d171e0f3c5c883d5172e350c360802317260f5c5cd85bb04960c0c0128b87020601245c582fd059226a45bf4049800600145c2822d1bfe00345c783cf17220f545cb8d430d82008c5c983d7173616ec70f402580462e4c024800d171e000c0028b85045a011c5b28dff1b4e373428b8df5004a2e341948b39152a2cb2012c0250971008e0068023171d01260068b8f0466040c0408049021d02060068b8f0466040c03e8115009311645cb83b7077a2e4c6cf8b90801b08cc081800d0102012421c810f00fa0452006c005170a00345c9809d008e2d94001822d1bfe206a04ec5270139012605183bb00922e42051c00d1726000c0028b85045a37fc1ad8691013b14842e58b9a809300345c981031b3d00361a88003000a040c051808c800b040c0028b931b3e2e44024800d171d01260028b930047040c56a400d800a2e4c0818023001a2e5a011c3bb000a2e4c0018dff008e2d9402485cb173608c404e8dc9165e145c0118d0e813b05f45338b8a80930c8c0018dff008e2d94081808d079a2e6c28d85b90412328c36387231cba0adc2ab867b1aa900160018dff020600145cc85c1011a0ec40248dfb171e1ca45cd81b107b207945cb86ef053224fc5c540499732000c2e083dd047e01245c785410bbe22ea024c517000617043948b9b07b20f4c5cb8b911d52370c381825a800b000c0028b8f0092145c2988b9b013a011c5b281a7097102762dd83b51bfe19c433d8d810e0e060a024c005171e000c11f804716ca040c69b8b83004612e433c86c70442077c0d8808c800b000c6ff804716ca08cc08185350d0a0dac5c18b9700460edc1228b9b0d6a08c42dd81e5034a1bbc5ca81711a89000e0238b65171201245cc8003000a2e4c04e8b850a6a114204ec103013a2e0c0898b87011a2e2429b8002822700145c98b89000601245cc804716ca040c04689d10a120f3c2da8b8d17220094582409d800a2e4c5c48003013a040c08986711a36389c2928b9a8227011c5b28023097100165c4810315aa000e1bc8b8f00922e640d1864f000600140cf8a8b04ba2e6c5c981b3170a156c3c84005813a01240238b65060600145c28b81039e2e4c0d98b9b07b2044c5cb81b50de506ce11d81b2839f011c5b28b8101320ec411981030b960dbc1e38caf17362e5c5c881771b9a370c6fc8d4b03ae31f20d9c04716ca19dc5f841138b960f4c53e8b92800b000c327879100922e642988b9b0006093c0238b6502262e4c5358b97000a06cc5c387491715044e081836f078e2e5c0898b908367011c5b28a6b1bb5000e024809d07622e640238b65150609645cd85b50bae2e4c33b8d8d0006388c5c28df11706008c25c86710cf636043838ea907d22e441e88b9709aa2e020d1c049013a2e3c5cc804716ca2a4c0d18b9303662a0c1e98b911d52397433d84b90046086c5c141b387622e3c0238b65013a068c5c986771b1a000c5498b9b1c462e140d98b9107a22e5c0028b87042a19420dac6a519f906ce5c7804716ca068c5c98b9b00922e64549836d07b629ac2e986508347012404e8b99008e2d9408185cb0bae0dbc1e38b9b04b22e5c5c881a3034f00940118aca8347044c5c281a31706391c64141138226069a0d1ce270d5a068a0d3cad31905068e0fe81a1037d05c608b8246813b02745c2851700922e640b8819f1736149c5c78b3903462e4c2eb8d2919420f2412b8ca91559068e0248b9902e2067c5cd809d170a149c5c7851716722e441df823b008e2d9411981030cee068c046825507aa08445cb8b830342008c37c8dcd1a8a37e476241a589a22a1c25c41a380922e640b8819f173602745c28527171e145c59c8c831721067e2e6825c82e302745c28049173205c42e685d717362e4c11d8527171e040c6d8804716ca02341ea8c89172d05c604e8b850a2e05c45c785270b562e6a0b8c0490a2e02745c281711726040c59c808d07aa067c1eb8b9a833f2e5c5c883b3008e2d9411d8c8882e3040c2e58b9b0a4e194a04ec51700922e6469b8d69013a2e4c2eb8aa304b1027628b8049173235a45c381031cca2e6c0468171171e011c5b28005172e0f446ef4049808e2d9408180490a2e02745c28d4f1a6e2e0c0b88b8f0a362e6c28f81a482e3011c5b284510fc1027602481030a3a14845cd8525171d01260248b9b020605c404e8b8482e305c40248b9b0aa2011c5b28103011a0ec40cf8b8f0ab2068c5c983cb0aaa2e5c0d98d39170634f40d341b3808e2d943778d3d1b91068e0238b6504662a4c33b81a7170634e40d4862b0dfe2e340f780251cba19ec25c419f8466040c579835d1726067c00e801b03b6068a0cfc04716ca040c5798b930b6e2b0425c4171808e2d94081819f170a353c69b8b8302e2069c5c78af308a22e4a0d3c04716ca008c5648b91078e06960d28b92833f01245cd8103013b023411d804716ca040c1d8817110362e3c57983d5079e2e4c5cb8b910b6e0c9c04e817b02fa069c5bf8b8b170e0b2468c81a11705) (ReplayFast.packedGroup 6 0xb0a2dbc7e30fea0aa43f345b589e62baa19bc337125d16c646a8867048222ba2d6c127016a3684087459f82b2016a051c0a3004116362138cbc87cb35b41f285128af3189c6eb457787462b3a2b7c2d905aa204a2acc3f70bb9155e72185351bc9155616a87f88aa7044c3c380cd0f61080e3e182e511e502ce1dc8e74812b009c04a8203016505560c283191c99033e0c2810c816702cc0aa80ce8a87112c0b3454191ea059a29fc0af07fd11ae21c8921145211ac3e8453d894a0fc42f083ab014e14ba29bc921144514be1d58e7907491496106854e845b12d41164523802e004c07c422d826e08b2290ccdb07c914762058ae4818f147442180c9018e25b228ec7d90f1203343d9451b8c161834439451991460abc43844f987e21782277c711050113562fc85ff0c0a1ada05fc0bf0b79134e4b0895681ab0354072801a89a3161451d44c78c363cca25dc6430f7112e61da8a74893b084c4ce417d8c5205f224dc4a911f911f62c58a9e88bb18a45034459894a3832228c40b1915112e0bf8d4c887f17cc2fd85ab0a960f5c2d7443d815233c221dccdb14bd10b6309855284e709cc682440187721df21f4c6091db10a7614e8a3287cf09c464643e38b123bb21e7c7eb1d160eaa1e2c03b1a010f0625284ec85db08ec17641cf8bea180c2fd81ce877f164456e41578b26055a1dec1df1a6e13dc28743bb896e0bbc6f142b78b3a0ada0d9c58303650ece27983950a8906ee0ed81ba870f182c5764385894e2d6c18c437991d218da1b7c1370e310dae25384ec86cf13cc4c3435b86121d0a1acc6590802171a1abc47d19d50d56318800086a70b943b5433189462202193c4a50af10c962ae8e48864715f43ae430f8b321684532409181222daa176c3c30a4e1d9a161ca3d01c6341a107c2e500b21af410742bb8b0e349215bc73f0b850a76148846d08e6284a148c7c708ca1f2212dc72b1ad9092e05a89aa848f158412240d18c8609bc17980d11cfd09162c4850e846b266c14242338b3a34d432e422d9a1a08863bb86d50e36126c161421b84361fec16987f884370b7416b8818842b0f4471642118c162b42106c33506c50826008801501e5080600a80191afe27da0cac1950402032406687ae84031f54063896883ff0e041d341f3817613ba0f2c267125e24220f1caa7038e01f20ebc1c71391075605b814683a700d403841cf866a0d9a04dc1c70c9e026c58d8288838b050c30341b5954e14420d9c3df0b8506c62c58c80817b02f473f41a78b1a093c2f041a5997e0a220d1c5110c060a220cfc3491ce5060e5428a8e82fb13e41af854482ef18246c941718b2608a2092c4a309d9048600b801301e1044e08980c901962042089c841018e25aa081ccdb193503463138e491a063cc473d898b0f7502c6325851281470e546a8409d8816240a04dc345069a10b44e4408185ca161c586407d8b22144a025c0d1162101260e280ef0511011e2c98b5c804b180c2fa829e80470e64778400d85920532005c1a90dfd000e0238b651702047c0068003000b04143c94003800a0034001804716ca002c5c28ab10c520092005c1030466043400680470046002c6c08003000a02bc5c9800d08720ed46a3852306b22e6c5c885170a4231045cc4025801636040018005001a10e40238b6515262ac428b800708aa2e3c24e8358804704bc2278b8e801719c40018b81011e011c5b2811f009500160238b651712008c5c285430d4600340028b8f08b22e5c2278b951712011c5b28b81024205dc2698352800b2e240118b85045a003421c80050ce2360468d8025013a074c0058356804b011c0588002800b011c5b28b8900462e1400684390006023c0128b9708960012012c22d07821be4001808f008e0c945b24023801a000c047804716ca08cc0818023021a18b414b80250ce23a1c34a402580fa2e3c5c481030466008c0868299171608bc0248b99020608cc086800d0c5a011c5b280250f42398c5cb4049820608cc0868299171608bc14b800d0c5a2a4c024852b004a181c2298b9680931b740818233021a0a645c5822f052e00343168003011e2a4c69b8b8300922e547318b970dde350c5c886550e4a2e6a024c04716ca0a34092804880fb040c1198023021a0a5c006862d000602245498455066a08d2011c00d152604140118b8f08aa11740034023801a041408b8003011e011c5b280230ce23a6469c8b82804736040068105171210e40118b9707820094118822b173631d45c340258782000c04786f90dcd008e023823315490036001808f008e2d94119810315260454087811700fa00345c78023171200945c28299053a0a5c5c586950ce21b740408b8303521bfc5c68abd0a2e34da040c117051a011c5b28049813639845c04025804600345c78003008e009404e80b0804b008c5c4822d008e2d940068b8f0466040c08a810f00fa000c047881a804700345c7823302060454087807d022e0a34001808f008e2d940118b8b05322e1402586711a36075400180890a4e38a45cd4023800600345c7823302060454087807d022e0a34047804716ca008c5c28239152e2e0c01285170a4e14845cd8b990b9a142426385ad17210096001808f04722e040ba86f68047000c5c08175008e2d940578b930466040c08a810f022e023c55885171616))) (q (q (ReplayFast.packedGroup 6 0x1bac74247298c6202b44b38833007e13cc31585890aa21df439481050a7617bc20588231b7232443d7c10b05f90e762c486430c9a0e0417e8b330756086472640ad92ce20cc01f84f30c5616242a880ad073a17bc32f81db07f6390414c8c90873b0e744b38833007e18ac2c48551069e2bfc66d848b03720ca471580270dd625dc0f2829315c206b21cec967106600fc279862b0aa20d1c1a1848b0372197c0ed802700361bac05c8d07039a069c1ce8ae8815b259c419803f09e618ac2c485510efa1ca4082853b0bde102c6dc8c9105ee339404685e1015a224a29dc62b069e2bfc249817d06be14ec22f47298aa218ac279877d12ce20cc1a3810509261edc39486eb192234c43b7472992ce20cc01f8343195a13cc2a8862b12ee104c00587288f530bdc79047a38afe0dc478847a18e7a162c1cd853c8f1b0b8c06683868e83101425b865a8437086c3a082d905ca23ba3c4c87905621e72092c48502491e1e17b83188efb169c1b085448ecf1f6c1588a368ec701e451544318c0e1934218475d96e2224a3a9cb150eed1c4e25b86090eca1c4c220474f867a393a220c40508810ea600983a88e9b099c08780b5050d1d2632784df0bb11c460778710868312a43a48431085e0d0406a47498952103463b80d5069210da09ec62b0cbe04f4206832915c91d1e3dd82cc8e8722d423288b28e830b7c10d473d8b163c7a29dc10b1c1d07163158297053214ec0e2472f98f610c2394c60108aa04f2392c3c508691c16382829e887f10fc338414b816e052a391cf031cfd1c6e08484568e33161c107471181b6006a383c2191c0d1c1617b810e8e0709cc54042e985d212dc3a344ef880a033427784188553228415488828daf1d0436b470183e6217a37cc41112391bde46c82b10f450e4e05b80f285df0e4c504422185b20bbc3c684b5026e088227cc58b09f11bd625186f48a3b11dc28e46f588ee139a116c2d904590f061f883c08de712d425e8a1c8ddf01b4256816a8d8f0aac3da4385870a2d0a35bc6b710590b1644a885b116a1fa4458826503d20b12342c6c70d0a24ea34ac8a10d2a21ba374c94f11b1127e3d182ab11c90b161b88409026e0b1424f46e791060aac3c946dd81ce341a36ac2e700491b2615188828d8f0b5417088f083df0384255848502de13b44d981ee8d8b11b450546c18446089c053825c8a4b180430285248d7f032479246bd84120a2235bc83508ca20ba35ac2e305ca236203ac0a700e91ab615388828193033406487a88d570b6c16f88088bdb101423285ec8d4b372c41482e511f51a8e11b86e6841b099c1064695855a1e4a065c407019613bc49e469197ae24a449a468585ae0b5446c45378b2601b4113439387262852235c46b0a6d19ee2c78cb28cf3162c65946778682344a338c1db12bd197605a810e8cab39140874653838e164467045d38b1e32022e5c4af0ca1119e2338e4e82e301b40b845b581da1744613459f84de0bf22abc4651c9d14e640082e311c108f6073823d0632341c677847b017d14ae30185f90bfe1814003854a847b039c1458cef0c0a10cc01f826d047a2ca226bc2d705b21ff21dbc9bd07be270a11ec26b19dd08be2c783470952399a0f7c4ab086d06a62ec8eb70bb5066605c84270789065e27b81a90a1d025604a8bc882b312f4422414584fe28da04acba702b205445ce40839b3a008202dc34f0b1e2db2013c031035207747028d37004e155c02d832919b1016e02d85b4804f06a40ee802700b63812013c031035207740288d37004e14e402e80ad01121c0429885b51c0a18ac039c1051d09016e0938d06804f06a40ee8d371d3e009c23080310352077470280511a6e14240568089010e049c07e81050036157426686970ba5009e0138d370352077474f805b00e501fe1c4802b06421ba40f7405b8062014469b81a903ba381408b80ad011e0224043805d1a3a306c093812b163a04142f5850912ce133403f8095028a016c5de8083178905165f5808317cd025660780831829016e0ac809518d6314463183b700b502561e1808300b6312a041c5bb13c501fe6218bff176e30f461a8be30772167a039c05d1c0a01cc0958c3a80e738140d481dd022e347403981fd156e3a0413c8d09024e04ac7818be5177630ac04a8bf480e7381408b805d1a3a306c093812b0bd62f945dd8c49181a05640cb40279a6e06a40ee8e9f004e3a04329805d1c0a172c0958c43045630c2013ce0500ba01cc11e8231004e306c0958c34804f01cc0fe8231047a01fc702811700620144056805d1a3a306c0938ac318662ff45f084d7004e05640cc4073806234dc70281a903ba3a7c0398d6b0a5618ac02e80831806306c0958297163a041461c8c430c0e0c2c0a24083806234dc70281a903ba3a7c0398d6b0a5618ac02e822f0256020c60d8297163a04146058607062205162ae8c7712362792041cc1b18a101ce041807f00620144702811703520774043805d1a3a01cc32985cb1836049c095829701fa0b2c5f58dd1182a310c6188145174a35ca329c4610062014469b852b0352077431580ad0112021c02e8e0518360a5c08286650c0e15742668c770ba713ac0dc45cb80ba08f411b8231183630920bfc17f03a9170e19085c28b8f222445382a91195170e1e18dc48b7303542194337866e) (ReplayFast.packedGroup 6 0x1d0c28c8ad70afe10146b786571d921aac434420b8c6218b4105425b83ca162412a81c9038e2b9c2a8850d0c621f0c3d54255801615442c482030bb207943188001028608044598ae703da077c57f85150a1e159419e84c90c06203401e83d9162609543a186d512c61c2c69642558bea18c4105c8ad0f55080e00581e50c6200042a88143040216241f782030b66176a101c00b07de07943188ae70086080c0e3880e8407002c1f781e5008618c40008551028608042c481ed03be143c0c28024840316242a88aff03da259c27980ad1642295c0fd8201166610f411242018aa2259c1948e9f0c5638ac12885cf04020a4c53c8cc70c9a13a2100c62b1c5600840d8c29712ed050e39e84f902860e6c1278c730361050e27c824f07e21cf44b388330b4e0d0c0d8839d028507962a885890c62000400581e504022ccc2ed83ef0b6508062a882010032004c2c484bf0aca073400586310002079430482030632076440683f71c762b6c10d8768840718c400087290016079425f85510b12080400985650e8613d472d833d0032073412a82e70b12182417b8d0705e6339406283ef12c61c2c2dc841d0c8e080c3f642018c62000400581e5097e16242a880ad0c0617d427b81df04022ccc2ed83f70da60a7a100c551097e02b410582011122140c57d42018416154425f80ad0ad6072c100420b8aa212fc0568551001618c400081e50b1213dc0ef84bf0c12009439c85d904b6082a39cc3f707de2a2212ac25503b20fdc40644bf801618c400081e50aa21e820f2c5510c56259c419803f097e005c19683290656348c52b8e2b1d3e079401385a70042224c3d4827a897f20cc27985890aa202b439e84f90a7a169c6ea84be8e5318c400081050f261c6c38ec2b110dd1c4e5e08bf702a630422f2c6311a2a1efc56b87131d8e15fc5a045b98e161cb420e8a0e835313dc093c1df004902b62c48e5b14de143a005c12707ea002c36e81271801002e09383f5001618c455980fd015a17ec2fa84f5154e16242a88aff035215ac1e287d88353224439c40ad8c6202b4093800b156600042dc8d070b1215442878631000202b4005812715fe2acc2dc81c70bca3a4437586930352177e2f588a0835316242a8820b0351020642d87e9010222c22dcc5511cb61624590850f0bca2bfc290812f00ba347c2ef88a118e61a4c2f541278b12154439485ef024e15c65478d0701b63252093c631000202b400581270ae21ca457385510c121c7430185f50b711c762c48e5b0a1e0d340d6872b01e21f6c38e810e8fb718b420584308e3b022c38e880c8e53154431880010016049c2b88589020e18c43db86eb0b9515c62a88589024e041c056800b0c62124c248862d0b1215442f78ae702121c0c64a81ad0e5200fc281857114023bc43ae829e8e5316242a885ef0e06325457381ad0c1214342dcc4f70fb6096e17986850ed1049e09387290aa216243188001001603f412d87030b721f1c09741278c62000400587290b1203f412d87030b72140c213812706321a4c3f0c6350dd516e62a885ef0a1a180427b85b884b703f42a88589020a2bfc0dc825b0306341c5538e910dd61e8e349831884b716242a88aff15ce1e8c691825b0fc229bc72d47e18bf617d43ecc933025d1e8e2c485150aca148439cc033025d1ca62c48105001618c4000848b01fa04ac7828ab50e061ca420f850306321a4c33a84c51de21ce23b4c8b10f4622e2394c6310aa216240568ae7020a122c11e80fd0e0606b4782800b0a1a17d427b87db05ce1a143798de10afe22c2381c5510a2a143c1a68aa687cb15443b4400b87ca002c1fac3f50f25119e2a88aa70dfe396a1fac2b31141080655380b51a0d041e70286990a29002e2a880ad07ca002c3948ae70fb2041c28189210d321bac1a1834b195a15c4381829b0631041e2a88ae70fb20d0c1a58cad067a16243e889210a1e35fc10085f5020e1f6c17383f512c622cc45a87930e16119a3edc1df053d1f662c48c3f0a1a34dc01282f7021e02d4683872a8fa30d1c59d89028ae316241de400b8e520f9400585708ed3006c55383431cb515c6318809d0f6e162408487b91c0a1bac7498417992a13d409f400b87ca18c43948001013a15442c4871b01ea18c43db862d15ce042c08487b91c0a348c0d686eb0fa20cf437f800b19921da42018f0305ce0fd459989631baa1c2c2b8841710591f462c487b90aa21434553803707ea07fc4be83a68f73154428a83431afd1c6e133871a8e530f9431885890aa2124c1a3850d0bf626fa1f2c7b90686041431885890e5200042a887d10a0603f464a83e50f8e1f56318848b025d1f462a880fd1afd1f1e68f805d16650b0e0e182c28f7315442c4850d0f721f0e07e8aa689b712dc26d47b9820a15442c48c3f0c621ca424580310f6300ec09747298aa217bc1a3822f0a1a13dc06a43f587ea0fb404640ad8c6216242a8862b12ce20cc279803f0e521ec43d98491124202b42f7865f03b6009c37583fa815b1ca4318858912ce20cc3d887b312421244056803f0aa22bfc66d80530dd607943d547b3807e13cc31585510f6617bc3dac65f03b633623d9c03f09e618ac2a889f7069e122c0dc8073865238ac01386eb00e51ec6394863112ce20cc01f84f30c5615441a38343091606e432f81db004e)) (q (ReplayFast.packedGroup 6 0x23da005c00b032e002c0398071018204f40a1864b03ae099c4bb840d081e325410241d7801601c403980c1027a0f320a1c4f30c5615445b685ef0a1a041c32f81db06c610f465c83cc827b1b7424281430b2213cc2518551040a04f42858e4b086d050e25185510bde082c10081d718ee0942060c40b08ee36ac228819715ca13cc1a28db9020a382c3f040718016065c0a18073001618c419980c10c96193c2a88cb909e618ac547813f091e083403884e507aa0eca060c62b028615445b681c304ce13cc28683331972041c21e897701821bfa21ec6431a221abc1cdc85b03d22252199c62b0286099c039800b0aa22a3c0e181cb0736192c3278977147a0ccc74f83b30b5e01c4274439b8aa213cc286833d0286342465c8105073622cc42d87e90e8616141fac2e50be10e6e00588ba826b2cf409a865885f30c645a984e68287002c0cb886f07360be40a185911a46193c005886f00e61544528831d04b202240578d0b0401050e17c855109e6143401f862b028607b41fa834f065238ac4378a51083b0a6418c43f5807e0f5e1a18cd8828713cc286803f0c56348c0a142f985f20f36437839b85621e4a17cc55116da192c27989b7001621bc528831d063209640448aab0c56041434982990a4901ce0058073032d0bc62c888de858713d427b8710835335c40d4822e855f021c12c41a9816a043c0c281a8850302bc12c42038b0221920cbc631147d01ce279862b0aa2065c2c881ed0a1a080c03985ef068e197c1b1837f04b70a6401040738406154427981970b22143431586310372122c03981070dd6096c194832f052e38aa12dc6310406122c0dc8551032e164403981070dd613cc4db81c903da006c0608db880e718c4101848b0372065c2a884f3136e07242c8850d03da18ac039855109e6065c4db81c903da3362101c1970aa213cc4db81c90b2207b410185ef04ab042400d4203832e154427989b70392164428681ed0c62041408384930f6e14ec37583430d75069e63b8976832f065c27982030aa218c40d38a8f1242124470286eb00160834375862b01161952101c1a7032e2484318849109e618ac2a88203040a381469186eb0cbe076c72583630a1a193c21b420589e618ac2a8850f109e192c1a6834510920fea101c00b034e065c4908631092215441018e050e561bac0e2820c8407069c0cb800b0aa2213c279850f0b1e336c1018e9f0f16043a101c551109e13cc287858f19b60ca410081c58116043a0cbc1a709e618c42a8819704ce07146d4864b0bde15c20e2c4f309261edc5478e050dd604fa0cbc4f30c56002c2a881c50e56348c101840b040a142c01f8b311b72065c21f42058aa21434325864f0e49080e005886f0c5615441018e9f1c562aac12c82af05320bc2101c1a7038a381431884930f6e1bac69184f3040600fc22a8db88407069c0e28e050c62124c3db86eb040a1a1410142058c5609bc03c89a719ae0be406189768407071469184f30aa214342bd81a71c0a18c424987b70dd61cac43786090ed61b3422a864f19ea06f42798db912ee00dc12f816f05021e3c15887f0838b13cc2a8850f109e192c0e283451b5209c41b141c5834e154442784f30a1e163c315800b0c62124c3db81c51d3e38ac5558e8104b2357c10286f6838b154427983610016115412d836106be07120d3c62b001618c42a881a70c96080c082820d0112096412a82670386072c161892f066a31dc71581b909160a6418c85de84ab080c2a8800b034e192c082820d0112096466a808b0a16193c2bd84f30c561824395886f1a46197c7258255086a10dc230839b0d0a0abc3968777079a0d4474f88a10b2a0c5c17386330cb10f361ce82e70c121dac38a8403062e18cc2218ad6873b1bcc6f042558406154400581a70c96041410680890c5613cc691865f04b233542c78631052e06e414c831704a9083631582011a4608345f6439b96c61d8a12dc5af13b5080e0d3858f0af6002c3188551109e0cf45478203011209646af810504b600641a2832d14ae07d40dc848b0d0a08142f8890a84b7069c3258551109e18ac08284f30cbe076c1b18203011234ac12d436389e60d341fd425b8b1e22443ea425585961a1431985e484071544427800b020a08041948bec84030d8c5f641d789e618ac0cb867107ae38aa0d3c55116da13cc2868631034e04143d941a78aa22db4279850d007e18ac1a181050f69050e0e68197020a197a038c3c9079a3a7a005c00b0b1218c42a88143094617bc105820103da31dc12881d700e2069c3d541d78e22075a038c00b028608041f885890946082c318800107ee01c42a885ef040607b463b83f504a303544454203849e362432842018aa216240a185ef0ae2002c1008143094618c410184ed090a1eaa101c5510b1217642f084a3024a094c0838203077a09441e98c5c84a315442c4880c8417003c1a681e583ca1c0a101c5890aa217bc3158967106613cc2d3808d007e042c0e681970cbd080600583f10c6200041ee85890aa2050c2f784a304020cf4286856b03ca180427b872b0e2210d2100c6090fd222c41c7885a83cb15442f7850d0c0217ec2fa8724828718c4000800b0b1215440f2814315fe08044598ae7040617842ec82510b2a09540e38e3b04b60cf466d84c9101a022c1ec8a2b0416) (q (ReplayFast.packedGroup 6 0x36a2207c40f11fe0b5c4d8440f85ba0b4c47943f58e161d3a172c8ff05ca20aa1f2c6030bf2181419d8df30a9d0f36303832f084e22420cfc605093609ac388819f197d0ad661782b518450eee20489ec87671034388439b89ae1f94172885680e301e4038894105ae2382040c1c301010dbe0c48300841b08341b1c21917690d5620484bd06dd0d4e18c831b830a29c2039c0730fee0b5c40242fb8b1e1f4217ac0b5025d0aae7648806826f016409b8ba2841f2f2c5cf8ba917dd081e25a8ef683df347c449419783120c62056c285051603a465f407783ea01da040c26b0d7901de17a8ada80e70b9416c88d680b701cc02d819680e70d54039808100ee081400586090fd222c4154885b0b12154467081bd055501ce2a8800b0102162403986e680ef1544329407399c2072c0e183e5002e28f202dc08100b6154465c405b80ee016c00582fb00e6083c02d800b03de1a42039c0ad0406182410780790d0a1d44336876518f2081c02d855104ca01ca107c05b0016083c17dc23d0dcd083e30480ad04060bfc3b28c79041e016c103800b054a1a444ad88db0661083e2a8805b015a099430482ff04061d44336876518f2081c039c617054a255c4ad89510b322cf41738072840f002c44140ad80b6259c1a68833015a070c2a885890bde06b2056c6310016140410386350aa2182400586310002016c1328967067a20cc0de820f015a1a42107c8e5102e263c2c0820f071e08fc5ed42c5925a13a2132c4f3027908461a2826b0e21081e419805b0b12128c57b8d1112ce18c400085510016081c162821104c909d6449831a84cb002c3484211824a0cc41fb85cf14f20c52103c58909462bdc4b385510bde20cc27986291b561bd43be81990296130c2ff8e83192106b665f8711050d02b602d8967069a15442c485ef106613cc00581ad1066016c11e855109e604f421f89670b12002c05682c50b2a1a1430482a5146e20520d6c64304ea36a416285a719aa0f3416540ad9066259c2c484f30aa218a4205847b015a06b421840ad8aa216242f781990f8e1baa02dc05b0aa232e4040c2fb10dd016e459805b00ef002c154405b86a602b4005807700b60204253800b0c62154441e831d070a34e412c845d014e081c24740819106216c3048079112a099471b8d8a80b701dc1a980ad0aa2213c5b6833d0b1e336c02d8203001601e45a4828b124a0314108808105ae127a040c6c7130501de1a980ad040613cc3048363037a216c3f48077010222c4155ce13041d02060e581c30aa2163c1288c81147a381421e407787660d4c1b187e90c12216c00588830396070c0de80ad09e618c42a888b708de0aac3c98a3d04a20204458807707f20e6c02c83df0c8609a467c8bbd0e02122a1b1c00b06c60d4a1d9c0ad1175016e02d801306320c74665821d11ea35ea1b1c551109e0a14145803d1a8214aa1a9c353081d016e02d889100722afa101c57d04050d4e0058353015a002c37483b306c6256a1d9c00b054a265c1b1c5810c22182439687770f810d4e37482e110dd0bfe35a87fd05c2202217dc00b028f0a9444140ad801615440a380ad197211d2056c147015a002c44340ad8c6a20cc1a981c3028e259c19e86310002162400585510c6616dc1b182fb03ba02b42e382c50416155c2ca85f90e1231e41dd8cd515b6335c0c082fe815b154441981c303ba259c279845d076612fc056436385ca0b7c42c42fb801620cc1a981c312ce00fc27982fb0c8609a467c8cd70e02323a17dc00b028e18c4419863312ce0cf417d8d1106c6122c2e384050aae35bc3848c79131a0eec2b48c288777263432c4363801620cc1a98967007e0cf41b183f50886160442a4353828e103a162cd3909a5051e57388b31066259c01f8631000216240058551058a14640a381c303ba134c2d38cd5079a2b6a162c83312ce18c40008589001618242a8841703860774162846506a61adc2698993121a27042ca858119d10d4e2a8800b1066070c0ee8967007e18c400084f308ba0ecc05684bf147a1eda162c551001616244198417038607744b386310002140c308820b0be617e41a983bb1902216c44a82d705890eee304885b116a225445b858105ae0eea1a9c8e50b020d4a269c5d91d16152220bc83309e6002c2a88d23015a105c230846f0782134a277c2e309dd051e2c4872b1ca606b466b82cb05ea051a21fc2a51d8d105e0058967067a10fc20b450395ce20cc4b386310002162400585030a33190c314803f09e614640e18363065e3bf228cc6430aa21cac72981ad123a0b4416581810185142e17282e11009140e2a884f30c521df44198967007e0cf431880010016105c1fa84bf069e34e422e44bf8b120d0c1c0853c87eb20cc4b3803f067a18c4000800b087e0d8c1fa84d7088616043ef822110c5110e473821087eb215c3f2858107e910fe15288531b7e21aa20bc85510fe160416b85f086a718244c888e51326205c2f68352881f002c23a43cd85ea3c821d9c5a706c215221b1c5510a560cce1af8cbe834f099c0e181cb034d050e27985510bde143432f81db028509461a18d70841b00dc01d816e841713cc71583290cbd08162c0857f10b9080620b8a8e83af163c3dc4143868a0d8a09ec3471ae1030627a840d19b901ce1ef87a680e30b8416a853900f2) (ReplayFast.packedGroup 6 0xa14145821101820a14040829b0c0618141768081050a180c11e824709210bb6217864f0a250a6e06082b5034f2a3c665856882c30f7c0b040c181020cdc0d38081047a0c6c24880c0834f020411e831b0922142414d80db192a0c7418f8081047a0c6c248846b0dd613fc284829b0506069c57484250c0e156c69b85cd0c5e020411e84910536036c235828d05da07160e2836885db13143798c5718d60bb4610431b834e2c7c0d38081063618ec2fc85f5050e10ac72d431b8ac2069e18d80810772069c2b1833701830a6c07781c3018206b21dcc31b034e0ad4040863d0bf20a1c07786410bea18cc2e383690386141c28483b8863702040e181cb0636072c0e181a7010208f415a84910c660da42e384330c7617dc2fa860f0406119c1b6833b0359119e76788b9116e22d425b85048867072c0e186330a0e13fc1dcc31d1baa06b463b833b13c20df20d3c31d0102069c19bc03f03860c6e1a281ac834f0c6c04085731baa0cdc11e81a70d7e11ac33c41a79a7211ac37581a6866f12a4689840d0b1e1fca18dc081047a3c2c24842b58102071c2c882b4858f1e6c3ca881f0f3d0ad6142826b199638fc15a8223058e0c5215ac285051603bc30189871a910a6e2e8843284731fa4459885b1162182c38c40818da608e419b808105360a14301824485370e4c14180d300760cdc08b808106062b9c18e83190252190418d83b9053606e415a8ab90b660f6427542b58c8206e415a8d2109d90ad639c81b885370a6c13c86eb056a070c23343b985360a64129849f0a8e17ec1dc449f8b4e2a221dcc549093e0cd219bc3370727341c143826d0b7a0c621aac60709ea0f1219bc337018a154445a88b3140622f219bc561010100be6c2802e846b071c11a42d98c0626da0f0c60300f902ee16c835481230ebc1be4081812218d404880810b1a18c414e805b091e0cdc05d8a8f087e307c288884f18a607842d581cf184631b46038c58817716340e580bb01221b9a05dc3370b1a18c4048848f053a1bac02d8d0704ce03cc05d89770b563b3c63643378b1a02442b883930c62158c2798631091e0a7437585df0ad108e66c283368123024411c83378516038c35e42399b0a02420bac28b01c60a1413586ba812315dc2c68533066e071c048831d0502185a048c1c706360bd402d86670396070c08b8631060609e40dc8b791826191c63082b5062a313c6ea86b702ea2f0c69b85ab184631b411c83b901210ad61468cd505320ad2323c53b07f10cde29981c706360cdc18e86470c2f13ac496825886370c6c35a8314866f16343188533063a158c0dc86eb0a0e142432383368a67071c18e83190ce2335412c82830a66021c3634533838e163418c867101a614cc29d81e708c2016c7828611038e1bd2299c1cb0b1a18c424583190ce2034c0e3831d04b22a9c64a80af0112021c14180c519aa375423081c300b61424283856319661b546b385330ca225ec566833b08061ba430b81e700b61bd61cd89ee8dd326445d8866e8dab071c2c6863109160c746ea8259015e141c2848cb303ce118402d8f0507360fa2369c1110d9b099c2da46c783aa3a0a2c6c58d11791ade329862b0d6e09645558e9e8d7f099c31585ed053d00be145802f0d7b2be402846bb8a720d0c51e45338a660cd235bc267066b0cd400d46b582aa29c219bcdd503860cdc1d385ca8c8f071c736458d8c8e1632355c1d51d2d191e31a8d850c8d16362c68319017e0a12348c281063915de1428a8f199617fc18e85770ad119e644188b5127222c2338c0bf050d16360e3858d07260c6432fc5ed0ad1163618e83190b1a340c18d458d8386072c0e38259147a005c043858d0229026604c8bac8cb300f401f828a8c8f08d4096828a8c6b382c702828a8c6702246dd41dd9a7207741428e19051516e625a85b88bdb0bdc3a645e58c060cea2efcd07046218ac05c45cf86e2230a2e4c395092e13aa2bbce390b22071c0d2824d166e15dc4fb8ccb1c7d171e29f831c8b7312f452d45b78a9e331469c8dd282c305842e445b5850a0a1c01d8cb48b1b04a4683457f8af629fc0f340499c7210ac02445719c72071c21fc43f051515a618e8319055e0c022abcaef143114965538a00815335941a384a90b1e1d6c3f9803716d234ec037808901520e0466f42898c2618544fc41e3936a07245b441a5838e069407180d303c60d0c29241a5838e164c14481a50c0625ba0d2c1c70512069430189888a7b071c29e45538afe27ba29ec58f050a180c136826b0a260d0c1a5801a877734745548228868334ec1a0409b880e0eea024c09b038e0124589875b069a32fa29dc251192a12fa29cc58f0a9a30fa0cfc19f050d149665f82848a33153428a450b892626aa281c5b5068a110a1c9c08104d2332c67c8ad903960e4a280c0eb01b22a9a26bcb67190a011a26ac8a517a2229a269c5810afa2412089c55302261f5a064c0c90d7e202216fc2df05ba1ffa161c98705863592024cddd03c601f43018048897f09446bf44bb85ae142a24fc4fb0ce1126e1f8867888f70cb42c644758c9a12ea128c4f504a10b1e16384d4817f0a5405f4457881a126a0c0c1731aa62b1a006c181001908c61338456816708c4059409f813e37aa221c83d015910fe01e8a768223294c4468110887b03b4734441789e6))))) (q (q (q (ReplayFast.packedGroup 6 0x23ac02740cf88ee128c17c404f962e158c267851d06360dd4079404988ee128c1c9400780fe001c2ff8049009e001c2ff8285019e071c074c2750c8617fc1428d110d5e0a6c33e8bb30d12054c07485090cce002c40181e9104d03a633e8bb30bf6192c35c850d0056175c2e686e10de20e242d182370ec1033e02780070bfe0a140e3829b0c6619f42e386e101220bdc26586ed0d1236645d940918c9a192c0108c910121013e00385ff050a0a1c03f8175019e17cc2fe804f19a2117c1e880e882eb001c2ff8287050a00ec321807f063a34e45b881751072132439b80f282eb001c2ff8285063a3754143807f019e19342f9864b0bfa013c15c82d9092610ac1d783ed01d310cc13a40cf800e17fc14281c7000e01de3218568809f008436f88931a72013a003c07f00ee33fc41c86cd00ee141403f80770c4a18ec41c8cff000e142421f400780ee01fc67f88390ae2325c003858f0c4a18ec71a84ff066e181a040c895117a1fa411688b680ef01fc24f831d019e01dc0038081167203a414582871baa10b40cf83a681d30204067824f000e162c03b8b3501d205d40cfc5d704a232720bacb39074e142410e40e9819e01dc003858b050a180c21685128103033c127807700fe0d8404040cf80ee001c06782b501d22ce40ba832906ca071c319417585360e9a074c563050a180c2168d70819f01dc03f835f087a01dc003807f019e18a40cf40cf850a10b429c4077863a03a403b8cf9099210ca040c15519c901de06780e9049e05d40e180770101067e1418c97016a0d520bac07f19960a2c14286050bf209b4285845f063205540ba40e981d2158c00381af033e0a1a0d7c0e90ac6001c29d80d3048d06b6106853e833f09b429d41759bde132a074c07f0c52033c0ba819f050e0a1401d8d3901d200540d783010a96173418e419f80fe18a42958603063a0c642e685b682eb01fc067800702ea067c143803b038603a20cfc007019e05d41368c950a56142469c83e482eb01fc31482850c0a09b40ba850a81d318a414181f3123a034c249824a819f001c0cf8007019e12a4539856301b614ea067c07f05860774587404999fe20e42da401f820a1b32003c00700fe041438d8007151e01fc2338d06800f001c00f807f0c4a18ec41c85070b95007e003831d00fe33fc41c843f1c720a2c67f81550d61001e18e800701d2007c02485631996194c0d64007803e0c74003828b009306f411f81c70471001e03f84f3000e00ec14181c301bd001e03f8285048e038c199807f01d218a41428605000e091c27980490a9d020644a88830fd2088445b4049850a181429a401f81d201242b1801f05160a1c1368516803f03a40248563063a01fc07780db1a922a9c00f82830422020200fc56308160a1464a834519ba111400f404980920a1c11e80cf0631012618e807f01d201240eec283082d0126142826b00fe01241af871080930a1430180db00fe18a411e81dd081626ac2a78049041a16ba0d6c8b3117a22dc23781ac8a6b18a41ca845f8252117a067c26d019d14ce1af852a8a2f32542f7864f0eb5007e2b183f9192a0d1418d88bb1d9e22c41ef85ab003d14166ca807e899337bc18c40e980fe03a424fca8f1a0e099c23381050b69119e31682670816036c1aa443d85160a1c1368c94860318a448b854e81d30c7421e808b06320c04074826919f2022c355443d863a10ce129824f02aa0232216c6591a8110963268d5b126e05aa0b9c1731aa619d21fec43d0f6e1baa1e4c5ab1d9e0ee651f8c6c872713b427380af0baa0cae1e583fc85b333444d5801712c90ae615c801706fd0b1658981c705b1087619484c906ca1764106c08904b106d626184c119c906b645e88b9116222ec1cd842c8223070c27980df8e3e1be400d40ad86c20f6a03fc393015a01fc06f8e0a81d32a3c6658300815b01fc0d680e9063206d405681c71dbe197a056c319063a2a3c0568ccb003207ec29b8e2119c60962074c07f036a0444253831d01d2071c16240e9841a03a4547821c841b0c74253828b041a2afa162c691058a096210ec319063a332c14285ff134208747108d7a822301fc0d681110a061232088c07f06560ee46818110877301fc195824700fe0cac2f68318866f09a42b4432b81be04ba15ac3c90b8d07165178a1107be28a20dac07f035a06d42c485610a0618ec2ba85f3134106d6000807e835b037c1c941a78ac2000203bc26915b201dc0ea41a38f9e1f141ef87ca8103068c07781b480ff020411e863500fd030632c832b035901fe04080c100fe0a1425185ff15d20ad40d3807f81020cdc060807f0102128c0e28ae50bfa2ba20e2c0c10102071411e8483048f1b9c45e41c58102341c06d81c50102341c06d826700fe0304251823d15d2259c2f98d370e0901fe040833700fd07161a28c9480ff020406084a3175e036c03f8ae5081a325203fc07f010208f4088407f80fe020406084a3175e1084241829b0506036c267823d048e0bb40e2831b8b563b3c00f8a3f18b631545e38b7d076a00ac1c48d76803f2dd46338bbf00b63a6c00f42ed89e625dc325850c848f0ad4348407f8102030424182b509460a6c11e824700fe141c57b856880ff141c2b186510a2e1afc35c86e10cfa01fc29a86c28537375418e42479cda0c72060c0810182) (ReplayFast.packedGroup 6 0xefc1a683450316084c6048015048d00b60388461063a01d4318800100fa0aec02d81e700f207dc04084ab005a24840d7862d15fa0d341a280d9195a302455381bb05a502062e2855680fb0dac15a8b4280eb0c7403882bb0c6201d42c8824f049a14645678d2b00fa0cdc0db818b0f22158c179816c80fb0c7403a824d0c62093c2c88519159e0aec03e8b3f0c86062a03ec2bb063a01d412786310b2214641268acf13ee3c1471f4075857601f4042807507ca18c418c82e7010102b61a683450a49021615d8075020a081413582ff1c6e0e7203ac07d063a128c038846100ea0a04276407581ca09ac15d8371094601d403884610b120e1c19989eb065e016433e865080fb01c4135831b00e209ac15d831d020a279c17f820500ea01c415d831d020a08fc02d807d040216640bb407d84d60aec0828f050202182418c814913460b9c4058136805b038401680bc80e301f418e82bb0c62000404280ad00e216441df8519069a0d1411e818b0426091c00a8c0902121242123c2dd003626dc0dd85628317164428c824d1a56089c0db8563031508f6225884c828312ac075816e817b12ac3e940ad863a01f404284ab01ca02f42c883bf0ca205944a28020810b18c403e8001063a08fc02d80710b22093428c8d2b067a27dc04280ad1c7e015c4608de90eae1bec3858323047902b6318807d00020aec18e80710b2214641268d2b13ee336c04283f90c8609bc1798e7f0282249c778832b09e618ac5b682471d620b9429880ac8657164428c89f703be158c0b6c025136d02162c884a713422c2423a8085004604ce35786df16e205b409940718c6201f400081e7063a08fc135805b017a0fa41918070817b0c74318807d00020a046fe84b100b60f3418c407d863a0aec05e84f30712093403e8acf1a560cac0dbc591044e13cc03e862b1aba0d141c98e3f1ac605945b88361036d0cae1c48591017a13cc03e831d049a2b3c11382bb13ee3c140fd42b5815e0caa05ec31d057618c415a83890b22093c12685190ac62b3c1a689b703da089c0fd80bd154d0f96321826f05e6269c1cf85f51c010f361738772873f09bc1798746871309ac15d805b0e460e7a1b8c10502020e2215ac31d057618c415a8591049e0dc42b182270f2226dc0c585f50bc502c6020844702122a9c0588692856b0ad4135805b073f1844039820513dd0ad615d863116c607d44fb84f705690e4e32181f107f50e3625184e909da11dc496407380e612ec1718554837709c40dd438986621a3c092438788162bf4397837486f336ac2288375821203c21b8c5630a3200e42b2436585e607ea1b1c0010ac50d86211865086ab2ba42b143378f6e04140dc43338f0611b4417432f8d8a1f1218dc78f060311cc3c942e58c5a27a211ec557047a0dc41c642df895601f428089b485bb164427b8aa700ce38fa15dc26b028e21ba11dc861117e0aec3f740e5894602ac02a8d2b00a21214072843680bf08ec02f42d99ad21b0216bc1fb019d0b4e2b18e0b0cce0f32161c1db15e20ae608082fc856f1134452426b951e09aa15ac5110a2616242b1429b8f2e2f443cc428b8b1e091a144c61506f10a1606980e300350a0e128844284db275c4e7846313a509ae00382a884d3101c204883a826f1fbc45f81371131092e2418d02848f08b4289400397422f34001423d9ce228d211cc3450e2108b61978e6a8443126c037c06f014e07a210ec00b13dd084600581f282b718243b689ef0d361c3c2f4861302b5080650c8465144107ce4f786130c2a0a2415987dc82b7106441f89f1139a056c52641e98d0615620eacad903aa07d43c241dd80d601020a9c3d9099904460a98110833f1dbc02e819e835f118454d846a833f0fdc2f040ef81de277a0cdcb51099905d642883ac82a70b5c16e89ba822323e4169890681e716e42cb820681db17e471740e98c0a1792067cd570445024e16f82e480ff128c274407797fa302c2dd8c04809f101c1c340498b3a3642017c619056d007e1bb833a800f00bc03f8007003e2a3c0c18049094e0c7418c82f7009e192c16080a706c602341f584c11bf9013e68380d70401012603f801f000e27fc684804f009203ec00f8a8f00fe001c68489ff009e01247248d07063a18b413381c70aba083469b829f16e20bdc70486a106f9013e003801f1a0e035c100807e803f001c03f804f070a0c7418c847f003e17fc6b38285098634e46fe842516e1013e003807f003e17fc7178287050a03b40248e570ac2071c03b801e8093124c1fe401f800e01240e38b49003e0a2a024c00700fe01246ca80008093001c22184f500fe325c2b48cfb04d2181c3128246803f1b4418c4007803e17fc14281c70092007c2ff82850c9a190c003807f162e03a414d8d110cfa09d4357820d009e334401082f705021984274404f9766133c36183030d1205cc04981530b5e066c378869f07861a8a024c01f0bfe0a140e3801f04ea0c640aa8d66803f0c74027800700fe007c23b84a30a3a01241cf8650809f0c740278253000e01fc18c80cf08fe1ce454484c109d5033e027824f00fe001c06780f2821b1e542c383e881e716d40aa826d0219013e3d681c7063a013c67c8568809f1eb46ea800700fe0a0c01d820d04b202bc06785d3192e0444027847f01a63a8422d8354809f)) (q (ReplayFast.packedGroup 6 0x43405880af0e86012401680050c62016400080af037a3c14039800b1bd20fa43ab86cb0e16283c7638ecd019a1fa2057c0af063902c6002810d016201243188001045e0c9c2c4806f00260d2c661847c821b0014024800b078204341c2831d0632118417382ba821b001402c804912fe1d0c10180491e0a01cc10e405980923a4c024800500b20e1423082c680b3012409b82ff0dee002c02c82590c2227bc086858710e1016617f86f70016182409e832f0666161c02c86490d3a047209ec6110dee27bc0868ec6826f012409b800505fe18440058631030a096409e89ee830b066c2528589032a08341404137809204dc37b82010b0a1844005872300e627bc0c2825988c2012400283010f1e128c1c341858b0a1824324869d065e0ccc02c811d823a1e4a09bc005094a01242c78af700e61bdc10085850c22002c09b809d0f1e0c044f74137800a1294024858f15ee01cc37b82010b0a002c3188137030a0fa209bc259026d012602480050d2a25e445e41d99c9a076426642af90fa1fd43c688c684b3128c2c78367068e0cdc12c8dd50fe5096625182808103232c04088c2815f049408080ae845f0c9c1f88589093632ec1a18cc2841b0fc41a3867b1baa34fc6b2419587ee0e32024c049117904de2b181368093001407d83bf041a00144bc824b1a06118407d832501a22c5c18c82e703ce146c03988bb0092013c1bc4049832a0e74024420d800a03ec192858f063a12941258d03162e25e4157820d0d02133422c84e909c6101c18b409d88ee0272086c2b105c20432093c4b3024d01062788498800b08bc0208a4304b21c740024259845e22d445b8615001611a431b875518f238dc712422f808222f20ffc61108d618dc3aa8c7903fe0ac44ad8955111e25620ffc7c90f9e223c3e6416b90ee0ac43cd413d8b021bda053c0a709ee04f2058c62b12ce156c419820b007e2902053c25101aa08ba020c8b7008203ec45d4041814e0c9402086270162146c36b885b117205ac2c28b570aa221b445a416b90b6228445c886f0b0a05aa0e7c87702d623320d6c4b7021d05ae30682da826b073c4b9850c821f13645a38f08816315e4053c69500830c9407d804101623924284872b1a46340c3138f051bae33fc18c82e71a6e04ac18e820d035a096405381ff06f62dc40878541082a0f12058c0411c92340c0688e051a4613fc2838509063a0c6469b82af041a06b404680a703fe0dec0f38b7101620d2424640b186320b9c23c8aa100e60ff2020c0fb0c4e01043c380b119fe375c782831d06320964053816f03ce0b9c1ea868507d902c602087871a06034409a8319063a0964053816f04b2029c34083d503ce1234230868502d61dac19e870d016203146cb88b282df12b42c782c082d70f540f386850ed61c3473888b2826b0344020878709560c7412c80a702de05ac06c814c8083010467f86271bae3c1418c82e7021f01cc101851b0eca31e41ce813480833924681863306320bdc046831d0d02029c087848d01ea0104203c0f50d0e37b42cc8112821f0c6417b80d10c66340c23c831d0d020b9c0398299021e197400b8d6506f62dc42bf83fd87da1834437404182120d2427e8041154d05a6225865d02d10fb61ce8de301e636421eac60b07a90f961ad8745148a26ba1eac60d12250f3e1a1834b19590f2e313834d083e0d146da4305918e0c1446542e9831e233c457839d08d6232c174889e85a716ac16942b58c560ad2169c30f188d09b64eb826d13760b4c4e943c1855e2772131c31904a629e2065c26301950efe4bc80d10f0e0c744ce8e0686f31fb446280bb112d0c2e094863c860b2d141858b4c85bb118c16e427d86f209f45a742dd85a60c145ac42db85b60b72156c2ad10e90eb6032808c855b1e6415688a6873b186430d88c88727131437643898f0e01b42c982c086f312dc30d8e371bc50dc669b8a8086d71e6c43b82ad11510826104836183be0ad20bac17507f10d6e30c861b148d04665fd811917bd015602a8af518fd0c5e18b820d01190d262238692866f048422b41ab844a08a40d583648657131452e83f9038a11ac2488c5e864717ec5b88cd11be62092140c9dd07d613a41c6828086370714630416d88ee0e141bc40eb82da30241a480eb086d0be639f84d085c715bc4a182e3104d0b963a984c685bb18642ce875106b6364216bc7eb079e0eb2169c61b096e1cec52442c780160c7418c82e705ee0aee05789310ee502be057808d07de096210ec61104390ad605a8a80850336f4297426b90c2218c26d87de848f0c040d4423d894e0b020a0c0670281081615982c684031e7c158887a8377022c2d941b780da12b4588816b016e064206ec64503221fca023c78b0a3e37cc023406981ba01a20d4cde90eaa31e43088b3d10420c8a0cdc48f078100d601a8e3e810312f4040418b91460acc3ca415d8fce0acc3c0412390e20a94442411d824604740ae41858f1e1194239879881cb0614072417789f606ea0b6c40d0ced0526668802107aa3a9c3268189099a112432182f9043d04de1a381a8824f160c3ba40e58e9a292a042c2e305aa1f92040c409093100b6135802d180101f61e5819a80eb019c36d4035806a0b5a038c6110aa5016e0938512805b01c423082bb0c620c7403a800100fa00b42c88519066e) (q (ReplayFast.packedGroup 6 0x7c43d74011800a000c13881c1002a0064008862b03b605dc540829f03e20ae2008c003000a07b42b186270c7a001400181ed0ac604d427b80110032007c4fb857907960dac02980730559007e002800303da04d413881c109ee00540088d3b01f2158c313848d0b220eec6d980d50515000e001862b0032007c4768a42803f006401c801f0902290a01cc0030c5600e44768019148500e601c8003064a122a01cc01f003215e452140258b22143427a819a8007007c08280191486189c001863c803b164471f4003803a001400f8085000616442578af6803b0064155801f003a001404280030b2203f401c805703be00940e48daf19b22a9c0448cf30a1a0da4578855111760cec28d836d0afa1d4437e88b10716073c4544025800a006400f801d03be04042c8851305fa009201ccab5003e04a40958005010a000c2c884af1b6600e403b8184807316445578650803b000c3138005003e02142c88521003a18fc2848142803b001400c801f010a000c66d86270b220164321826f0dfe2a7416c803900663ac41138d2f0a42045c0fe828d003a07243f48ac5041e02540d081bf0d4e1aa468d867303a201ec0224059803e00641558461000a021400183d5067a22ec2be85f106f1000e6818e490032007c3138005010a04744c48cd90a460c7c2c881190a2611841c1811703fa040409580590c8609bc1cb8e1d0806030c16682d11d2e0b9c10b83a707ba22dc2d588bb000612d432d810f108d000e56280031afa1664450824317710166095852308c236cc02c868717661bb4344815100ef12d40ac4059916e2ad4291831f0b22144c08b811f052a016410c8ef5070607f445d8077096a20bc2cc82690cad01de56280031afa0f8404c405984be148c18f81bd0706045c03b8059175603a41bb8d5b07fe023c0ee8003958a0cfc00140778b72298c4fd8829129a13bc4f940598b560aac02c809b04d2298c0c98a3700ee2f5415b40598b56016208fc2ab0c4e181c201811f053e0b9c45d8137040e196c50f41378a36167430c857d1b21047e2c88a6080b3077408f820714c6252c02c89f0823f146c09b811e83bb20a425a8a62826f15f45ab878d12a9047e2ce84b507ca043c2df8c44823b046427a84ff01fa04ac09481dd003504661a1834b19b102162c885790ac602bc2f78cd8803f1a5400cc00515ce0014042801f045e04dc082808501ea00642798325003e04dc00285910f6e124c06485190392381412a86eb08220d7c6f3833b07a2042c3498cf68193124c3db862d000a1a6466d821d0dd607242848a9d00360a5c22e402f861e08042ce87888033007c0428005045e04dc0828137000a164400f8085003200bc0298319080e172a017c0f50c5a16440ef85e30392145402d85510b5638fc1738567005e3b3c08c811d019209fc4a9411d96de047c5ee402f83461e743cf857d005d006608e80190ac61edc24983c880333924284801906310476316859103be178c08e834e849313d412a41d7839201ac179805a803f04dc042800504920c94082800509e6262431680f50f6e124c08680530dd6104c00f81c104e2076c1f381d7053e11542298a5505ce165424b8be91a4e031a00fc4f30826037c00d8605079e0d7c00f8b030216132a124c1050492158c1288109027909262c88d0301a201ac02980ff09ee09c409a82490f223cc4203834884930e641d18cb1080e008207fc06b0216042400d8aa7068603fc227816281ff0ddc04680ff196d08be4fb8134843b0fe401681c517ce092460e420d851222d20cdc5910a2a072466c4195918623542c182ae80b704d42c8805a8033004c00c859106ca033a0a2c56303da16440e485190a1e077c01c85f50bc638fa09ec1ed0036072425f4137810a0c6417388b3116a329c45b411d839200e471f406b8b2200440e4806b1c7d035634386ed028a1a2a042c005010a041408e80d509e6102c090813c823b035441c80af00a613cc2058db906ea2c3c08483f900361b840e0802d0389035641c80cd8b22158c0f685ef04aa02be2c881c9069a1462042c0cd000a021427980af01aa04d408e8137085d03561a084f31aba164477880d518ee109c0e08143877604ba06ac4f31aba0d14656862b0b2210c46dc80d50382076c18e83bb16e102be002808509e6357431584c5015e16440a18015038209c469d8135005a0eec20f8e8f14ba1bb20a1c0cd010a00142628591028610a409686f3030b1bb4328416b93ba0c541d681aa803f0d7400f4143823a13cc6ae8cd9027b1d6c09bc64d0f45029e18c831d05ee249a042c0af000a033404280a6826b164427b81c10a2504763008d5d18ed029e1a084c50b22158c1fc85ef026a16ac1bf83db063a04044934085815e131439180cd08c2158c053811d14ba28dc2dc800b0c2202142be89ee823b16ac1fc8563023a002c18781c518c904762d58ecf18dd033605780050b22131405880cd0c5612442358b61028631a408e8367005a0caa08ec4f31aba14240e083fb02421a5a066c0af01620334262856308d60bec634800b065504360b588ce819b02bc24840b18ece2972057c0050b2213143138dd7064a0c6418e86810b563b3c3798ded16f6305c53f811f07f2068c6324073898a12cc37640598afa1e32024c34705bd00160248c0100b2041402c8049000a) (ReplayFast.packedGroup 6 0x1304053403581ea2c5c3d58461005e1a1c08981a9018d00be1a48318804b321c19e8509005a235446180c705c6160c3b6870f0836231a00ec0f50f561644252806b0ca2014c3438113018e091c3c740158b22027428e8dab08a2142407880150069004600180111c92003431580050b2213cc286820b16da07243d5839f020e007414e848f004a1bac54e8293063100762c884f30a1a2cfc1328ef104b5004600680030aba1eac1cf801d094e004200ec00d0aba1eac00280030b220e7c2ad84f30c56007414e848f004a00bc09a854d03923814375803904e6006c053835d0b92153a01cc41d0f5500be284802d07e60652012c591094a01ac0fc8650803b1eac2c8839f0ab618ac2518b3f015e17f42ff8053003a009406786af0a1210d409082b506fe14c418340258bfe35ac0fd80151501007605480b501e1003600180050b2200343168b170f5605b400e81ed020e2b9c0ef8145021604242f18249003605342088025094e1c82012c16d0632101c349401d962e0072006c0050b22000c00681071c921eac5738025053a123c01785ab0771009659f802f0b561bc2006c005001a1eac00ecae70ac500360028003001a1a542c884a715ee00463c38168801b1a54001824b0c4e03ec00280d1001a04d40ef831905ee004400e84ff1c0a101c32a401d826a1644289801d004a180c6a4800f1501004607d824b094a32c40eb8d33080d0036125862701f61a6400689f719b6077c18c82951501003612584a51962101c18c4003801a0414002803903da00443d58ae7001a18b42c88003020e015c279850d00b60fe402c86e1082602b421d80c880b71644279850d04ca06da02bc039000a07b400887ab15ce00340a280cd09261edc084801b04a20fe402c8a3f18c100e600280110f5600342c880030002158c27980390a9a0724702805707f2016402d86e109261edc2098b7301ee2f9c08d879280b700140018591001a00443d58001007215340e480571c0a04d42b184f30956078c06c801b06be058c02d80df0c5a0a5c2a783d306f9016e1fc86e100b3068c38e81c480af01b42568b67133205d41e3824d02d500e60088003000a00042b184f3001a142434c8039005a0fe40e286e1082602b40c889f7019100e62c884ad06ce124c3db8c3680230034316863b001a33fc34a80050022000c00680d1007213fc45b800d000a04d4084800301a200e40e4801b082220e41b981bd01f6340c07f83f908c2015c37087a280af068c1db82ef00960b54065404b928e256a01cc1350b22144c00e80670491004634a800d000620e4002878701a2004466d814d1a0613f439083190c9a0d22008c4ad071100360088a43064a00440068a42803f164428a850d03921f0a006ce4900060d8c313863d01f6012c1738551007200440028591000611842438057001a08fc12e8ef500c6007c45b400d800a000c01c8057009603f42c880591a3a04b4112800d02cd016601c8005000603f402c859100b6018410b8295115603ec01c8011090e118428d88b70db222ec45881271169018609a8591044a07ec1648d7880b7224c54640598b22144c553812b00e9015e00280030072121c07d8627009600442c884fd0a1203f402b825d010e018423a859f0459015e0b88229044627dc0338cd9065a0e5c0fd404b80060d8c01c8011000a000c313804b0c7a016c31380571d6204a42a18db304321bcc53188a080af04d40ef404b807200440028003067a142468180fb0b220b64578873108c222dc45d8047917222cc45a80458b3a0b9201cc0110d29009609a859106ca088a008c011000a164400180250c5613cc01c848b0372012c022804716da143457f81c9069e082c19480271d3e1bac14b8470808f000c008800500021644023831d155201742a640478aa2000c00880050002009401c848b0372012c02283f909e61bac18c8693080613143798c5f041a0712022c0010b2201b407e8069008a01440558046808b1644256806d05ae1bac022804783560c52022c069095a01b42c8824d008e371c1eb80448097004401c81b909160094279862b000600142c8804b00ae14340838aff04161bac0d84057800a000c0088039009606e42a88001063202c41e6832a80970e7c0dc848b00d6014c3758a8c808b05d426b4039804a13cc0018011000a000425580af0072038405e884d0eb634746388d531b720fec20f81348073000c0088005000211ac24880b1098a00e41fc832b18be1c740d14039895634ec07540258006004400280010b22158c0a281ed0072122c0dc80450096159418e80251552086423a80010ac616440258aff028a159408b814f03fa03f45538a3f0d2628e410c831480970944025813c808b06e424580010ac6164408681070dd62a341fc8a3f03fe0c6a01cc0010ac607b40a285910bde334a008c0050b22000c19280fb1c92340c2a884610f0e0044250831d06323c1400c823f05ce007c01c860b144e28342c180450de608ca022ca5912ea275416a880a807329345228a31149e160c119401f803e1d0451086f31416160c0b0401f896a0d6c17787708023340c2468aa10282014c2d5801101e61bc200cc59300da12b4160401187262a82001c019000603ec52140038006001400c8011003e04143d5401f8c5a09c40f681c10b22157416c891f053e)))) (q (q (ReplayFast.packedGroup 6 0x1dec3bf866d0dca00bc2a8865310b609042c2831306b2064c1ef87e9050622c2017c2f90366216c0d288b0803f000c15488a1117a0a9c3c988bb0c4618f42438481116622d4305855d1972216c2c282dc803b22f40018146803307240e0801a802b162400a85131a3e2aa42ee40159b4a01742ee40118b4228b2006c8d30b9e26b2005c0030551001658981c703c1000e0018267000a18b4008800d0c8617ec3268287151e041400c8e3d0386001c00e801f0016259c2ad80a5000223ac648827b09f1002e0018005001a18b41338643000e042c00582fd053d002e0018267000a18b40068a8f0bf60a1c01d80110c86041400a864d0386007400f80071c7a006412b86b30b62002c33386cd01ae110c1af810b1a2e19d428481631b061b0c0fb86af04560a3429882fd0de219a41e1830902f239bc44e401f847211dc077401d80060014008800d0c5a099c1438a8f0076041471e8015003a1edc5bb401d80060014008800d0c5a099c1438a8f0076190c08281c3000e38f400c80150c9a192c4ff80db047206bc0f2821b12ce1a2412b86b30b620c4426983e880230014082800300320014683800d04ce18b432181f7000e2a3c01d8015002203ec0e1864d02120004118823901de11dc0c786888023095c0084015809a009c698829e802316ac35786b30de2004418886888023190c38b859d140900360018005151e060c0e18249027d00160018011000a003400c89670ab600543218e41192209ec0f78b32802b00440018267001a259c4bb847b050d003600680050006006412b80110c56005400e8e3d003e18ac133829f0b5a224a00fca8f01ce095c01386b30b6204a43a186ea803b0044315800304ce0054006800512ee00e414280e31a1205fc07380d3018a006412b8e3d066a00bc1288e2b1d3e2a3c57f81e70f16125c1ca864f1d02335c17e821b025213940dc801d0016007a01cc1c319960b0a017c00500060044315800d002a38f4684817f151e154413380e71a12006412b8cd7043604a415c802f0c221d0c2f584d313dd00be36788351446286c4e2860b0175007e2f5804f13e900560088003001a001400c82571c160c9400f80150cce1acc00585b0802b004431584f30006099c00682b503b6007c547803b005e0c94062800512ee02e419a83b308f614ec74f850d092e0e5432788a109ca081400a401f805e000c0088267001a0ad40ed83251c16001400c8257003e17f432686eb01060a74060842e803f000c1338011001a0ad42a8802f03b60c9400c800512ee100c1d9801f0f762b6200fc0e5053a031400c82570bd6134c00f861107d219bc207401f8222007a017c00500060044133800d056a076c1928e0b0032095c230848f13fe1c4411c84210752295c17686b30aa216c4308802e803b06e41f4801c806b2a2c6ec4011806a000c0088d09151e099c68380d706e2189c4ff800500721ef4159829080732a3c68482671a0e035c1b8800b0c1e03144ff86370eae1c2c14d82b309a900d600180111a122a3c1338d0701ae0dc43138001000600446848a8f04ce341c06b83710c4e001400c8052804b234c2788080803f013c46340118006006400f800d018a001c00880250c12002c3088743006a18dc3ab870b17a208ea01ac093141e0fa200ac3051451004600180070032004400f8f17001a072c0e1801504ce039c3888c7704720d842f98039031600d45728461179e158c2f7857b0d4a084201ac00701ce002c133846b092200d46f4875f0e4e13140ae821b029607cc3898587096a09ac48040398386099c07383610be6001c00c8039179e014e2b182570b6228fc1694039800e039c13382e9006b03943a3402f8c6e1d64304839b04061daa00fc58f001a000c00881cb0386005400c801f0d9a034c142853b0686158c11080030022070c0068019002a007c01280070c22002c0628267037218dc3ab875f0e161c9c0ea821b02b6365c2c0826b11fd009600a88bc803f163c13380e7095216941b0401d898a29742f38b5f185a2fdc62682bf04d900660e38a8e802b000c0068627002a099c1858208802b189c13386dd1a0e0d840e18a8e80232a3c001400d9a0e000a002c0070007000c0068979148600142c8800306320bdc18e8011047a268400c8d1d0432059414c8b70802300142c88003001a0c6408280110c5613cc00a850d0532082a00ac0050006003418c85911e0a004400a84f30c560b9c18e824d014e2b9c4bf89790aa2007409a854d039203f414c801b06ba153c2ca85c908c2349c45e401d8b2214244fb8acf1c7d00562c880a707620c6417b831d049a3c145738303022e133c252806b07d62cdc02884e90d1216a41e880a313fa05cc0ce849d0d3e1a8c35740118b220c74126831915ce25fc4bc8563077a051400f81ed0f86014408c8aff16421d74349400d800600140068011162e1eac2c8801516da0074253831d0f0e2bdc383401d8006004458b80050b22003400a8b6d03921eac573810703da13cc00e825508220d7c0be8025072a379a012c0f5162e1eac01780350d0e002c063401d8b222db40e483751b550056002801100062c5c3d58591001a156c00a831d06322684340829906450056006800300222c5c2ad85510f5600142c884f30e46005400e8025026a15340e48e0504aa10441af80351bce) (ReplayFast.packedGroup 6 0x640a980090d1e19ac0008097106e0bf40108b368047234c0208a10802b158400c8001012e1624011818900423c2c0dd80450bb5002600c8589002a00242b0802f0abe076427085e0805f00242b08015003216240ec80230376176a006c1530d1e1772004c009003212c42c480350002156c0064015803200442c4802f0076158418c8d5103121a3c2ee8003002a0dba01dc0190b1200d60c38022805f00644968a7906310026004800b0b1200bc26f85e104c61d22017c0010032025c2c48009004606240108ae8804724b43478cc08013002c2ad8019006a00240dd81528033000404b84c10032008c01781b50b660022017c357004d008e314896709e620cc2ad80010b12008c0178dab0bde0662017c03f09e60d3c57f89f71a4618e401740198982130c2c4804300320fdc0f581e880331304261808c802316542c480470bb2156c00c8037007601140084047803200dc01d84df0ba901162b0852d0e92175200ac58915ee128c1278001002a011c673810311c500562c485d90ab6094c127865109461374179862f067207d41a98051002a003c301897a8077165400080970292008453d852d07c6004201bc001005a18c401b81c7008900de00580358002001c1298197005a1cac04684c10006045200cc595001316242ed80010bba137c04b855907de00242ad856106a9002601081890119000619383f10032000419383f1094a162401b88330ca216942fe85fb0bfe002401d8215006900de19383f1094a162432889fd0012375401b85e0808f0b2c1678277193500362f3800c808b093c521403787e2162c284855b109600dc03740358b160eac5f9852e80571e4c0258029000e0a8c43740298006228435687928047156c4b3883309e6005c68f8022804f002c45e40239666017412240198b12158429683d91e5d00262fd80350b22002412889b70a1a00646ea83a11a3a2ccc35986e10cce170445d401980322aa46c340198bf617cc00b8cd107220e041e985d90a8a3b3c378401780421d740018d388013190c00b8009038207ea004c643002e358c01a85ff0bf617cc2fe83830b2207f401d834307762ecc345868d003208a433e8b7100520e4474480090dc21bc40bd805e8033190c0fe802300ca0e8410980210dbe1b8435980190de229e424a86ec803316542dd84010bba04e200bc5fb131200d42c88017044e32942cd8023155204ca00bc64d0b22142400b8019044a2ab476a83ae8033011401a8dd50b22005c03281fd0032011c3268509074a0db401580271a3a1acc5d986af0cd21b842d4881d0d1a0afc1da87a4804f19fc01386f080573754332864d0a120e94668802b0b2a1acc5938b2b15be2c9455d8b23004e0c845ec8b011cba2a62023c64d0a120e946688dd512e235446ce8663008e2c9c5958adf03022c9458085270142170a023cd510056011668e81730d1100ae1c18d1d01661b8200ccd5b0055005e2c8864d0a12022c00c801707020e94015cda51c3604ea00cc5910a1200d400c802b1baa011c18e8044808f17ec2fe8d5b1b4a0cec36f86af06a2386c2b68948808b14246ea808b010e193432183a506da01140238a891a3a2ecc35786b30cd21bb43708689061a3962023c08b010e131475384390cca368c40e86b90cd21b8434483b51b3612e2022c0870c9a190c1c184cf09d2368c10f881d0d6619a437086890b520ed404f89b8805714243268035070616441128aad075e2c1c1b68da50de219f440e86b917661abc1e1802b046e1d8434440358b2201b40228b110dde02dc0ab86e302de23d42fd847502be022c048850d03f600d2022c0470dde01142848b671b4a26641e384ad0b22194413a88dd124d011e29e84ad00da16440248b110dde02dc0238069154e144c23a8cb0808f2c4437780b700da12b42c880dc808b094409e8b11016e1bba01ec1c70aca0b1401e8e30800b000417881d3159e001201dc5130c96181a01cc2eb110500be29980de803f007c00e803a803f007c003886f005e22d467f8046805f3c2c45d8045005e00e43c98489116d00e602588b9008a118401c804d8f26121c4594039911e1de438a84b70c421102017c8bb005e012c31085510c7a17dc01c88b9096e223c2ce87790ef61c5433681b31162240c4598463088100e6022843900721e4c31e85f7120622dc092807d066100e645988b9117600bc0258261080a18342a884f10071012e0018882805f00ec01780478f26011600186c88077007c003886e805f007c31d8625116a17d4320846119da001c45d874b16aa00bc4ac895312ae16740d682e51926012a017cb550e9618ec31285f50c82118467688bb005e1644286833d008e22da017c01f000e1d2c28d8b550c76189445a860f19da22ec0178a17142a242c2ce84b70b0a0b844d7402f96aa18ec31288b50bea19042308ced005e15ec2c2850d1222243c19e8044805f33b431d8625116a2d54003874b0a3600bc13e8a24805f1904230863b0c4a22d42028b55000e1d2c28d878d000609f4487883105c201e44ca89851b81007e00f886f005e228201cc59d0c3a1ccc2948779051e3b6a017c0030542220a00fc0031106000c15488bb11420a9c3c988bd003e22dc244892b0c82183c31182eb0aa222e411a859d05f2216a00fc8a1003e22e430f82a70f2622ec175859d1cbe)) (q (ReplayFast.packedGroup 4 0x26000858900221214006850f0a1a00541a78009001f001c5738d22801316240068001002212145908aff08fe122400480210c0e290c00085890a1a336c01e82671b5a055408a40098b1200340008011090a2c842878aff08fe002400b80bf0c0d0036008848500021624006856509ee003c00684f709ea002c0088489002609e452140138022122451e895c801f001c57381cc801b00340078319002211fc00185bc801b0044244800d0b1214540e58a42801b00442448001007e0032008c011000a004c27384a30012000400c856b112204ba00cc01100121ec200ac7350a1d00460008589000a139c25184a7001200442868641002a006400dc007001500662c480110a1a0cf400284e70946000425384eb07ba002400a803d143620d450889150c160e3a00ac521025d004600484f509ee0bd400d4009800a00042c4800900220054287856b0bf6180c2fa803306622a7200ac589002200c402e85e107ee0142008c5890ab600446d1805d03d100460008561001b00b445e40098b1200242ad868100a9002600280010b12067c287856b09ea00cc15e807f069d001600a800d000206240048ae1010e00440028a42802300ec00a855b0032004400080370049003600c803b0ab6005400884b1000216240068037005e128c1f98022805f) (q (ReplayFast.packedGroup 3 0x7c28180010c7603b42ba40078ac2007a001c003000b001443740038fd2002c00388a10006007c01481170ac2000400680090c8222dc45a803916960132006c0071142002c0c9818d116e2d543c9400b804e001c00e886e801300144378007001600a479488bc800b012c00f858900020a941518793117a22dc67f85610c8218ec02688b508c217d409883f51cb500060078009000200342a880050022004c6008ae705fd004e001807102450016002846109d600242eb8561063a009a008c01b0019003e0d38008801b00242b088bc801300ac0018011090a00042448589001217d4287850d002a0d3c00782a91179) (ReplayFast.packedGroup 0 0xa002c00380030016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33408 : (runProg 6 (evenMask 217) (s33408,get4 s33408 0) p33408).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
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
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4141 := (m.poolC true [19, 35] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [20, 43] [57] 0 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h28 h36 h46 h64 h75 h80 h84 h87 h94 h100 h109 h114 h117 h127 h128
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u92 := (R u28 Z1394 28)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4141 u20 20) u36 36) u84 84) u100 100)
  have u67 := (R (R (R (R Z4142 u20 20) u36 36) u84 84) u100 100)
  have u5 := (R (R (R (R Z4143 u20 20) u36 36) u84 84) u100 100)
  have u69 := (R (R (R (R Z4144 u20 20) u36 36) u84 84) u100 100)
  have u45 := (R (R (R (R (R Z5130 u20 20) u36 36) u84 84) u100 100) u109 109)
  have u53 := (R (R (R (R (R Z5134 u20 20) u36 36) u84 84) u100 100) u117 117)
  have u63 := (R (R (R (R (R Z5137 u20 20) u36 36) u84 84) u100 100) u127 127)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s33408 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4934,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1078,Z5635,Z1078,Z1078⟩,⟨(R Z2082 u100 100),(R Z7441 u80 80),(R Z2082 u100 100),(R Z2082 u100 100)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u7 Z315 7),(R (R Z5089 u20 20) u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1313,Z6000,Z1313,Z1313⟩,Z2278,Z3375⟩,⟨⟨(R u75 Z525 75),Z5240,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R (R Z1605 u87 87) u127 127),Z6408,(R (R Z1605 u87 87) u127 127),(R (R Z1605 u87 87) u127 127)⟩,(R u114 Z2592 114),Z3690⟩,⟨⟨(R u71 Z745 71),Z5418,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R Z1923 u69 69) u109 109) u117 117),(R Z6886 u80 80),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z1923 u69 69) u109 109) u117 117)⟩,(R u62 (R u53 Z2781 53) 62),(R (R Z4733 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4970,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1123 u94 94),(R (R Z5677 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2166,Z7627,Z2166,Z2166⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z343 7),(R (R (R (R Z5115 u20 20) u36 36) u84 84) u100 100),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u28 Z1395 28),Z6068,(R u28 Z1395 28),(R u28 Z1395 28)⟩,(R (R u45 Z2321 45) u61 61),Z3470⟩,⟨⟨Z564,Z5266,Z564,Z564⟩,⟨(R u1 Z1663 1),Z6492,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2623,Z3739⟩,⟨⟨(R u1 Z814 1),Z5462,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1963,Z6924,Z1963,Z1963⟩,(R u63 (R u53 Z2836 53) 63),(R (R Z4766 u20 20) u84 84)⟩⟩,⟨⟨⟨Z87,Z5018,Z87,Z87⟩,⟨Z1197,Z5745,Z1197,Z1197⟩,⟨(R Z2212 u11 11),Z7728,(R Z2212 u11 11),(R Z2212 u11 11)⟩,(R (R (R Z3123 u92 92) u122 122) u128 128)⟩,⟨⟨(R u75 (R u65 Z428 65) 75),(R (R Z5145 u20 20) u84 84),(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨(R Z1469 u61 61),Z6240,(R Z1469 u61 61),(R Z1469 u61 61)⟩,Z2432,Z3545⟩,⟨⟨Z628,Z5337,Z628,Z628⟩,⟨Z1743,Z6600,Z1743,Z1743⟩,Z2658,Z3827⟩,⟨⟨(R u114 Z897 114),(R (R Z5523 u36 36) u100 100),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u7 Z1995 7),Z7031,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z2897,Z4831⟩⟩,⟨⟨⟨Z287,(R (R Z5064 u20 20) u84 84),Z287,Z287⟩,⟨(R u57 Z1239 57),Z5845,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,Z7844,Z2242,Z2242⟩,Z3319⟩,⟨⟨Z479,Z5205,Z479,Z479⟩,⟨(R u62 Z1518 62),(R Z6316 u80 80),(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2485,Z3611⟩,⟨⟨Z685,Z5366,Z685,Z685⟩,⟨Z1808,Z6692,Z1808,Z1808⟩,(R u114 Z2703 114),Z3866⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5591 u36 36) u100 100),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z2050,Z7119,Z2050,Z2050⟩,(R Z2930 u128 128),(R (R Z4905 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4940 u36 36) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1089,(R (R Z5653 u36 36) u100 100),Z1089,Z1089⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z7458 u80 80),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u71 Z322 71),(R (R Z5093 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6016,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2287,Z3384⟩,⟨⟨(R u75 Z535 75),(R (R Z5247 u36 36) u100 100),(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u28 Z1611 28),Z6428,(R u28 Z1611 28),(R u28 Z1611 28)⟩,(R u114 Z2602 114),Z3707⟩,⟨⟨(R u71 Z751 71),(R (R Z5431 u36 36) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1937,Z6890,Z1937,Z1937⟩,(R u126 (R u114 Z2809 114) 126),Z4749⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4979 u36 36) u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u94 94),(R (R Z5691 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2175,Z7656,Z2175,Z2175⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z364 71),(R (R Z5120 u20 20) u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1401 28),Z6084,(R u28 Z1401 28),(R u28 Z1401 28)⟩,(R u126 Z2391 126),Z3489⟩,⟨⟨(R u75 Z576 75),Z5278,(R u75 Z576 75),(R u75 Z576 75)⟩,⟨(R u65 Z1689 65),Z6512,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2635,Z3763⟩,⟨⟨(R u65 Z840 65),Z5491,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1973,(R Z6933 u80 80),Z1973,Z1973⟩,(R (R Z2872 u117 117) u127 127),(R (R Z4787 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u20 20) u36 36),Z5037,(R (R (R Z164 u3 3) u20 20) u36 36),(R (R (R Z164 u3 3) u20 20) u36 36)⟩,⟨Z1206,Z5758,Z1206,Z1206⟩,⟨Z2220,Z7778,Z2220,Z2220⟩,(R (R u62 (R (R Z3194 u46 46) u61 61) 62) u64 64)⟩,⟨⟨Z453,(R (R Z5160 u20 20) u84 84),Z453,Z453⟩,⟨Z1487,Z6260,Z1487,Z1487⟩,(R (R Z2450 u109 109) u127 127),Z3551⟩,⟨⟨(R (R Z649 u69 69) u109 109),Z5343,(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,⟨Z1756,Z6632,Z1756,Z1756⟩,Z2662,Z3833⟩,⟨⟨(R u114 Z909 114),Z5537,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R u71 Z2010 71),Z7054,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R Z2904 u64 64),(R (R Z4840 u36 36) u100 100)⟩⟩,⟨⟨⟨Z291,(R (R Z5073 u20 20) u84 84),Z291,Z291⟩,⟨(R u121 Z1268 121),Z5906,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z7849,Z2248,Z2248⟩,Z3326⟩,⟨⟨Z483,Z5212,Z483,Z483⟩,⟨(R u63 Z1557 63),(R Z6332 u80 80),(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R Z2504 u80 80) u128 128),Z3632⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5377,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R (R Z1816 u67 67) u100 100),(R Z6716 u80 80),(R (R Z1816 u67 67) u100 100),(R (R Z1816 u67 67) u100 100)⟩,(R u53 Z2723 53),Z3875⟩,⟨⟨(R u53 Z1032 53),Z5601,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2055 u36 36),Z7167,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u57 Z2940 57),(R (R (R (R Z4909 u20 20) u36 36) u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4949,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R (R Z5661 u36 36) u100 100),Z1103,Z1103⟩,⟨(R u121 Z2123 121),(R Z7483 u80 80),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨(R u7 Z335 7),(R (R Z5100 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1352,Z6029,Z1352,Z1352⟩,(R Z2293 u100 100),Z3390⟩,⟨⟨(R u75 (R Z543 u67 67) 75),(R (R Z5253 u36 36) u100 100),(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u28 Z1623 28),Z6452,(R u28 Z1623 28),(R u28 Z1623 28)⟩,(R (R u114 Z2610 114) u122 122),Z3715⟩,⟨⟨Z773,(R (R Z5444 u36 36) u100 100),Z773,Z773⟩,⟨Z1951,Z6895,Z1951,Z1951⟩,(R u126 (R u114 Z2816 114) 126),(R (R Z4755 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4995 u36 36) u100 100),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u7 Z1139 7),Z5710,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2185 u122 122),Z7684,(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3071⟩,⟨⟨(R Z386 u80 80),(R (R (R (R Z5127 u20 20) u36 36) u84 84) u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u28 Z1410 28),(R Z6112 u80 80),(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2401,Z3503⟩,⟨⟨Z599,Z5304,Z599,Z599⟩,⟨(R u65 Z1698 65),Z6532,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2646,Z3800⟩,⟨⟨(R u65 Z849 65),Z5511,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1977,Z6955,Z1977,Z1977⟩,(R (R Z2876 u87 87) u127 127),Z4796⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z5054,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,⟨Z1224,Z5772,Z1224,Z1224⟩,⟨Z2226,Z7793,Z2226,Z2226⟩,(R (R u126 (R (R Z3210 u94 94) u122 122) 126) u128 128)⟩,⟨⟨Z467,(R (R Z5184 u20 20) u84 84),Z467,Z467⟩,⟨(R Z1498 u94 94),Z6276,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2459,Z3585⟩,⟨⟨Z653,(R (R Z5352 u36 36) u100 100),Z653,Z653⟩,⟨Z1765,Z6652,Z1765,Z1765⟩,Z2666,Z3840⟩,⟨⟨(R (R Z938 u3 3) u20 20),Z5552,(R (R Z938 u3 3) u20 20),(R (R Z938 u3 3) u20 20)⟩,⟨(R u71 Z2018 71),(R Z7068 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z2916,(R (R Z4847 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R Z5077 u20 20) u84 84),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u121 Z1276 121),Z5960,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2255,Z3351⟩,⟨⟨Z487,(R (R Z5223 u36 36) u100 100),Z487,Z487⟩,⟨Z1574,Z6352,Z1574,Z1574⟩,(R u57 (R u53 Z2518 53) 57),Z3645⟩,⟨⟨Z705,Z5385,Z705,Z705⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z6764 u80 80),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,(R (R u53 Z2740 53) u61 61),Z3879⟩,⟨⟨Z1054,Z5612,Z1054,Z1054⟩,⟨Z2070,(R Z7299 u80 80),Z2070,Z2070⟩,(R (R u57 Z2948 57) u61 61),(R (R Z4914 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4966,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1114,(R (R Z5669 u36 36) u100 100),Z1114,Z1114⟩,⟨(R Z2159 u46 46),Z7508,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨(R u7 Z339 7),(R (R Z5106 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u75 Z1384 75),Z6048,(R u75 Z1384 75),(R u75 Z1384 75)⟩,(R (R (R u45 Z2316 45) u46 46) u61 61),Z3447⟩,⟨⟨(R u28 Z558 28),Z5259,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),Z6472,(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,Z2616,Z3733⟩,⟨⟨Z780,(R (R Z5452 u36 36) u100 100),Z780,Z780⟩,⟨Z1957,Z6899,Z1957,Z1957⟩,(R u63 (R u53 Z2827 53) 63),(R (R Z4759 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5007,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1146 7),Z5718,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2189,Z7704,Z2189,Z2189⟩,(R (R Z3118 u122 122) u128 128)⟩,⟨⟨(R u65 Z421 65),(R (R (R (R Z5133 u20 20) u36 36) u84 84) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z6148,Z1450,Z1450⟩,Z2408,Z3519⟩,⟨⟨(R u45 Z615 45),Z5327,(R u45 Z615 45),(R u45 Z615 45)⟩,⟨(R u65 Z1704 65),Z6584,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2652,Z3806⟩,⟨⟨(R u65 Z856 65),Z5518,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1987 7),Z6991,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2885,Z4819⟩⟩,⟨⟨⟨Z267,(R (R Z5060 u20 20) u84 84),Z267,Z267⟩,⟨(R (R Z1231 u84 84) u87 87),Z5797,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨(R u75 Z2233 75),Z7828,(R u75 Z2233 75),(R u75 Z2233 75)⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩,⟨⟨Z473,(R (R Z5196 u36 36) u100 100),Z473,Z473⟩,⟨(R u62 Z1510 62),(R Z6296 u80 80),(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R Z2475 u46 46) u64 64),Z3594⟩,⟨⟨Z663,(R (R Z5358 u36 36) u100 100),Z663,Z663⟩,⟨(R (R Z1790 u3 3) u36 36),Z6672,(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,(R (R (R Z2692 u20 20) u36 36) u50 50),Z3860⟩,⟨⟨(R Z943 u3 3),Z5578,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R u71 Z2023 71),(R Z7074 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z2925 u128 128),Z4866⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5083 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1288,Z5980,Z1288,Z1288⟩,Z2271,Z3357⟩,⟨⟨Z491,Z5233,Z491,Z491⟩,⟨Z1591,Z6384,Z1591,Z1591⟩,(R u121 Z2547 121),Z3671⟩,⟨⟨(R u7 Z719 7),Z5401,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1918 u109 109) u117 117),Z6879,(R (R Z1918 u109 109) u117 117),(R (R Z1918 u109 109) u117 117)⟩,(R (R u53 Z2745 53) u61 61),Z3883⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z5620,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R Z2077 u100 100),Z7393,(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R u121 Z2957 121),Z4923⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4935,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z5636,Z1079,Z1079⟩,⟨Z2083,(R Z7443 u80 80),Z2083,Z2083⟩,(R u121 Z2962 121)⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z5090 u20 20) u36 36) u84 84) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1322,Z6004,Z1322,Z1322⟩,Z2280,Z3376⟩,⟨⟨(R u75 Z526 75),Z5242,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨Z1606,Z6416,Z1606,Z1606⟩,(R u114 Z2596 114),Z3691⟩,⟨⟨(R u71 Z746 71),(R (R Z5419 u36 36) u100 100),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1924,Z6887,Z1924,Z1924⟩,(R u62 Z2786 62),(R (R Z4739 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4972,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1124 u94 94),(R (R Z5678 u36 36) u100 100),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2167,Z7628,Z2167,Z2167⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z344 7),(R (R Z5116 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u28 Z1397 28),Z6072,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 Z2386 126),Z3471⟩,⟨⟨(R u28 Z565 28),Z5272,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R u1 Z1672 1),Z6500,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2626,Z3756⟩,⟨⟨(R u1 Z817 1),Z5466,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1968,Z6926,Z1968,Z1968⟩,(R u63 (R u53 Z2839 53) 63),(R (R Z4772 u36 36) u100 100)⟩⟩,⟨⟨⟨Z141,Z5019,Z141,Z141⟩,⟨Z1202,Z5750,Z1202,Z1202⟩,⟨(R Z2213 u11 11),Z7729,(R Z2213 u11 11),(R Z2213 u11 11)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u65 Z431 65),(R (R Z5146 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1470 u61 61),Z6244,(R Z1470 u61 61),(R Z1470 u61 61)⟩,Z2434,Z3546⟩,⟨⟨Z631,Z5338,Z631,Z631⟩,⟨(R u114 Z1744 114),Z6604,(R u114 Z1744 114),(R u114 Z1744 114)⟩,Z2659,Z3829⟩,⟨⟨(R u114 Z899 114),(R (R Z5529 u36 36) u100 100),(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u7 Z1996 7),Z7032,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z2899 u64 64),Z4836⟩⟩,⟨⟨⟨Z288,(R (R Z5066 u20 20) u84 84),Z288,Z288⟩,⟨(R u57 Z1242 57),Z5850,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,Z7845,Z2243,Z2243⟩,Z3320⟩,⟨⟨Z480,Z5206,Z480,Z480⟩,⟨(R u62 Z1519 62),(R Z6320 u80 80),(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2491,Z3613⟩,⟨⟨Z687,Z5368,Z687,Z687⟩,⟨(R (R Z1813 u67 67) u100 100),Z6708,(R (R Z1813 u67 67) u100 100),(R (R Z1813 u67 67) u100 100)⟩,(R (R Z2717 u84 84) u100 100),Z3868⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5595 u36 36) u100 100),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z2052 u36 36),Z7124,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u57 Z2935 57),(R (R Z4906 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4942,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1098,(R (R Z5654 u36 36) u100 100),Z1098,Z1098⟩,⟨(R u121 Z2112 121),(R Z7460 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u71 Z331 71),(R (R Z5095 u20 20) u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),Z6020,(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,(R Z2289 u100 100),Z3385⟩,⟨⟨(R u75 Z538 75),(R (R Z5248 u36 36) u100 100),(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u28 Z1612 28),Z6432,(R u28 Z1612 28),(R u28 Z1612 28)⟩,(R u114 Z2605 114),Z3708⟩,⟨⟨Z762,Z5438,Z762,Z762⟩,⟨(R Z1948 u46 46),Z6892,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u126 Z2812 126),(R (R Z4751 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4981,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R (R Z5699 u36 36) u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2177,Z7669,Z2177,Z2177⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z366 71),(R (R Z5122 u20 20) u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u28 Z1404 28),Z6092,(R u28 Z1404 28),(R u28 Z1404 28)⟩,(R u126 Z2393 126),Z3498⟩,⟨⟨(R u75 Z581 75),Z5283,(R u75 Z581 75),(R u75 Z581 75)⟩,⟨(R u65 Z1692 65),Z6516,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2643,Z3789⟩,⟨⟨(R u65 Z843 65),Z5492,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1974,(R Z6938 u80 80),Z1974,Z1974⟩,(R (R (R Z2873 u87 87) u117 117) u127 127),Z4790⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u20 20) u36 36),Z5040,(R (R (R Z166 u3 3) u20 20) u36 36),(R (R (R Z166 u3 3) u20 20) u36 36)⟩,⟨(R Z1207 u20 20),Z5759,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u75 Z2222 75),Z7787,(R u75 Z2222 75),(R u75 Z2222 75)⟩,(R u126 Z3197 126)⟩,⟨⟨Z456,(R (R Z5163 u20 20) u84 84),Z456,Z456⟩,⟨(R Z1495 u94 94),Z6264,(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2451 u109 109) u127 127),Z3564⟩,⟨⟨(R (R Z650 u69 69) u109 109),Z5347,(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,⟨(R u114 Z1757 114),Z6636,(R u114 Z1757 114),(R u114 Z1757 114)⟩,Z2663,Z3835⟩,⟨⟨(R u114 Z910 114),Z5544,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨(R u71 Z2012 71),Z7055,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2910,(R (R Z4842 u36 36) u100 100)⟩⟩,⟨⟨⟨Z292,(R (R Z5074 u20 20) u84 84),Z292,Z292⟩,⟨(R u121 Z1270 121),Z5930,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2249,Z7850,Z2249,Z2249⟩,Z3328⟩,⟨⟨Z484,Z5215,Z484,Z484⟩,⟨(R u63 Z1560 63),(R Z6340 u80 80),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R Z2505 u80 80) u128 128),Z3633⟩,⟨⟨(R (R Z702 u80 80) u94 94),Z5379,(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1817 u67 67),Z6732,(R Z1817 u67 67),(R Z1817 u67 67)⟩,(R u53 Z2731 53),Z3876⟩,⟨⟨Z1034,Z5603,Z1034,Z1034⟩,⟨Z2058,Z7169,Z2058,Z2058⟩,(R u57 Z2941 57),(R (R Z4910 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4950,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R (R Z5663 u36 36) u100 100),Z1105,Z1105⟩,⟨(R u121 Z2125 121),(R Z7484 u80 80),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z336 7),(R (R Z5102 u20 20) u84 84),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1378,Z6032,Z1378,Z1378⟩,(R Z2294 u100 100),Z3415⟩,⟨⟨(R u75 (R Z544 u67 67) 75),(R (R Z5255 u36 36) u100 100),(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R Z1630 u64 64),Z6460,(R Z1630 u64 64),(R Z1630 u64 64)⟩,(R (R u114 Z2611 114) u122 122),Z3716⟩,⟨⟨Z774,(R (R Z5445 u36 36) u100 100),Z774,Z774⟩,⟨Z1952,Z6896,Z1952,Z1952⟩,(R u126 Z2818 126),(R (R (R (R Z4756 u20 20) u36 36) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4999 u36 36) u100 100),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u7 Z1141 7),Z5712,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2186 u122 122),Z7700,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u28 Z3080 28)⟩,⟨⟨(R u1 Z392 1),(R (R (R (R Z5128 u20 20) u36 36) u84 84) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u28 Z1413 28),Z6116,(R u28 Z1413 28),(R u28 Z1413 28)⟩,(R u45 Z2402 45),Z3505⟩,⟨⟨(R u45 Z603 45),Z5310,(R u45 Z603 45),(R u45 Z603 45)⟩,⟨(R u65 Z1700 65),Z6572,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2647,Z3801⟩,⟨⟨(R u65 Z851 65),Z5512,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1981 7),Z6978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R (R Z2877 u87 87) u117 117) u127 127),Z4797⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u84 84) u100 100),(R (R Z5057 u20 20) u84 84),(R (R (R Z191 u67 67) u84 84) u100 100),(R (R (R Z191 u67 67) u84 84) u100 100)⟩,⟨Z1228,Z5780,Z1228,Z1228⟩,⟨(R u75 Z2228 75),Z7813,(R u75 Z2228 75),(R u75 Z2228 75)⟩,(R u63 Z3229 63)⟩,⟨⟨Z469,(R (R Z5185 u20 20) u84 84),Z469,Z469⟩,⟨(R u62 Z1504 62),Z6284,(R u62 Z1504 62),(R u62 Z1504 62)⟩,Z2461,Z3589⟩,⟨⟨Z654,(R (R Z5353 u36 36) u100 100),Z654,Z654⟩,⟨(R (R Z1787 u3 3) u36 36),Z6656,(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,Z2671,Z3854⟩,⟨⟨(R (R Z940 u3 3) u20 20),Z5557,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u71 Z2019 71),(R Z7069 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z2917,Z4852⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5078 u20 20) u84 84),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u121 Z1277 121),Z5968,(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2258,Z3352⟩,⟨⟨Z488,Z5225,Z488,Z488⟩,⟨Z1580,Z6356,Z1580,Z1580⟩,(R u121 (R u114 Z2535 114) 121),Z3647⟩,⟨⟨(R u7 Z707 7),Z5387,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6874,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,(R (R u53 Z2741 53) u61 61),Z3880⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5614,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨Z2071,(R Z7303 u80 80),Z2071,Z2071⟩,(R u121 Z2954 121),(R (R Z4918 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4967 u36 36) u100 100),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1115,(R (R Z5670 u36 36) u100 100),Z1115,Z1115⟩,⟨(R Z2161 u46 46),Z7518,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u63 (R u57 Z3030 57) 63)⟩,⟨⟨(R u7 Z340 7),(R (R Z5110 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u75 Z1386 75),Z6052,(R u75 Z1386 75),(R u75 Z1386 75)⟩,(R (R (R u45 Z2318 45) u46 46) u61 61),Z3456⟩,⟨⟨(R u28 Z560 28),Z5261,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6476,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,Z2619,Z3735⟩,⟨⟨Z782,Z5454,Z782,Z782⟩,⟨Z1959,Z6900,Z1959,Z1959⟩,(R u53 Z2828 53),(R (R Z4761 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5012,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1148 7),Z5735,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2194,Z7714,Z2194,Z2194⟩,(R (R (R Z3119 u92 92) u122 122) u128 128)⟩,⟨⟨(R u65 Z422 65),(R (R (R (R Z5135 u20 20) u36 36) u84 84) u100 100),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1458,Z6160,Z1458,Z1458⟩,(R u63 Z2411 63),Z3524⟩,⟨⟨(R u45 Z618 45),(R (R Z5328 u36 36) u100 100),(R u45 Z618 45),(R u45 Z618 45)⟩,⟨Z1706,Z6588,Z1706,Z1706⟩,Z2655,Z3808⟩,⟨⟨Z859,Z5519,Z859,Z859⟩,⟨(R u7 Z1990 7),Z7018,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2888,(R (R Z4826 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R (R (R Z5061 u20 20) u36 36) u84 84) u100 100),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R Z1232 u87 87),Z5799,(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u75 Z2234 75),Z7832,(R u75 Z2234 75),(R u75 Z2234 75)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩,⟨⟨Z476,Z5197,Z476,Z476⟩,⟨(R u62 Z1513 62),(R Z6300 u80 80),(R u62 Z1513 62),(R u62 Z1513 62)⟩,(R (R Z2477 u46 46) u64 64),Z3595⟩,⟨⟨(R Z675 u46 46),(R (R Z5360 u36 36) u100 100),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R Z1791 u3 3),Z6680,(R Z1791 u3 3),(R Z1791 u3 3)⟩,(R u114 Z2693 114),Z3861⟩,⟨⟨Z958,(R (R Z5587 u36 36) u100 100),Z958,Z958⟩,⟨Z2024,(R Z7078 u80 80),Z2024,Z2024⟩,(R Z2926 u128 128),Z4869⟩⟩,⟨⟨⟨(R u7 Z305 7),(R (R Z5085 u20 20) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u28 Z1291 28),Z5984,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2272,Z3359⟩,⟨⟨Z492,(R (R Z5235 u36 36) u100 100),Z492,Z492⟩,⟨(R (R Z1601 u87 87) u127 127),Z6392,(R (R Z1601 u87 87) u127 127),(R (R Z1601 u87 87) u127 127)⟩,(R u121 Z2548 121),Z3672⟩,⟨⟨(R u7 Z720 7),Z5409,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1920 u69 69) u117 117),Z6882,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z2772,Z3884⟩,⟨⟨(R (R (R Z1075 u69 69) u87 87) u117 117),Z5622,(R (R (R Z1075 u69 69) u87 87) u117 117),(R (R (R Z1075 u69 69) u87 87) u117 117)⟩,⟨(R Z2078 u100 100),(R Z7410 u80 80),(R Z2078 u100 100),(R Z2078 u100 100)⟩,(R u121 Z2958 121),Z4924⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4938,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1082,Z5644,Z1082,Z1082⟩,⟨(R u57 Z2086 57),(R Z7456 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5091 u20 20) u84 84),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),Z6008,(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,Z2281,Z3378⟩,⟨⟨(R u75 Z529 75),Z5244,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u28 Z1607 28),Z6420,(R u28 Z1607 28),(R u28 Z1607 28)⟩,(R u114 Z2598 114),Z3694⟩,⟨⟨(R u75 (R u71 Z748 71) 75),Z5424,(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1925,Z6888,Z1925,Z1925⟩,(R u62 Z2787 62),Z4746⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4974,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u94 94),(R (R Z5688 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2169,Z7634,Z2169,Z2169⟩,(R u121 Z3047 121)⟩,⟨⟨(R u71 Z361 71),(R (R Z5117 u20 20) u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1398 28),Z6076,(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R u126 Z2388 126),Z3472⟩,⟨⟨(R u28 Z566 28),Z5274,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u1 Z1674 1),Z6504,(R u1 Z1674 1),(R u1 Z1674 1)⟩,Z2631,Z3759⟩,⟨⟨(R u1 Z819 1),Z5468,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1971,Z6928,Z1971,Z1971⟩,(R u63 (R u53 Z2840 53) 63),Z4773⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u20 20),Z5022,(R (R Z162 u3 3) u20 20),(R (R Z162 u3 3) u20 20)⟩,⟨(R Z1203 u20 20),Z5754,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2217,Z7731,Z2217,Z2217⟩,(R u62 Z3190 62)⟩,⟨⟨Z440,(R (R Z5148 u20 20) u84 84),Z440,Z440⟩,⟨(R Z1472 u61 61),Z6248,(R Z1472 u61 61),(R Z1472 u61 61)⟩,(R (R Z2448 u109 109) u127 127),Z3547⟩,⟨⟨(R Z646 u69 69),(R (R Z5340 u36 36) u100 100),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u114 Z1746 114),Z6612,(R u114 Z1746 114),(R u114 Z1746 114)⟩,Z2660,Z3830⟩,⟨⟨Z907,(R (R Z5530 u36 36) u100 100),Z907,Z907⟩,⟨(R u7 Z1997 7),Z7033,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z2900 u64 64),(R (R Z4838 u36 36) u100 100)⟩⟩,⟨⟨⟨Z289,(R (R Z5070 u20 20) u84 84),Z289,Z289⟩,⟨(R u57 Z1248 57),Z5866,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z7847,Z2245,Z2245⟩,Z3321⟩,⟨⟨Z481,(R (R Z5210 u36 36) u100 100),Z481,Z481⟩,⟨(R u62 Z1520 62),(R Z6324 u80 80),(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R Z2501 u128 128),Z3619⟩,⟨⟨Z696,Z5371,Z696,Z696⟩,⟨(R (R Z1814 u67 67) u100 100),Z6713,(R (R Z1814 u67 67) u100 100),(R (R Z1814 u67 67) u100 100)⟩,(R u53 Z2720 53),Z3873⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z5596 u36 36) u100 100),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R Z2053 u36 36),Z7154,(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R u57 Z2936 57),(R (R Z4907 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4945,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1101,(R (R Z5656 u36 36) u100 100),Z1101,Z1101⟩,⟨(R u121 Z2117 121),(R Z7470 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R Z5097 u20 20) u84 84),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87),(R (R u71 (R (R Z333 u67 67) u69 69) 71) u87 87)⟩,⟨Z1341,Z6024,Z1341,Z1341⟩,(R Z2290 u100 100),Z3386⟩,⟨⟨(R u75 (R Z540 u67 67) 75),(R (R Z5249 u36 36) u100 100),(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨Z1614,Z6440,Z1614,Z1614⟩,(R (R u114 Z2607 114) u122 122),Z3710⟩,⟨⟨Z770,Z5441,Z770,Z770⟩,⟨(R Z1949 u46 46),Z6893,(R Z1949 u46 46),(R Z1949 u46 46)⟩,(R u126 Z2813 126),(R (R Z4753 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4992 u36 36) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u7 Z1135 7),(R (R Z5700 u36 36) u100 100),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2180,Z7682,Z2180,Z2180⟩,(R u121 Z3060 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5124 u20 20) u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u28 Z1406 28),Z6100,(R u28 Z1406 28),(R u28 Z1406 28)⟩,(R u126 Z2394 126),Z3500⟩,⟨⟨Z587,Z5295,Z587,Z587⟩,⟨(R u65 Z1694 65),Z6524,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2644,Z3795⟩,⟨⟨(R u65 Z845 65),(R (R Z5509 u36 36) u100 100),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1975,(R Z6941 u80 80),Z1975,Z1975⟩,(R (R Z2874 u87 87) u117 117),Z4792⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u84 84),Z5048,(R (R Z188 u67 67) u84 84),(R (R Z188 u67 67) u84 84)⟩,⟨Z1222,Z5769,Z1222,Z1222⟩,⟨Z2223,Z7791,Z2223,Z2223⟩,(R u126 Z3198 126)⟩,⟨⟨Z459,(R (R Z5173 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1496 u94 94),Z6268,(R Z1496 u94 94),(R Z1496 u94 94)⟩,(R (R Z2453 u109 109) u127 127),Z3566⟩,⟨⟨(R (R Z651 u69 69) u109 109),Z5349,(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,⟨(R u114 Z1758 114),Z6640,(R u114 Z1758 114),(R u114 Z1758 114)⟩,Z2664,Z3837⟩,⟨⟨(R Z911 u84 84),Z5546,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u71 Z2013 71),Z7060,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2911,(R (R Z4844 u36 36) u100 100)⟩⟩,⟨⟨⟨Z293,(R (R Z5075 u20 20) u84 84),Z293,Z293⟩,⟨(R u121 Z1271 121),Z5942,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2252,Z7851,Z2252,Z2252⟩,Z3335⟩,⟨⟨Z485,Z5219,Z485,Z485⟩,⟨(R u63 Z1563 63),(R Z6344 u80 80),(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R Z2506 u80 80) u128 128),Z3642⟩,⟨⟨(R Z703 u94 94),Z5380,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1871,(R Z6733 u80 80),Z1871,Z1871⟩,(R u53 Z2735 53),Z3877⟩,⟨⟨(R u53 Z1038 53),Z5608,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2059,(R Z7293 u80 80),Z2059,Z2059⟩,(R u57 Z2945 57),(R (R Z4911 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4952,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R (R Z5665 u36 36) u100 100),Z1106,Z1106⟩,⟨(R Z2131 u109 109),(R Z7485 u80 80),(R Z2131 u109 109),(R Z2131 u109 109)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z337 7),(R (R (R (R Z5103 u20 20) u36 36) u84 84) u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u75 Z1379 75),Z6040,(R u75 Z1379 75),(R u75 Z1379 75)⟩,(R u45 Z2310 45),Z3443⟩,⟨⟨(R u75 (R Z545 u67 67) 75),(R (R Z5256 u36 36) u100 100),(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),Z6464,(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,(R (R u114 Z2612 114) u122 122),Z3719⟩,⟨⟨Z777,(R (R Z5447 u36 36) u100 100),Z777,Z777⟩,⟨Z1954,Z6897,Z1954,Z1954⟩,Z2825,(R (R Z4757 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5000 u36 36) u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1143 7),Z5714,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2187 u122 122),Z7701,(R Z2187 u122 122),(R Z2187 u122 122)⟩,(R u28 Z3091 28)⟩,⟨⟨(R u75 (R u65 Z415 65) 75),(R (R (R (R Z5129 u20 20) u36 36) u84 84) u100 100),(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨(R u28 (R Z1415 u20 20) 28),Z6120,(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,(R u63 (R u45 Z2404 45) 63),Z3506⟩,⟨⟨(R u45 Z606 45),(R (R Z5315 u36 36) u100 100),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u65 Z1701 65),Z6576,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2649,Z3803⟩,⟨⟨(R u65 Z853 65),Z5514,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1984 7),Z6983,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2878,(R (R Z4814 u36 36) u100 100)⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u84 84) u100 100),(R (R Z5058 u20 20) u84 84),(R (R (R Z192 u67 67) u84 84) u100 100),(R (R (R Z192 u67 67) u84 84) u100 100)⟩,⟨(R (R Z1229 u84 84) u87 87),Z5781,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨(R u75 Z2230 75),Z7817,(R u75 Z2230 75),(R u75 Z2230 75)⟩,(R u63 Z3231 63)⟩,⟨⟨Z470,(R (R Z5190 u20 20) u84 84),Z470,Z470⟩,⟨(R u62 Z1507 62),Z6288,(R u62 Z1507 62),(R u62 Z1507 62)⟩,Z2463,Z3591⟩,⟨⟨Z657,(R (R Z5354 u36 36) u100 100),Z657,Z657⟩,⟨(R (R Z1788 u3 3) u36 36),Z6664,(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,(R (R (R Z2689 u20 20) u36 36) u50 50),Z3858⟩,⟨⟨(R (R Z941 u3 3) u20 20),Z5567,(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨(R u71 Z2021 71),(R Z7071 u80 80),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z2920,Z4863⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5079 u20 20) u84 84),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u121 Z1279 121),(R Z5972 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2261,Z3353⟩,⟨⟨Z489,Z5228,Z489,Z489⟩,⟨Z1582,Z6376,Z1582,Z1582⟩,(R u121 (R u114 Z2541 114) 121),Z3649⟩,⟨⟨(R u7 Z713 7),Z5398,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6877,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,(R (R u53 Z2743 53) u61 61),Z3881⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5615,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z2072,Z7379,Z2072,Z2072⟩,(R u121 Z2955 121),(R (R Z4919 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4968,Z35,Z35⟩,⟨Z1118,(R (R Z5673 u36 36) u100 100),Z1118,Z1118⟩,⟨(R Z2162 u46 46),Z7557,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨(R u7 Z341 7),(R (R Z5112 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u75 Z1387 75),Z6056,(R u75 Z1387 75),(R u75 Z1387 75)⟩,(R (R (R u45 Z2319 45) u46 46) u61 61),Z3458⟩,⟨⟨(R u28 Z562 28),Z5263,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),Z6477,(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,Z2620,Z3737⟩,⟨⟨Z783,Z5457,Z783,Z783⟩,⟨Z1961,Z6918,Z1961,Z1961⟩,(R u63 Z2830 63),(R (R Z4763 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5014,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1149 7),Z5736,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2200,Z7723,Z2200,Z2200⟩,(R (R (R Z3120 u92 92) u122 122) u128 128)⟩,⟨⟨(R u75 (R u65 Z424 65) 75),(R (R (R (R Z5136 u20 20) u36 36) u84 84) u100 100),(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1459,Z6168,Z1459,Z1459⟩,(R u63 (R u45 Z2413 45) 63),Z3531⟩,⟨⟨(R Z620 u5 5),Z5330,(R Z620 u5 5),(R Z620 u5 5)⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,Z2656,Z3823⟩,⟨⟨Z864,(R (R Z5521 u36 36) u100 100),Z864,Z864⟩,⟨(R u7 Z1992 7),Z7027,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z2890,Z4828⟩⟩,⟨⟨⟨(R Z269 u5 5),(R (R Z5062 u20 20) u84 84),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨(R (R Z1233 u84 84) u87 87),Z5800,(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨(R u75 Z2235 75),Z7839,(R u75 Z2235 75),(R u75 Z2235 75)⟩,(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩,⟨⟨Z477,Z5198,Z477,Z477⟩,⟨(R u62 Z1515 62),(R Z6304 u80 80),(R u62 Z1515 62),(R u62 Z1515 62)⟩,Z2481,Z3606⟩,⟨⟨(R Z678 u46 46),(R (R Z5361 u36 36) u100 100),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1803,Z6688,Z1803,Z1803⟩,(R u114 Z2694 114),Z3862⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5588 u36 36) u100 100),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z2030,(R Z7081 u80 80),Z2030,Z2030⟩,(R Z2928 u128 128),Z4871⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5086 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u28 Z1300 28),Z5988,(R u28 Z1300 28),(R u28 Z1300 28)⟩,Z2274,Z3372⟩,⟨⟨(R u75 Z522 75),Z5236,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R (R Z1603 u87 87) u127 127),Z6400,(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,(R u114 Z2589 114),Z3675⟩,⟨⟨(R u7 Z725 7),Z5410,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),Z6883,(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,(R u62 (R u53 Z2774 53) 62),Z3885⟩,⟨⟨Z1076,Z5623,Z1076,Z1076⟩,⟨(R Z2079 u100 100),(R Z7435 u80 80),(R Z2079 u100 100),(R Z2079 u100 100)⟩,(R u121 Z2959 121),(R (R Z4925 u36 36) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4939,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1088,Z5645,Z1088,Z1088⟩,⟨(R u57 (R u45 Z2089 45) 57),(R Z7457 u80 80),(R u57 (R u45 Z2089 45) 57),(R u57 (R u45 Z2089 45) 57)⟩,(R (R u121 Z2964 121) u122 122)⟩,⟨⟨(R u71 Z320 71),(R (R Z5092 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),Z6012,(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2284,Z3382⟩,⟨⟨(R u75 Z531 75),Z5245,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨Z1608,Z6424,Z1608,Z1608⟩,(R u114 Z2599 114),Z3696⟩,⟨⟨(R u75 (R u71 Z749 71) 75),Z5429,(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨Z1928,Z6889,Z1928,Z1928⟩,(R u62 Z2792 62),Z4748⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4977,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u94 94),(R (R Z5690 u36 36) u100 100),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2171,Z7639,Z2171,Z2171⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5118 u20 20) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1400 28),Z6080,(R u28 Z1400 28),(R u28 Z1400 28)⟩,(R u126 Z2390 126),Z3488⟩,⟨⟨(R u75 Z574 75),Z5275,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R u1 Z1675 1),Z6508,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z2632,Z3762⟩,⟨⟨(R u1 Z823 1),Z5474,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1972,(R Z6932 u80 80),Z1972,Z1972⟩,Z2857,Z4777⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u36 36),Z5024,(R (R Z163 u3 3) u36 36),(R (R Z163 u3 3) u36 36)⟩,⟨(R Z1205 u20 20),Z5756,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u75 Z2219 75),Z7732,(R u75 Z2219 75),(R u75 Z2219 75)⟩,(R u62 Z3192 62)⟩,⟨⟨Z452,(R (R Z5155 u20 20) u84 84),Z452,Z452⟩,⟨Z1484,Z6252,Z1484,Z1484⟩,(R Z2449 u109 109),Z3550⟩,⟨⟨(R (R Z647 u69 69) u109 109),Z5341,(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,⟨(R u114 Z1755 114),Z6628,(R u114 Z1755 114),(R u114 Z1755 114)⟩,Z2661,Z3831⟩,⟨⟨(R u114 Z908 114),Z5535,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨(R u71 Z2007 71),Z7036,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R Z2902 u64 64),(R (R Z4839 u36 36) u100 100)⟩⟩,⟨⟨⟨Z290,(R (R Z5071 u20 20) u84 84),Z290,Z290⟩,⟨(R u121 Z1265 121),(R Z5894 u80 80),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2246,Z7848,Z2246,Z2246⟩,Z3322⟩,⟨⟨Z482,Z5211,Z482,Z482⟩,⟨Z1553,(R Z6328 u80 80),Z1553,Z1553⟩,(R (R Z2503 u80 80) u128 128),Z3620⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5375,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R (R Z1815 u67 67) u100 100),Z6715,(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,(R u53 Z2722 53),Z3874⟩,⟨⟨Z1023,Z5598,Z1023,Z1023⟩,⟨Z2054,Z7163,Z2054,Z2054⟩,(R u57 Z2939 57),(R (R Z4908 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4947,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1102,(R (R Z5660 u36 36) u100 100),Z1102,Z1102⟩,⟨(R u121 Z2119 121),(R Z7479 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3018⟩,⟨⟨Z334,(R (R Z5099 u20 20) u84 84),Z334,Z334⟩,⟨(R u28 Z1346 28),Z6028,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2292 u100 100),Z3388⟩,⟨⟨(R u75 (R Z541 u67 67) 75),(R (R Z5251 u36 36) u100 100),(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u28 Z1618 28),Z6448,(R u28 Z1618 28),(R u28 Z1618 28)⟩,(R (R u114 Z2608 114) u122 122),Z3713⟩,⟨⟨Z771,(R (R Z5443 u36 36) u100 100),Z771,Z771⟩,⟨(R Z1950 u46 46),Z6894,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u126 (R u114 Z2815 114) 126),(R (R Z4754 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4993 u36 36) u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u7 Z1137 7),(R (R Z5705 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2183 u122 122),Z7683,(R Z2183 u122 122),(R Z2183 u122 122)⟩,(R Z3069 u127 127)⟩,⟨⟨(R u71 Z370 71),(R (R Z5125 u20 20) u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u28 Z1407 28),Z6108,(R u28 Z1407 28),(R u28 Z1407 28)⟩,(R Z2396 u109 109),Z3501⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5296,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨(R u65 Z1695 65),Z6528,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2645,Z3799⟩,⟨⟨(R u65 Z847 65),Z5510,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1976,(R Z6942 u80 80),Z1976,Z1976⟩,(R (R (R Z2875 u87 87) u117 117) u127 127),Z4794⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z5049,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z1223,Z5771,Z1223,Z1223⟩,⟨(R u75 Z2224 75),Z7792,(R u75 Z2224 75),(R u75 Z2224 75)⟩,(R u126 Z3207 126)⟩,⟨⟨Z461,(R (R Z5176 u20 20) u84 84),Z461,Z461⟩,⟨(R Z1497 u94 94),Z6272,(R Z1497 u94 94),(R Z1497 u94 94)⟩,Z2454,Z3570⟩,⟨⟨Z652,Z5350,Z652,Z652⟩,⟨(R Z1760 u100 100),Z6644,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2665,Z3839⟩,⟨⟨Z917,Z5549,Z917,Z917⟩,⟨(R u71 Z2016 71),Z7064,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2914,(R (R Z4846 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R (R (R Z5076 u20 20) u36 36) u84 84) u100 100),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u121 Z1274 121),Z5956,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,Z7852,Z2254,Z2254⟩,Z3337⟩,⟨⟨Z486,Z5222,Z486,Z486⟩,⟨(R u63 Z1566 63),(R Z6348 u80 80),(R u63 Z1566 63),(R u63 Z1566 63)⟩,Z2507,Z3644⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5383,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u45 Z1876 45),Z6747,(R u45 Z1876 45),(R u45 Z1876 45)⟩,(R u53 Z2738 53),Z3878⟩,⟨⟨(R Z1044 u5 5),Z5610,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨Z2064,(R Z7294 u80 80),Z2064,Z2064⟩,(R u57 Z2947 57),(R (R Z4912 u20 20) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4954 u36 36) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,(R (R Z5667 u36 36) u100 100),Z1108,Z1108⟩,⟨(R Z2157 u46 46),(R Z7487 u80 80),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z338 7),(R (R Z5105 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u75 Z1381 75),(R Z6044 u80 80),(R u75 Z1381 75),(R u75 Z1381 75)⟩,(R u45 Z2313 45),Z3446⟩,⟨⟨Z546,Z5258,Z546,Z546⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),Z6468,(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,Z2613,Z3722⟩,⟨⟨Z779,(R (R Z5451 u36 36) u100 100),Z779,Z779⟩,⟨Z1955,Z6898,Z1955,Z1955⟩,(R u53 Z2826 53),(R (R Z4758 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5005,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1145 7),Z5715,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2188 u122 122),Z7702,(R Z2188 u122 122),(R Z2188 u122 122)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5131 u20 20) u36 36) u84 84) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,Z6128,Z1447,Z1447⟩,(R u63 Z2407 63),Z3517⟩,⟨⟨(R u45 Z609 45),Z5324,(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1703 65),Z6580,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2651,Z3805⟩,⟨⟨(R u65 Z854 65),Z5516,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1986 7),Z6988,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z2884,Z4816⟩⟩,⟨⟨⟨Z247,(R (R Z5059 u20 20) u84 84),Z247,Z247⟩,⟨(R (R Z1230 u84 84) u87 87),Z5786,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2232,Z7827,Z2232,Z2232⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨⟨Z472,Z5194,Z472,Z472⟩,⟨(R u62 Z1509 62),Z6292,(R u62 Z1509 62),(R u62 Z1509 62)⟩,Z2472,Z3593⟩,⟨⟨Z658,(R (R Z5356 u36 36) u100 100),Z658,Z658⟩,⟨(R (R Z1789 u3 3) u36 36),Z6668,(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,(R (R Z2691 u20 20) u36 36),Z3859⟩,⟨⟨(R (R Z942 u3 3) u20 20),Z5570,(R (R Z942 u3 3) u20 20),(R (R Z942 u3 3) u20 20)⟩,⟨(R u71 Z2022 71),(R Z7073 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z2923,Z4865⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5081 u20 20) u84 84),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u121 Z1280 121),Z5976,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2269,Z3355⟩,⟨⟨Z490,Z5232,Z490,Z490⟩,⟨Z1585,Z6380,Z1585,Z1585⟩,(R u121 (R u114 Z2542 114) 121),Z3651⟩,⟨⟨(R u7 Z714 7),Z5400,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1898,Z6878,Z1898,Z1898⟩,(R (R u53 Z2744 53) u61 61),Z3882⟩,⟨⟨(R (R (R Z1073 u69 69) u87 87) u117 117),Z5618,(R (R (R Z1073 u69 69) u87 87) u117 117),(R (R (R Z1073 u69 69) u87 87) u117 117)⟩,⟨Z2076,Z7392,Z2076,Z2076⟩,(R u121 Z2956 121),Z4921⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4969,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1121,(R (R Z5675 u36 36) u100 100),Z1121,Z1121⟩,⟨Z2164,Z7562,Z2164,Z2164⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z342 7),(R (R Z5113 u20 20) u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1389 u92 92),Z6060,(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R (R (R u45 Z2320 45) u46 46) u61 61),Z3469⟩,⟨⟨(R u28 Z563 28),Z5265,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1659,Z6484,Z1659,Z1659⟩,Z2621,Z3738⟩,⟨⟨Z811,Z5459,Z811,Z811⟩,⟨Z1962,Z6919,Z1962,Z1962⟩,(R u63 Z2834 63),(R (R Z4765 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5016,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z5744,Z1182,Z1182⟩,⟨Z2206,Z7727,Z2206,Z2206⟩,(R (R Z3121 u92 92) u122 122)⟩,⟨⟨(R u75 (R u65 Z427 65) 75),(R (R Z5139 u20 20) u84 84),(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1461,(R Z6236 u80 80),Z1461,Z1461⟩,(R u63 (R u45 Z2415 45) 63),Z3534⟩,⟨⟨Z626,Z5333,Z626,Z626⟩,⟨(R (R Z1735 u36 36) u50 50),Z6596,(R (R Z1735 u36 36) u50 50),(R (R Z1735 u36 36) u50 50)⟩,Z2657,Z3826⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R (R Z5522 u36 36) u100 100),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨(R u7 Z1993 7),Z7030,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z2894,Z4829⟩⟩,⟨⟨⟨(R Z270 u5 5),(R (R Z5063 u20 20) u84 84),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1235,Z5844,Z1235,Z1235⟩,⟨Z2236,Z7843,Z2236,Z2236⟩,Z3318⟩,⟨⟨Z478,Z5201,Z478,Z478⟩,⟨(R u62 Z1516 62),(R Z6308 u80 80),(R u62 Z1516 62),(R u62 Z1516 62)⟩,Z2482,Z3610⟩,⟨⟨Z683,Z5363,Z683,Z683⟩,⟨Z1805,Z6689,Z1805,Z1805⟩,Z2697,Z3863⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5589 u36 36) u100 100),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z2044,Z7094,Z2044,Z2044⟩,(R Z2929 u128 128),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5088 u20 20) u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u28 Z1302 28),Z5996,(R u28 Z1302 28),(R u28 Z1302 28)⟩,Z2275,Z3373⟩,⟨⟨(R u75 Z523 75),Z5237,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R (R Z1604 u87 87) u127 127),Z6404,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,(R u114 Z2590 114),Z3689⟩,⟨⟨(R u75 (R u71 Z742 71) 75),Z5415,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R (R Z1922 u69 69) u109 109) u117 117),Z6885,(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z1922 u69 69) u109 109) u117 117)⟩,(R u62 (R u53 Z2780 53) 62),Z3886⟩,⟨⟨Z1077,Z5633,Z1077,Z1077⟩,⟨(R Z2081 u100 100),(R Z7440 u80 80),(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u121 Z2960 121),Z4927⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33408 ok33408)
