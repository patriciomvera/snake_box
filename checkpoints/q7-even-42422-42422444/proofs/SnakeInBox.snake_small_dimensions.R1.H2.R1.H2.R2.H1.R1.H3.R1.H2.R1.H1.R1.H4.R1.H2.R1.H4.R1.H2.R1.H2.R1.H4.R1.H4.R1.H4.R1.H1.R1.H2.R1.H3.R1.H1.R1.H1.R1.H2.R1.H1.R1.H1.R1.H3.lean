import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s17349 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 7896161326730020814902) (lf 286731) (lf 286731)) (node (lf 11745452199) (lf 7010438364923710062604) (lf 11745452199) (lf 11745452199)) (lf 57731273252903) (lf 819747494782369816)) (node (node (lf 2214731785) (lf 123159664394326) (lf 2214731785) (lf 2214731785)) (node (lf 69823216705591) (lf 999883786651680794) (lf 69823216705591) (lf 69823216705591)) (lf 958565) (lf 123151745499160)) (node (node (lf 33537319477269) (lf 116555346821204) (lf 33537319477269) (lf 33537319477269)) (node (lf 7449731143) (lf 8191327239711350259754) (lf 7449731143) (lf 7449731143)) (lf 3326251) (lf 9150620974244193681436)) (node (node (lf 127005338443943) (lf 1035953267077333092) (lf 127005338443943) (lf 127005338443943)) (lf 16711950553) (lf 3441009) (lf 11543756844))) (node (node (node (lf 11074084997) (lf 1116992771199942710) (lf 11074084997) (lf 11074084997)) (node (lf 1080961229026328744) (lf 7969687075554907602964) (lf 1080961229026328744) (lf 1080961229026328744)) (lf 66527500738601) (lf 94566456066072)) (node (node (lf 46731190542357) (lf 131956428636256) (lf 46731190542357) (lf 46731190542357)) (node (lf 1613893) (lf 8781505950983259668512) (lf 1613893) (lf 1613893)) (lf 1007707) (lf 9150341751067296202780)) (node (node (lf 10805829783) (lf 1117009263874359380) (lf 10805829783) (lf 10805829783)) (node (lf 1843345) (lf 7969903271426765963326) (lf 1843345) (lf 1843345)) (lf 3350935) (lf 1116985074618155048)) (node (node (lf 3288670217) (lf 720652914447876108) (lf 3288670217) (lf 3288670217)) (lf 6241820701) (lf 3416479) (lf 9150611975841031946284))) (node (node (node (lf 79790579942186610048679940) (lf 1026937269984591930) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228309031) (lf 8191102048734865047574) (lf 4228309031) (lf 4228309031)) (lf 7315497005) (lf 116553870163992)) (node (node (lf 47832447000599) (lf 16644030584) (lf 47832447000599) (lf 47832447000599)) (node (lf 12027736546106338197510) (lf 7010528451209908797478) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 1720444884831944766) (lf 10469720092)) (node (node (lf 2886000675) (lf 9150621006130030886998) (lf 2886000675) (lf 2886000675)) (lf 119311307415701) (lf 3424599) (lf 9150548923247225389096)) (node (node (lf 11678351531) (lf 7010429355525432049672) (lf 11678351531) (lf 11678351531)) (lf 123160269340878) (lf 12080701492) (lf 12080463924))) (node (node (node (lf 918828892453732493) (lf 125358016593996) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 34638710399019) (lf 720660609754202138) (lf 34638710399019) (lf 34638710399019)) (lf 131957436039342) (lf 1032216)) (node (node (lf 1677893641) (lf 1026932872340865100) (lf 1677893641) (lf 1677893641)) (node (lf 118760544960648) (lf 909818391173873702) (lf 118760544960648) (lf 118760544960648)) (lf 3293455) (lf 8265096193911231774748)) (node (node (lf 99517413531813) (lf 136347898544218) (lf 99517413531813) (lf 99517413531813)) (lf 53332287348821) (lf 3424613) (lf 8412535047308448284716)) (node (node (lf 8707709976289488486564) (lf 747672311913824264) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 7181492323) (lf 117656804606038) (lf 1080963973643714614)))) (node (node (node (node (lf 1335429) (lf 9150539923744552026166) (lf 1335429) (lf 1335429)) (node (lf 16040583343) (lf 7969714092754625363980) (lf 16040583343) (lf 16040583343)) (lf 16040911015) (lf 1116985074618007576)) (node (node (lf 10805715081) (lf 131955757547606) (lf 10805715081) (lf 10805715081)) (node (lf 12819284126) (lf 7969741125347505913888) (lf 12819284126) (lf 12819284126)) (lf 2040023) (lf 1026943867054456856)) (node (node (lf 88521223348365) (lf 1008922871877861460) (lf 88521223348365) (lf 88521223348365)) (node (lf 1827023) (lf 855780693203468336) (lf 1827023) (lf 1827023)) (lf 3178801) (lf 1116978477951549468)) (node (node (lf 8486322021408760414342) (lf 9150666049822886068324) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 104576584825608357357961242) (lf 3391859) (lf 918828889097732140))) (node (node (node (lf 11074183301) (lf 14362001466) (lf 11074183301) (lf 11074183301)) (node (lf 3959857203) (lf 7231979442191768993812) (lf 3959857203) (lf 3959857203)) (lf 109412288176133265261609002) (lf 12214255640)) (node (node (lf 99516339626131) (lf 15301689444) (lf 99516339626131) (lf 99516339626131)) (node (lf 15369543875) (lf 972865487422292000) (lf 15369543875) (lf 15369543875)) (lf 892989) (lf 9150359765465805717532)) (node (node (lf 14966579351) (lf 1117009264277127252) (lf 14966579351) (lf 14966579351)) (node (lf 6107603027) (lf 999903577860980798) (lf 6107603027) (lf 6107603027)) (lf 3227975) (lf 11275026472)) (node (node (lf 92919941079177) (lf 720658412006014998) (lf 92919941079177) (lf 92919941079177)) (lf 15101304989) (lf 3539325) (lf 1116987273641803820))) (node (node (node (lf 11342520453) (lf 136347495645242) (lf 11342520453) (lf 11342520453)) (node (lf 104465886920854) (lf 8781505945485701529622) (lf 104465886920854) (lf 104465886920854)) (lf 15906676941) (lf 136347495383064)) (node (node (lf 100615985488019) (lf 8486457149184428113996) (lf 100615985488019) (lf 100615985488019)) (node (lf 15503777987) (lf 7969786164642314584102) (lf 15503777987) (lf 15503777987)) (lf 141303889133792) (lf 10469851164)) (node (node (lf 11476983971) (lf 9150666042126304673878) (lf 11476983971) (lf 11476983971)) (lf 120960574849172) (lf 3440987) (lf 8855464068462118993960)) (node (node (lf 26941055131685) (lf 8191029983444245594120) (lf 26941055131685) (lf 26941055131685)) (lf 1843297) (lf 1035927978913873974) (lf 918833286070501428))) (node (node (node (lf 1302673) (lf 136353133035596) (lf 1302673) (lf 1302673)) (node (lf 94905178124558541550665754) (lf 747682207518474266) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1657386792662171752) (lf 1008922871206674456)) (node (node (lf 5972893705) (lf 9150621000632472748108) (lf 5972893705) (lf 5972893705)) (node (lf 113263389532354) (lf 8781650069469870669862) (lf 113263389532354) (lf 113263389532354)) (lf 3440925) (lf 8855392004271011168284)) (node (node (lf 125906229469349) (lf 1035951066711900256) (lf 125906229469349) (lf 125906229469349)) (lf 53332287348761) (lf 3408231) (lf 11543199788)) (node (node (lf 3288719403) (lf 7969786148149640167432) (lf 3288719403) (lf 3288719403)) (lf 107598678076773038304280644) (lf 774704900767711256) (lf 117659958689846)))) (node (node (node (node (lf 1597603) (lf 8855446061760190873654) (lf 1597603) (lf 1597603)) (node (lf 62125695672337) (lf 7305766414088694906892) (lf 62125695672337) (lf 62125695672337)) (lf 62129454243941) (lf 11543085080)) (node (node (lf 1543675923) (lf 15301640282) (lf 1543675923) (lf 1543675923)) (node (lf 1597507) (lf 7969759139746015428640) (lf 1597507) (lf 1597507)) (lf 1761463) (lf 123153758814232)) (node (node (lf 1302559) (lf 1026937270387376212) (lf 1302559) (lf 1302559)) (node (lf 1695949) (lf 1071953475720249392) (lf 1695949) (lf 1695949)) (lf 3359035) (lf 8855211866882985787432)) (node (node (lf 2751782949) (lf 9150666050922397696102) (lf 2751782949) (lf 2751782949)) (lf 6510321755) (lf 3424633) (lf 8412670155297269645356))) (node (node (node (lf 73735) (lf 868410) (lf 73735) (lf 73735)) (node (lf 93091568025196665124454420) (lf 8781505944386189901844) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 7315742821) (lf 1008906378532012056)) (node (node (lf 117108525670533) (lf 15435907174) (lf 117108525670533) (lf 117108525670533)) (node (lf 15369609413) (lf 6494001601647080685604) (lf 15369609413) (lf 15369609413)) (lf 2105565) (lf 7822239228152575868956)) (node (node (lf 53328528744465) (lf 8412724221582542372950) (lf 53328528744465) (lf 53328528744465)) (node (lf 46734814781461) (lf 999907975907491910) (lf 46734814781461) (lf 46734814781461)) (lf 3293515) (lf 11275157544)) (node (node (lf 92919873962120) (lf 999895882152001584) (lf 92919873962120) (lf 92919873962120)) (lf 1826911) (lf 3441023) (lf 12080070708))) (node (node (node (lf 352267) (lf 126452293746746) (lf 352267) (lf 352267)) (node (lf 3691323417) (lf 8781650060673777647638) (lf 3691323417) (lf 3691323417)) (lf 1957999) (lf 14362001432)) (node (node (lf 963870386419851398) (lf 954875279644983372) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 13356277897) (lf 7969849215037097885734) (lf 13356277897) (lf 13356277897)) (lf 3482023) (lf 918820091930968092)) (node (node (lf 55528894341157) (lf 123152416637018) (lf 55528894341157) (lf 55528894341157)) (lf 52232775720983) (lf 3318163) (lf 1116985074618548264)) (node (node (lf 24741897609229) (lf 738665112659066888) (lf 24741897609229) (lf 24741897609229)) (lf 1585320401457315872) (lf 14362402902) (lf 963869282344288308))) (node (node (node (lf 1433735) (lf 123159530176596) (lf 1433735) (lf 1433735)) (node (lf 4094124061) (lf 8191210137324945391642) (lf 4094124061) (lf 4094124061)) (lf 1153054011731837104) (lf 116556688949272)) (node (node (lf 86871888846994) (lf 9150666036628746534988) (lf 86871888846994) (lf 86871888846994)) (node (lf 15906480331) (lf 8781442906086034505770) (lf 15906480331) (lf 15906480331)) (lf 3195173) (lf 1008892084881145884)) (node (node (lf 56627600613411) (lf 1080987063388291168) (lf 56627600613411) (lf 56627600613411)) (lf 66526426865689) (lf 3391851) (lf 116559775957036)) (node (node (lf 3154468903) (lf 855758702970912776) (lf 3154468903) (lf 3154468903)) (lf 15839568068) (lf 954848888546885656) (lf 126456051843126)))) (node (node (node (node (lf 2483101701) (lf 9150611981338590085174) (lf 2483101701) (lf 2483101701)) (node (lf 132503030849705) (lf 8191327223218675843084) (lf 132503030849705) (lf 132503030849705)) (lf 62129454243881) (lf 1008900880973791256)) (node (node (lf 10403094675) (lf 16643981402) (lf 10403094675) (lf 10403094675)) (node (lf 13356277955) (lf 7305766425083811184672) (lf 13356277955) (lf 13356277955)) (lf 1693419988130267224) (lf 136347495776280)) (node (node (lf 2080595991) (lf 8855473099850629562452) (lf 2080595991) (lf 2080595991)) (node (lf 1974477) (lf 7453376422963449479230) (lf 1974477) (lf 1974477)) (lf 3522875) (lf 100066832859176)) (node (node (lf 7046766631) (lf 131949851967594) (lf 7046766631) (lf 7046766631)) (lf 6510321749) (lf 3187075) (lf 8412679162496524402732))) (node (node (node (lf 1122439) (lf 1035940071326974010) (lf 1122439) (lf 1122439)) (node (lf 12148048020) (lf 8191075027137100775446) (lf 12148048020) (lf 12148048020)) (lf 7584194637) (lf 1080963973643681816)) (node (node (lf 954848892909928580) (lf 16107044970) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 792723701350400036) (lf 125908377247941) (lf 125908377247941)) (lf 1810621) (lf 85770363158556)) (node (node (lf 123156108132508) (lf 1008923972731666518) (lf 123156108132508) (lf 123156108132508)) (node (lf 102762974708232082422267924) (lf 999917871512141912) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3473749) (lf 8855355982071061905448)) (node (node (lf 58827831877675) (lf 1071978764957499486) (lf 58827831877675) (lf 58827831877675)) (lf 69825364451415) (lf 1105944) (lf 12080332852))) (node (node (node (lf 112711552966797) (lf 116561923440716) (lf 112711552966797) (lf 112711552966797)) (node (lf 8120606761) (lf 7231844337501482516506) (lf 8120606761) (lf 8120606761)) (lf 69826438324327) (lf 15435874328)) (node (node (lf 1677910025) (lf 8486511192379956658252) (lf 1677910025) (lf 1677910025)) (node (lf 1777861) (lf 882796793409601574) (lf 1777861) (lf 1777861)) (lf 3211529) (lf 918820093004709916)) (node (node (lf 125905424130211) (lf 126450951569498) (lf 125905424130211) (lf 125905424130211)) (lf 12617996333166656897046) (lf 3490145) (lf 98967589650476)) (node (node (lf 90673421238057828838834188) (lf 7305658325498614562824) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 15101272225) (lf 1106026) (lf 98964502954036))) (node (node (node (lf 1695919) (lf 131955623329876) (lf 1695919) (lf 1695919)) (node (lf 12685058221) (lf 8191246166121964421146) (lf 12685058221) (lf 12685058221)) (lf 811059) (lf 1035945568885194776)) (node (node (lf 18143888236565) (lf 8855401042256591503444) (lf 18143888236565) (lf 18143888236565)) (node (lf 5302214727) (lf 855777394668585002) (lf 5302214727) (lf 5302214727)) (lf 3309863) (lf 9150593952646429409308)) (node (node (lf 88859811120685952419553286) (lf 1080987064327864416) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 15101272279) (lf 3309935) (lf 126455380754476)) (node (node (lf 11879702699) (lf 8191327221019652587528) (lf 11879702699) (lf 11879702699)) (lf 129757741613220) (lf 1035913683047514136) (lf 12214845494))))) (node (node (node (node (node (lf 548875) (lf 954863182601158710) (lf 548875) (lf 548875)) (node (lf 16040452267) (lf 7010456379322219577356) (lf 16040452267) (lf 16040452267)) (lf 61029808136231) (lf 11274616856)) (node (node (lf 3288604689) (lf 125358687682646) (lf 3288604689) (lf 3288604689)) (node (lf 69823216705583) (lf 6272640670563140157472) (lf 69823216705583) (lf 69823216705583)) (lf 958549) (lf 125351037190168)) (node (node (lf 85837127663781805736280084) (lf 1117009263874228308) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 7449862223) (lf 972870984980430890) (lf 7449862223) (lf 7449862223)) (lf 3375405) (lf 1035913684658733084)) (node (node (lf 127005875314855) (lf 1080989262411546724) (lf 127005875314855) (lf 127005875314855)) (lf 1117015867454570708) (lf 3457393) (lf 7822338316140471222316))) (node (node (node (lf 10000375941) (lf 9150666024534118629430) (lf 10000375941) (lf 10000375941)) (node (lf 1080961229026328720) (lf 7010483405318030360596) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 66528037642281) (lf 98959939239960)) (node (node (lf 46732801155093) (lf 136354475212896) (lf 46732801155093) (lf 46732801155093)) (node (lf 55531042086981) (lf 7969885240535582031904) (lf 55531042086981) (lf 55531042086981)) (lf 1007675) (lf 94568469331996)) (node (node (lf 14966595743) (lf 116556689129556) (lf 14966595743) (lf 14966595743)) (node (lf 1974417) (lf 8191327250706466537534) (lf 1974417) (lf 1974417)) (lf 3547567) (lf 112161460944936)) (node (node (lf 7046832169) (lf 855760902866583564) (lf 7046832169) (lf 7046832169)) (lf 6241755165) (lf 3441021) (lf 1035922479409578028))) (node (node (node (lf 9739988966106397196292) (lf 116555346772026) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228309015) (lf 7969849206241004863510) (lf 4228309015) (lf 4228309015)) (lf 16175177957) (lf 117653516009496)) (node (node (lf 84022336846697872777953286) (lf 954875277229064268) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12027736550504384708614) (lf 7969759143044550311974) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 17249018097) (lf 123155772080156)) (node (node (lf 3422904355) (lf 1035945570495938646) (lf 3422904355) (lf 3422904355)) (lf 120960776315076) (lf 3490135) (lf 963862687690440744)) (node (node (lf 11544125602) (lf 5903633718300100444168) (lf 11544125602) (lf 11544125602)) (lf 123160269340830) (lf 12214255623) (lf 131953475846196))) (node (node (node (lf 918828892453707908) (lf 126457528238156) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 34638576115755) (lf 7010510430214329516058) (lf 34638576115755) (lf 34638576115755)) (lf 1080995317645164718) (lf 1026932871938015256)) (node (node (lf 5972893717) (lf 8855464088253328293964) (lf 5972893717) (lf 5972893717)) (node (lf 58829979623499) (lf 8191327237512327004198) (lf 58829979623499) (lf 58829979623499)) (lf 3326223) (lf 8412670146501176623132)) (node (node (lf 95119098552453) (lf 8855464099248444571744) (lf 95119098552453) (lf 95119098552453)) (lf 66526426882133) (lf 3457381) (lf 819749697295401004)) (node (node (lf 8707655931444491223180) (lf 8781397851398063046664) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1876069) (lf 1035945571099918422) (lf 100064014319670)))) (node (node (node (node (lf 1597573) (lf 9150548930943806783542) (lf 1597573) (lf 1597573)) (node (lf 1450033) (lf 7010510422517748121612) (lf 1450033) (lf 1450033)) (lf 131407143297191) (lf 810742494416699416)) (node (node (lf 11879456905) (lf 136353804124246) (lf 11879456905) (lf 11879456905)) (node (lf 12819218590) (lf 8191102054232423186464) (lf 12819218590) (lf 12819218590)) (lf 2039991) (lf 1035951066443415576)) (node (node (lf 6936696433977169445004) (lf 8855446078252865290324) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1958095) (lf 8781505959779352690736) (lf 1958095) (lf 1958095)) (lf 3424565) (lf 6715389554328785485864)) (node (node (lf 8486322024707362447494) (lf 1080989263351119972) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 104576584816600607743361050) (lf 3252619) (lf 8855355984270085161004))) (node (node (node (lf 13221666949) (lf 15033172026) (lf 13221666949) (lf 13221666949)) (node (lf 3959873587) (lf 7969849205141493235732) (lf 3959873587) (lf 3959873587)) (lf 109412288167125515646877738) (lf 918834384642424856)) (node (node (lf 117108525670547) (lf 131956697071716) (lf 117108525670547) (lf 117108525670547)) (node (lf 117111747289283) (lf 999887085186564128) (lf 117111747289283) (lf 117111747289283)) (lf 761917) (lf 98966515908636)) (node (node (lf 14966841503) (lf 1026938369496268886) (lf 14966841503) (lf 14966841503)) (node (lf 6107619411) (lf 8781650082664010203198) (lf 6107619411) (lf 6107619411)) (lf 3293511) (lf 123156577386536)) (node (node (lf 97318121808009) (lf 855771897982861344) (lf 97318121808009) (lf 97318121808009)) (lf 14832804045) (lf 3359103) (lf 9150666019036560490540))) (node (node (node (lf 11342585993) (lf 1080989262411497530) (lf 11342585993) (lf 11342585993)) (node (lf 3691421737) (lf 891795196571336726) (lf 3691421737) (lf 3691421737)) (lf 15906676909) (lf 8456192024)) (node (node (lf 819742003734659206) (lf 954875278302806092) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15503909063) (lf 792724800862027814) (lf 15503909063) (lf 15503909063)) (lf 3318163) (lf 136349911810076)) (node (node (lf 93469629776035) (lf 1117010363788755030) (lf 93469629776035) (lf 93469629776035)) (lf 990910679573102740) (lf 3473755) (lf 9150611973642008690728)) (node (node (lf 33538393350187) (lf 7010483398720960593928) (lf 33538393350187) (lf 33538393350187)) (lf 53332690051161) (lf 1105978) (lf 8265060178308352278580))) (node (node (node (lf 1433745) (lf 13691240524) (lf 1433745) (lf 1433745)) (node (lf 1548349) (lf 765696606027989018) (lf 1548349) (lf 1548349)) (lf 13577312605488510992432) (lf 1035944469373550616)) (node (node (lf 1269787) (lf 1035940072937799756) (lf 1269787) (lf 1269787)) (node (lf 13826097355) (lf 1071947978162110502) (lf 13826097355) (lf 13826097355)) (lf 3490077) (lf 9150539909450900865052)) (node (node (lf 125906229502117) (lf 8855473106447699329120) (lf 125906229502117) (lf 125906229502117)) (lf 66526426882073) (lf 3424615) (lf 1116987273641410604)) (node (node (lf 3288719399) (lf 792708308187611144) (lf 3288719399) (lf 3288719399)) (lf 107598678076773038304280612) (lf 819740897712504856) (lf 12214550582)))) (node (node (node (node (lf 873787397950718084) (lf 9150593966940080570422) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 62125695639569) (lf 7969849200743446724620) (lf 62125695639569) (lf 62125695639569)) (lf 66527500755045) (lf 954857684640038936)) (node (node (lf 1812111379) (lf 15435874394) (lf 1812111379) (lf 1812111379)) (node (lf 4765294659) (lf 8191120068630932701216) (lf 4765294659) (lf 4765294659)) (lf 136354878636214) (lf 1117018059967332376)) (node (node (lf 2214846491) (lf 8855464092651374805076) (lf 2214846491) (lf 2214846491)) (node (lf 1843407) (lf 8191237178713918963774) (lf 1843407) (lf 1843407)) (lf 3391803) (lf 98967321215016)) (node (node (lf 3288670247) (lf 1080990362862747750) (lf 3288670247) (lf 3288670247)) (lf 6241869909) (lf 3449251) (lf 954857686116761644))) (node (node (node (lf 188423) (lf 16107044922) (lf 188423) (lf 188423)) (node (lf 103915996881045) (lf 972858890352525332) (lf 103915996881045) (lf 103915996881045)) (lf 7315742797) (lf 1026920777309929496)) (node (node (lf 117110136348821) (lf 131956831289446) (lf 117110136348821) (lf 117110136348821)) (node (lf 15369674949) (lf 7010510435711887654948) (lf 15369674949) (lf 15369674949)) (lf 2105533) (lf 8264961085922410414108)) (node (node (lf 10625756950164884619280) (lf 8486511197877514797142) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933972254741) (lf 8781650087062056714310) (lf 48933972254741) (lf 48933972254741)) (lf 3375445) (lf 131952670539816)) (node (node (lf 96768366002312) (lf 999903578733396030) (lf 96768366002312) (lf 96768366002312)) (lf 53332690034775) (lf 3473791) (lf 112162266251316))) (node (node (node (lf 614411) (lf 136347495776314) (lf 614411) (lf 614411)) (node (lf 8120623145) (lf 1071939182069088278) (lf 8120623145) (lf 8120623145)) (lf 62129856929895) (lf 737304)) (node (node (lf 18143619768341) (lf 963882477557563468) (lf 18143619768341) (lf 18143619768341)) (node (lf 1777863) (lf 8191210143922015158310) (lf 1777863) (lf 1777863)) (lf 3514795) (lf 8265060165114212745244)) (node (node (lf 88253503491431971867082756) (lf 1117015860944044122) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 48934106488855) (lf 3375457) (lf 92367433318440)) (node (node (lf 33538124898317) (lf 6272640657369000624136) (lf 33538124898317) (lf 33538124898317)) (lf 1585320401323098144) (lf 15033491552) (lf 8265105214304626065460))) (node (node (node (lf 1695879) (lf 125358553464916) (lf 1695879) (lf 1695879)) (node (lf 4094074925) (lf 855768598575562778) (lf 4094074925) (lf 4094074925)) (lf 1007715) (lf 117653784674328)) (node (node (lf 10604478619) (lf 1117004866230616140) (lf 10604478619) (lf 10604478619)) (node (lf 130305886871693) (lf 7305766430581369323562) (lf 130305886871693) (lf 130305886871693)) (lf 3211559) (lf 8412724189696705167388)) (node (node (lf 56628540153895) (lf 1117015860944126048) (lf 56628540153895) (lf 56628540153895)) (lf 66526963769369) (lf 3441003) (lf 117659287601196)) (node (node (lf 4228243499) (lf 8781505937789120135176) (lf 4228243499) (lf 4228243499)) (lf 15839568036) (lf 963856087935844376) (lf 12214681654)))) (node (node (node (node (lf 4630683653) (lf 9150620988537844842550) (lf 4630683653) (lf 4630683653)) (node (lf 132503030833321) (lf 5903633724897170210836) (lf 132503030833321) (lf 132503030833321)) (lf 66527500754985) (lf 1026915279751708696)) (node (node (lf 10403111059) (lf 125359358771296) (lf 10403111059) (lf 10403111059)) (node (lf 13624713411) (lf 7969849211738563002400) (lf 13624713411) (lf 13624713411)) (lf 17181909208) (lf 1117024657037197336)) (node (node (lf 4228112411) (lf 9150621005030519259220) (lf 4228112411) (lf 4228112411)) (node (lf 1679505) (lf 7969885257028256448574) (lf 1679505) (lf 1679505)) (lf 3244351) (lf 7822239234749645635624)) (node (node (lf 3288670245) (lf 136347898544234) (lf 3288670245) (lf 3288670245)) (lf 6510321741) (lf 3219847) (lf 9150593961442522431532))) (node (node (node (lf 1237127) (lf 112158642372666) (lf 1237127) (lf 1237127)) (node (lf 103366241058964) (lf 6125057705276382412822) (lf 103366241058964) (lf 103366241058964)) (lf 7584194605) (lf 1116992771199516696)) (node (node (lf 954862087519248530) (lf 16643981418) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 8412670172895966150788) (lf 7969849213937586257956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140753327849660) (lf 112160655638556)) (node (node (lf 123156108132496) (lf 8486529212276024311894) (lf 123156108132496) (lf 123156108132496)) (node (lf 102762974726246480931749908) (lf 8781650096957661364312) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3490133) (lf 8265096200508301541416)) (node (node (lf 90067113590792198824411146) (lf 7010393326728413020168) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 69825364451407) (lf 196619) (lf 123157382692916))) (node (node (node (lf 774704907479523460) (lf 117661435084876) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 8120606745) (lf 7305631313796454940698) (lf 8120606745) (lf 8120606745)) (lf 110620845065368920025317422) (lf 868376)) (node (node (lf 5972893719) (lf 1008918473831350348) (lf 5972893719) (lf 5972893719)) (node (lf 1613961) (lf 7969885243834116915238) (lf 1613961) (lf 1613961)) (lf 3162383) (lf 8855355975473992138780)) (node (node (lf 99517413499043) (lf 126452293746778) (lf 99517413499043) (lf 99517413499043)) (lf 122610110881943) (lf 3514795) (lf 7527082324569524437036)) (node (node (lf 90673421238059478307602444) (lf 7453232278088559411208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 141302345441441) (lf 16644104312) (lf 1008905281033994292))) (node (node (node (lf 927837191354318982) (lf 136353669906516) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12685058205) (lf 891797395594592282) (lf 12685058205) (lf 12685058205)) (lf 679987) (lf 1080981565829988376)) (node (node (lf 18143888236557) (lf 9150548947436481200212) (lf 18143888236557) (lf 18143888236557)) (node (lf 6375989323) (lf 8781505956480817807402) (lf 6375989323) (lf 6375989323)) (lf 3326247) (lf 1008892086894460956)) (node (node (lf 100616656707747) (lf 1117015861346893920) (lf 100616656707747) (lf 100616656707747)) (lf 16711885015) (lf 3342703) (lf 11543593004)) (node (node (lf 11879702695) (lf 1071931485487693832) (lf 11879702695) (lf 11879702695)) (lf 1892455) (lf 85769020735512) (lf 7822338321638029361206))))) (node (node (node (node (node (lf 548899) (lf 8265096208204882935862) (lf 548899) (lf 548899)) (node (lf 12819226791) (lf 7969687071156861091852) (lf 12819226791) (lf 12819226791)) (lf 13208364209916567371846) (lf 954855485616750616)) (node (node (lf 9731940489) (lf 126458199326806) (lf 9731940489) (lf 9731940489)) (node (lf 11732412989545260630046) (lf 7010510433512864399392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 958517) (lf 136347495645208)) (node (node (lf 85837127663780156267462668) (lf 8412724220483030745172) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1695947) (lf 8781650071668893925418) (lf 1695947) (lf 1695947)) (lf 3440941) (lf 1116978477548781596)) (node (node (lf 6715398561535624495238) (lf 1117018059967381604) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 52232909905995) (lf 3482023) (lf 8412634126500250615852))) (node (node (node (lf 11074117765) (lf 13690830906) (lf 11074117765) (lf 11074117765)) (node (lf 1080961229026295952) (lf 7969714097152671875092) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 61030076604459) (lf 12080021528)) (node (node (lf 46732801187861) (lf 15033417824) (lf 46732801187861) (lf 46732801187861)) (node (lf 13758931139) (lf 891800694129475616) (lf 13758931139) (lf 13758931139)) (lf 1007709) (lf 8412490002516081475612)) (node (node (lf 10671579287) (lf 9150666041026793046100) (lf 10671579287) (lf 10671579287)) (node (lf 1080987069697327248) (lf 972881980096708670) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3162439) (lf 116559507521576)) (node (node (lf 7046766601) (lf 855760903269236748) (lf 7046766601) (lf 7046766601)) (lf 15101305045) (lf 3473789) (lf 9150620983040286703660))) (node (node (node (lf 9740061023700435124228) (lf 1117009263874179130) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 3691307031) (lf 8191210135125922136086) (lf 3691307031) (lf 3691307031)) (lf 16175177933) (lf 123151745237016)) (node (node (lf 84023517438318590189256710) (lf 8265096220299510841420) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 98531217821735768159698950) (lf 765703203097755686) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 17249018081) (lf 125354795368476)) (node (node (lf 11208532131) (lf 1117010363385987158) (lf 11208532131) (lf 11208532131)) (lf 120960776315028) (lf 3359067) (lf 1008898683964227624)) (node (node (lf 11678343330) (lf 7010438362724686807048) (lf 11678343330) (lf 11678343330)) (lf 123160269275294) (lf 12214919222) (lf 136351522422836))) (node (node (node (lf 81605370723245044590002182) (lf 13691076684) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638576050203) (lf 7969741122048971030554) (lf 34638576050203) (lf 34638576050203)) (lf 131407076245678) (lf 1117004865827602456)) (node (node (lf 2214797321) (lf 9150611993433217990732) (lf 2214797321) (lf 2214797321)) (node (lf 99740291179273090748661770) (lf 972868785957175334) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3195157) (lf 8486457122796149047324)) (node (node (lf 125905692598437) (lf 9150612004428334268512) (lf 125905692598437) (lf 125905692598437)) (lf 48934106603545) (lf 3506533) (lf 8855256905078282829868)) (node (node (lf 8707709974640019669132) (lf 765686710423339016) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 57731139264581) (lf 1035951068658057312) (lf 112162400469046)))) (node (node (node (node (lf 1335443) (lf 1008906378532306998) (lf 1335443) (lf 1335443)) (node (lf 26941055115281) (lf 7010555458514021908492) (lf 26941055115281) (lf 26941055115281)) (lf 15503777959) (lf 819749693805658136)) (node (node (lf 1187977) (lf 14362329174) (lf 1187977) (lf 1187977)) (node (lf 105015575691422) (lf 747685506053357600) (lf 105015575691422) (lf 105015575691422)) (lf 1892567) (lf 1080987063388209176)) (node (node (lf 8117288054694580748428) (lf 9150593983432754987092) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16040714443) (lf 7969876242132420296752) (lf 16040714443) (lf 16040714443)) (lf 3522869) (lf 94569274638376)) (node (node (lf 8486322024707295297670) (lf 1117018060370149476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 104576584825607806998102042) (lf 3375481) (lf 9150503889449974857772))) (node (node (node (lf 13221798021) (lf 15301640250) (lf 13221798021) (lf 13221798021)) (node (lf 1482805) (lf 8191210134026410508308) (lf 1482805) (lf 1482805)) (lf 1941613) (lf 954863182198259736)) (node (node (lf 117110136283283) (lf 136354743648356) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840311491) (lf 8781650066171335786528) (lf 125907840311491) (lf 125907840311491)) (lf 14020074998952721350716) (lf 100066027552796)) (node (node (lf 1318945) (lf 1035945568885227606) (lf 1318945) (lf 1318945)) (node (lf 1744981) (lf 1071961172301643838) (lf 1744981) (lf 1744981)) (lf 3342663) (lf 125355600674856)) (node (node (lf 96768366002340) (lf 855771898385514528) (lf 96768366002340) (lf 96768366002340)) (lf 14832803997) (lf 3383707) (lf 1116987274044571692))) (node (node (node (lf 756683911430455428) (lf 1117018059967332410) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3691421721) (lf 8191327228716233981974) (lf 3691421721) (lf 3691421721)) (lf 15906480301) (lf 13690830872)) (node (node (lf 963857191810515078) (lf 8855392030659290234956) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 8486466157489704943750) (lf 7231979452087373643814) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 3350935) (lf 10470015004)) (node (node (lf 1351717) (lf 1026943867054456922) (lf 1351717) (lf 1351717)) (lf 1761367) (lf 3490139) (lf 8855473075661373751336)) (node (node (lf 26941055131661) (lf 7969714090555602108424) (lf 26941055131661) (lf 26941055131661)) (lf 1585320401457348696) (lf 13691314252) (lf 8855355988668131672116))) (node (node (node (lf 1695889) (lf 117661971955796) (lf 1695889) (lf 1695889)) (node (lf 4094124085) (lf 8191147086930162090010) (lf 4094124085) (lf 4094124085)) (lf 1657386792527921200) (lf 1080980466318344216)) (node (node (lf 50031738724379) (lf 1080976068272013388) (lf 50031738724379) (lf 50031738724379)) (node (lf 1679437) (lf 7010555475006696325162) (lf 1679437) (lf 1679437)) (lf 3522845) (lf 954848891365916700)) (node (node (lf 125906229436549) (lf 9150621011627589025888) (lf 125906229436549) (lf 125906229436549)) (lf 66526963769429) (lf 3457383) (lf 94566456180780)) (node (node (lf 4228259887) (lf 7969849198544423469064) (lf 4228259887) (lf 4228259887)) (lf 107598678076771388835266596) (lf 85765799510040) (lf 123157516910646)))) (node (node (node (node (lf 872488965) (lf 1026920777712959542) (lf 872488965) (lf 872488965)) (node (lf 11215841098488869093392) (lf 855760901994168332) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 57731273498665) (lf 963864884028997656)) (node (node (lf 1812127763) (lf 868442) (lf 1812127763) (lf 1812127763)) (node (lf 5033730115) (lf 765699904562872352) (lf 5033730115) (lf 5033730115)) (lf 2039929) (lf 125352782102552)) (node (node (lf 4228128799) (lf 9150611997831264501844) (lf 4228128799) (lf 4228128799)) (node (lf 1974479) (lf 882809987549134910) (lf 1974479) (lf 1974479)) (lf 3440955) (lf 7822230227550390878248)) (node (node (lf 57727649128487) (lf 1117019159881777254) (lf 57727649128487) (lf 57727649128487)) (lf 6241869901) (lf 3473785) (lf 9150539918246993887276))) (node (node (node (lf 319495) (lf 16643981370) (lf 319495) (lf 319495)) (node (lf 12617949348) (lf 7010483406417541988374) (lf 12617949348) (lf 12617949348)) (lf 7315742765) (lf 1035927976698888216)) (node (node (lf 117110136283269) (lf 136354877866086) (lf 117110136283269) (lf 117110136283269)) (node (lf 14295801989) (lf 747687705076613156) (lf 14295801989) (lf 14295801989)) (lf 1941725) (lf 10469457948)) (node (node (lf 123705863954589) (lf 8855446079352376918102) (lf 123705863954589) (lf 123705863954589)) (node (lf 102762974726248130400632900) (lf 1071965570348154950) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3391829) (lf 136350717116456)) (node (node (lf 96768365985928) (lf 1071961172771455038) (lf 96768365985928) (lf 96768365985928)) (lf 69825498701915) (lf 3506559) (lf 116560312827956))) (node (node (node (lf 42334217805837) (lf 1117024657037197370) (lf 42334217805837) (lf 42334217805837)) (node (lf 8120623129) (lf 6125039693076896153626) (lf 8120623129) (lf 8120623129)) (lf 69826572574827) (lf 15033171992)) (node (node (lf 1677910037) (lf 1008918473160212556) (lf 1677910037) (lf 1677910037)) (node (lf 1630345) (lf 855775195645329446) (lf 1630345) (lf 1630345)) (lf 3383707) (lf 8412634117704157593628)) (node (node (lf 95119098552483) (lf 1117018059967332442) (lf 95119098552483) (lf 95119098552483)) (lf 52232641372183) (lf 3408225) (lf 9150666016837537234984)) (node (node (lf 33538393350181) (lf 6494001586253917896712) (lf 33538393350181) (lf 33538393350181)) (lf 123710025179297) (lf 15301927012) (lf 963869284760207412))) (node (node (node (lf 1433759) (lf 126458065109076) (lf 1433759) (lf 1433759)) (node (lf 4094074909) (lf 8191237158922709663770) (lf 4094074909) (lf 4094074909)) (lf 1007699) (lf 1008923970718318616)) (node (node (lf 10470252690) (lf 963886874530332756) (lf 10470252690) (lf 10470252690)) (node (lf 13758931085) (lf 7969849217236121141290) (lf 13758931085) (lf 13758931085)) (lf 3227943) (lf 8486511165991677591580)) (node (node (lf 88858040197222780681601030) (lf 123153758896224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 123709622509781) (lf 3457387) (lf 123156845821996)) (node (node (lf 4228243495) (lf 8781541966586139164680) (lf 4228243495) (lf 4228243495)) (lf 15369535652) (lf 1008892084880637976) (lf 131953610063926)))) (node (node (node (node (lf 9463472261) (lf 1035927978309894198) (lf 9463472261) (lf 9463472261)) (node (lf 132503030800529) (lf 7010438369321756573716) (lf 132503030800529) (lf 132503030800529)) (lf 66528037642341) (lf 1080958476085461016)) (node (node (lf 1220629) (lf 126458870415456) (lf 1220629) (lf 1220629)) (node (lf 13624729795) (lf 8191210140623480274976) (lf 13624729795) (lf 13624729795)) (lf 1040507) (lf 136347898544152)) (node (node (lf 6375596059) (lf 1035944470984310868) (lf 6375596059) (lf 6375596059)) (node (lf 16175079629) (lf 8191246185913173721150) (lf 16175079629) (lf 16175079629)) (lf 3277119) (lf 819747498272145448)) (node (node (lf 2751766537) (lf 1117024657439916144) (lf 2751766537) (lf 2751766537)) (lf 6510321693) (lf 3375485) (lf 1026915280154820652))) (node (node (node (lf 1368199) (lf 116554273030202) (lf 1368199) (lf 1368199)) (node (lf 1499191) (lf 7010501420816051503126) (lf 1499191) (lf 1499191)) (lf 7315693645) (lf 100064014286872)) (node (node (lf 954862087049461892) (lf 136355548954736) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1630279) (lf 8191210142822503530532) (lf 1630279) (lf 1630279)) (lf 1720444884832075870) (lf 116558702215196)) (node (node (lf 123156108116112) (lf 1026938369899003990) (lf 123156108116112) (lf 123156108116112)) (node (lf 102762974726248130400518164) (lf 1071975465952804952) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 3359063) (lf 9150539916047970631720)) (node (node (lf 90068884478223274941366282) (lf 5534689829625983565832) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 105784551419033653416149022) (lf 11275395112) (lf 125356405981236))) (node (node (node (lf 918820095555379332) (lf 13690945612) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 8120508441) (lf 7969714100451206758426) (lf 8120508441) (lf 8120508441)) (lf 131957436235982) (lf 16107044888)) (node (node (lf 18143619751945) (lf 9150593979034708475980) (lf 18143619751945) (lf 18143619751945)) (node (lf 14564237449) (lf 8191246172719034187814) (lf 14564237449) (lf 14564237449)) (lf 3211535) (lf 9150503880653881835548)) (node (node (lf 125905692565667) (lf 136347495776346) (lf 125905692565667) (lf 125905692565667)) (lf 999917878962077846) (lf 3375461) (lf 8855247897879028072492)) (node (node (lf 97318390292645) (lf 7969741112153366380552) (lf 97318390292645) (lf 97318390292645)) (lf 6913040483) (lf 1106046) (lf 12214288438))) (node (node (node (lf 1140957193) (lf 14228111444) (lf 1140957193) (lf 1140957193)) (node (lf 12684992669) (lf 8191327230915257237530) (lf 12684992669) (lf 12684992669)) (lf 13651140117477859147826) (lf 1117010363385823256)) (node (node (lf 15944730714125) (lf 963886876946251860) (lf 15944730714125) (lf 15944730714125)) (node (lf 7449731147) (lf 7969885246033140170794) (lf 7449731147) (lf 7449731147)) (lf 3195179) (lf 1026906484061798428)) (node (node (lf 127004935774371) (lf 8855473108646722584676) (lf 127004935774371) (lf 127004935774371)) (lf 15101272277) (lf 3375473) (lf 131952938975276)) (node (node (lf 12819243183) (lf 7010429357724455305228) (lf 12819243183) (lf 12819243183)) (lf 61029942616135) (lf 1116978477548142616) (lf 8265060179407863906358))))) (node (node (node (node (node (lf 1204357) (lf 8412670160794827784246) (lf 1204357) (lf 1204357)) (node (lf 16040452263) (lf 7010483400919983849484) (lf 16040452263) (lf 16040452263)) (lf 13208364209916567371814) (lf 1008898681950502936)) (node (node (lf 1187981) (lf 14362165334) (lf 1187981) (lf 1187981)) (node (lf 12819284142) (lf 7305658338692754096160) (lf 12819284142) (lf 12819284142)) (lf 2040039) (lf 8456454168)) (node (node (lf 85837127663781805736230924) (lf 8486511196778003169364) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1695943) (lf 7969849220534656024624) (lf 1695943) (lf 1695943)) (lf 3457325) (lf 9150666010240467468316)) (node (node (lf 8486285992611741450374) (lf 125352782151780) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 104576584825608357357961290) (lf 3359091) (lf 8486421102795223040044))) (node (node (node (lf 13221601413) (lf 14227767354) (lf 13221601413) (lf 13221601413)) (node (lf 1080961228892078224) (lf 7010528441314304147476) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 109412288176133265261609034) (lf 963869282075574296)) (node (node (lf 83417800140907063963435012) (lf 126459138850916) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 14295802051) (lf 8191327234213792120864) (lf 14295802051) (lf 14295802051)) (lf 893021) (lf 774704904928591900)) (node (node (lf 12819095707) (lf 1080980467258097748) (lf 12819095707) (lf 12819095707)) (node (lf 5839167571) (lf 8781623061066245931070) (lf 5839167571) (lf 5839167571)) (lf 3211591) (lf 117659019165736)) (node (node (lf 97318121824421) (lf 882782501033508876) (lf 97318121824421) (lf 97318121824421)) (lf 15101305037) (lf 3506557) (lf 1080958476085968940))) (node (node (node (lf 9740061028098481635332) (lf 123151745499194) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 12282290327) (lf 855766399552307222) (lf 12282290327) (lf 12282290327)) (lf 16175177901) (lf 125351036928024)) (node (node (lf 84023517546404981246148614) (lf 8412670172889455689804) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14430036163) (lf 7010555472807673069606) (lf 14430036163) (lf 14430036163)) (lf 17248952545) (lf 126454307012636)) (node (node (lf 11476967587) (lf 117656200757334) (lf 11476967587) (lf 11476967587)) (lf 118761551593620) (lf 3391835) (lf 8486529186987256873000)) (node (node (lf 1417261) (lf 7969669054559328321544) (lf 1417261) (lf 1417261)) (lf 1008928926440472734) (lf 12214255627) (lf 12080627764))) (node (node (node (lf 1187975) (lf 131955086458956) (lf 1187975) (lf 1187975)) (node (lf 94905178124558541550665770) (lf 8191102050933888303130) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 1974385) (lf 963886874261880856)) (node (node (lf 5972959257) (lf 1035940071595622476) (lf 5972959257) (lf 5972959257)) (node (lf 113263389532354) (lf 999890383721447462) (lf 113263389532354) (lf 113263389532354)) (lf 3162391) (lf 954848890023739420)) (node (node (lf 99517145063557) (lf 1026943868799320160) (lf 99517145063557) (lf 99517145063557)) (lf 66526963769431) (lf 3359079) (lf 819749698637578284)) (node (node (lf 8707709976289488437388) (lf 7010555456314998652936) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 57731139018789) (lf 756690501989793816) (lf 116560447045686)))) (node (node (node (node (lf 1597587) (lf 1008906379203444790) (lf 1597587) (lf 1597587)) (node (lf 62125695672361) (lf 7231979437793722482700) (lf 62125695672361) (lf 62125695672361)) (lf 130857387475110) (lf 94561892663320)) (node (node (lf 1450129) (lf 15033172058) (lf 1450129) (lf 1450129)) (node (lf 105015575691422) (lf 7305676353091263610912) (lf 105015575691422) (lf 105015575691422)) (lf 1892535) (lf 1117015860944044056)) (node (node (lf 8117414157133615939724) (lf 1008922873220038740) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 16040714439) (lf 8191327243009885143088) (lf 16040714439) (lf 16040714439)) (lf 3277113) (lf 7527046293573482151976)) (node (node (lf 1384489) (lf 1117019159479009382) (lf 1384489) (lf 1384489)) (lf 1810525) (lf 3408249) (lf 8265096202707324796972))) (node (node (node (lf 7231862348606289805445) (lf 15435874362) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4094074917) (lf 855765300040679444) (lf 4094074917) (lf 4094074917)) (lf 7584194667) (lf 963870381587218456)) (node (node (lf 99516339626117) (lf 15301853284) (lf 99516339626117) (lf 99516339626117)) (node (lf 14295867589) (lf 1071944679627227168) (lf 14295867589) (lf 14295867589)) (lf 2105581) (lf 7527091322972686172188)) (node (node (lf 53328528777241) (lf 1117010363385856086) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933972369477) (lf 8191327255104513048646) (lf 48933972369477) (lf 48933972369477)) (lf 3195211) (lf 126455112319016)) (node (node (lf 792726454291169416) (lf 855777395541000234) (lf 792726454291169416) (lf 792726454291169416)) (lf 14832738461) (lf 3408255) (lf 100067638165556))) (node (node (node (lf 221195) (lf 1117019159478976570) (lf 221195) (lf 221195)) (node (lf 8120623157) (lf 972859989864153110) (lf 8120623157) (lf 8120623157)) (lf 1080994217999302828) (lf 14227767320)) (node (node (lf 963870385950048390) (lf 9150539935839179931724) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1630405) (lf 7305766428382346068006) (lf 1630405) (lf 1630405)) (lf 3449251) (lf 7822338307344378200092)) (node (node (lf 55528357437477) (lf 1035951066443415642) (lf 55528357437477) (lf 55528357437477)) (lf 52232775721031) (lf 3244383) (lf 9150620980841263448104)) (node (node (lf 33538124898341) (lf 6125057697579801018376) (lf 33538124898341) (lf 33538124898341)) (lf 12986944728738600517664) (lf 14228185172) (lf 9150539922645040398388))) (node (node (node (lf 1302663) (lf 14227816532) (lf 1302663) (lf 1302663)) (node (lf 4094124077) (lf 7969849208440028119066) (lf 4094124077) (lf 4094124077)) (lf 16175194289) (lf 1117009263874179096)) (node (node (lf 87421711769747) (lf 1117004865827848268) (lf 87421711769747) (lf 87421711769747)) (node (lf 42336231399437) (lf 792726999885283370) (lf 42336231399437) (lf 42336231399437)) (lf 3178785) (lf 8265105201110486532124)) (node (node (lf 8412526040113556504708) (lf 1035951068054077536) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 53332287332377) (lf 3359083) (lf 112161729380396)) (node (node (lf 7449485359) (lf 8191210127429340741640) (lf 7449485359) (lf 7449485359)) (lf 107598678076773038304034852) (lf 10469212184) (lf 125356540198966)))) (node (node (node (node (lf 1409359877) (lf 8855464076158700388406) (lf 1409359877) (lf 1409359877)) (node (lf 97318524526761) (lf 8781505939988143390732) (lf 97318524526761) (lf 97318524526761)) (lf 66528037642343) (lf 94564040146968)) (node (node (lf 10134659219) (lf 16107044954) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 7231979448788838760480) (lf 5033746499) (lf 5033746499)) (lf 8121032793) (lf 1117019159478976536)) (node (node (lf 6375612447) (lf 1035944469642133588) (lf 6375612447) (lf 6375612447)) (node (lf 1843405) (lf 8781532989073698357310) (lf 1843405) (lf 1843405)) (lf 3506491) (lf 819747495050919976)) (node (node (lf 2751782921) (lf 1117024657037197418) (lf 2751782921) (lf 2751782921)) (lf 6241869853) (lf 3506553) (lf 963864884297777196))) (node (node (node (lf 581639) (lf 1032250) (lf 581639) (lf 581639)) (node (lf 12617949332) (lf 7969714098252183502870) (lf 12617949332) (lf 12617949332)) (lf 7584194661) (lf 100062672109592)) (node (node (lf 810733704834072708) (lf 15436071014) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 15369543813) (lf 7010555471708161441828) (lf 15369543813) (lf 15369543813)) (lf 1941693) (lf 1116978477548388380)) (node (node (lf 88521290514576) (lf 9150593984532266614870) (lf 88521290514576) (lf 88521290514576)) (node (lf 102762974726248130400632852) (lf 8191327257303536304202) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3424597) (lf 11275321384)) (node (node (lf 1400875) (lf 118755511042136) (lf 1400875) (lf 1400875)) (lf 69825498701911) (lf 196615) (lf 117659824472116))) (node (node (node (lf 95118293049477) (lf 136347898544186) (lf 95118293049477) (lf 95118293049477)) (node (lf 3557105689) (lf 7010483408616565243930) (lf 3557105689) (lf 3557105689)) (lf 69826572574823) (lf 15301640216)) (node (node (lf 2214797335) (lf 1117004865827717196) (lf 2214797335) (lf 2214797335)) (node (lf 14564253833) (lf 8781505954281794551846) (lf 14564253833) (lf 14564253833)) (lf 3178761) (lf 8486421093999130017820)) (node (node (lf 99517145063587) (lf 125352782102618) (lf 99517145063587) (lf 99517145063587)) (lf 12617996333166656897094) (lf 3440993) (lf 1116985075021316136)) (node (node (lf 90673421238059478307651620) (lf 7010510420318724866056) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 15101321377) (lf 15436144742) (lf 1008905279020679220))) (node (node (node (lf 1695903) (lf 14227947604) (lf 1695903) (lf 1695903)) (node (lf 4094009373) (lf 7969885237237047148570) (lf 4094009373) (lf 4094009373)) (lf 811091) (lf 1026938369496236056)) (node (node (lf 10604470418) (lf 8265105231896812109908) (lf 10604470418) (lf 10604470418)) (node (lf 8707854107422429315212) (lf 8191210146121038413866) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 3260711) (lf 8855446047466539712540)) (node (node (lf 88859811084653856798556166) (lf 9150666047623862812768) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14564384981) (lf 3285391) (lf 125355869110316)) (node (node (lf 7449600047) (lf 909801898499457032) (lf 7449600047) (lf 7449600047)) (lf 129757741613220) (lf 1026906483658555416) (lf 136351656640566)))) (node (node (node (node (lf 10000343173) (lf 1080963973644107830) (lf 10000343173) (lf 10000343173)) (node (lf 797232803100295312) (lf 7010456383720266088468) (lf 797232803100295312) (lf 797232803100295312)) (lf 62129454227497) (lf 1116987273641295896)) (node (node (lf 29139004497941) (lf 15033253984) (lf 29139004497941) (lf 29139004497941)) (node (lf 111063963566275) (lf 855771897110446112) (lf 111063963566275) (lf 111063963566275)) (lf 1007723) (lf 92369446043676)) (node (node (lf 6375858207) (lf 1080980466318524500) (lf 6375858207) (lf 6375858207)) (node (lf 1974497) (lf 891817186803892286) (lf 1974497) (lf 1974497)) (lf 3309887) (lf 11274764328)) (node (node (lf 7046766629) (lf 720652914045222924) (lf 7046766629) (lf 7046766629)) (lf 6241820749) (lf 3391869) (lf 8855464070661142249516))) (node (node (node (lf 1630343) (lf 1008922871206674490) (lf 1630343) (lf 1630343)) (node (lf 4228309043) (lf 7969741119849947774998) (lf 4228309043) (lf 4228309043)) (lf 7315693613) (lf 475160)) (node (node (lf 954862087519248516) (lf 16107159664) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 12027664488512300269574) (lf 855774096133701668) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 1720444884832075838) (lf 117658213859356)) (node (node (lf 1335331) (lf 1026938371241181270) (lf 1335331) (lf 1335331)) (node (lf 121510599237781) (lf 1071978764487688286) (lf 121510599237781) (lf 121510599237781)) (lf 3408215) (lf 8265105207707556298792)) (node (node (lf 95669055742114) (lf 5903624711100845686792) (lf 95669055742114) (lf 95669055742114)) (lf 123710025162911) (lf 11543830572) (lf 126455917625396))) (node (node (node (lf 918828891648401540) (lf 123158993305676) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1405189058061467672) (lf 8191075029336124031002) (lf 1405189058061467672) (lf 1405189058061467672)) (lf 131957436235950) (lf 16643981336)) (node (node (lf 2214797333) (lf 1008918475173527628) (lf 2214797333) (lf 2214797333)) (node (lf 1777801) (lf 891803992664358950) (lf 1777801) (lf 1777801)) (lf 3244303) (lf 918820094346887196)) (node (node (lf 125906229436579) (lf 8456585306) (lf 125906229436579) (lf 125906229436579)) (lf 1777753) (lf 3391845) (lf 100067101294636)) (node (node (lf 6936768500368374268044) (lf 8191102041038283653128) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 7181475939) (lf 1035944471588290644) (lf 1026920777309962294))) (node (node (node (lf 2214731789) (lf 14362034262) (lf 2214731789) (lf 2214731789)) (node (lf 1564735) (lf 972862188887408666) (lf 1564735) (lf 1564735)) (lf 991349) (lf 117656200593432)) (node (node (lf 18143888187405) (lf 1008922871206723668) (lf 18143888187405) (lf 18143888187405)) (node (lf 6375989319) (lf 891806191687614506) (lf 6375989319) (lf 6375989319)) (lf 3260715) (lf 9150611967044938924060)) (node (node (lf 100617059377319) (lf 9150621013826612281444) (lf 100617059377319) (lf 100617059377319)) (lf 16711885013) (lf 3408241) (lf 136350985551916)) (node (node (lf 16040468655) (lf 7969660049559096819724) (lf 16040468655) (lf 16040468655)) (lf 61029942616103) (lf 85770362912792) (lf 8486421108292781178934))))))
set_option maxRecDepth 524288 in
private def p17349 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16b40614bb196f20cd250fc47f0932163c283852308e60faa501ca1f01fe280a4fec0f901f627f2504c0fd14112ebe24e843508b22eb629185af097d2eae21a81b90b1614441334ba98aaa0f3a1eac3d5078d2e9e0fa811f09bd27ae5d389eb032e2b2a5d3c1a3032606844f04ba5886e2e522d5c5ab0b1913be1d4837509dd2e8e1ef82e4974311ac26885948817102c0c64b9f884a0b125cec5590b3d2e6e18083fd0581089e13d82368443089c0358220973306e422a8afa972f2d1c25e4b6589560d845b24a3f848628fa5cac3dd07d52e4e1938361066d2e462038b8f8ace15722d8c3270b612e361e78b8b8ab216d22d8c36109820cdc29b85b097130e9425d40bf874a0d0a05dc0bf000e02ea5c3c455097d2e162ad85729707130c25d4b81810e017a5bcc53b0b3d2dde29a850707d211dc19a4b6d85720d225adc37d06852d6615c83f68a2b14dc28a44eb89d6167a5a6c3b70aaa0f325a2c2b316b516b629b83368b5315bc2c545a782d208d22d2cb790931168e059823a8b4316442b944ef81660d12000c0350a5614a426584df000205da018c297058213bc018417583da13840ba828481e3049404d80f08b3b09ec11a459b8252032a2ccc00716dd164e1d584ba8b0b08d405f457d86ee2daa144c293057d078e010828883bf078c25b81de8af7003411b816e810b01045a480848af3130c24d40898112007c5b745778b3e15641e644ff8922033227cc0c509f20b0212fc49704bd04ce27f81330509137601a84dc812712745bb40178126005a183c03f060d13ce0f884f28857128c5a64045893a15f2018c031008901060188040808f00c40234429893e10aa213c49f08510fb624f8426870f12841c342e589020fb20dec05103790b0e01b82c2858300dc16042c580a60b9215fc037057d05e601b82c482ef00d40bb40c5806a05e2019c0330189031e01980c684631214118433989060ce219ec48306790cee241833a866f120c19b44bd893a12f2133c4a304cd0e262508388864312841904269894609a219ac483066912fe24e84be87d312041f443eb89020faa2b5c03b0b3115862c9856a8a83164c2a0455b8b261582291c5a10b39146629185188a1b148c28644ed8a4613b22acc55b0ab115362ad854c8a77156c29d44eb8ab613aa2bac5850ae915b62c2856c8ac716142b1456f8b5a15ba2b3c5ad0acd1486290857a8aa315442bc450f8aee143a278c59b09e112b62d484ac8b3f169c256459d8b3e12b22c5c59d095914262d284ac8187168c2564095806a1422042c0950066030a00ec085003a2dba260c49d09810a2601c8288830b00f40c2418d807a06320c4c03d0311061e01e8186831700f40c540cb8076032a068c03b01a1033e01d80ce819b00ec066451f807a2d1227ac12100762db2086c03b0242032a085c10d0972042a26dc24102350b3601f82cc82eb154428f411b83ea00d408d84db02ea13d42c5851a8f2f0edc3cb4589801e0aea297c4130fdd14b60108b588a3b004415d4307811e0c1c03d44ef89de135a284c1f102e913962cd852e80bb009c02e4025804a018a18dc31b00f5080e10181c489bb14240bb447d8b42162423e44db84ca0a12099c5770a39019603284db026507760a381dc814f1484296404389ba019200bc0170062020407c804309ca029a0eec1dd03852dfe034821e8b0700f42c141bb80a206ea5bec1fb043d144e2d0851296f7052410081c496f312b42c785a10b3d134e269853a8b0707ec2c145478b42151a2c8c5930b21138627080648a87150c2ad85b48a6b168429a44c1876e13025a6c22b050209a22d5c5ad0b562d8a272c4e50b361362271c08509c5013601c808d009914462d685108b0f11f42568b4d0b0d2dde2608b75895a2d342d54b71968e1572279c051006a05045b881bd09e613f62cd84fc96e7009c02f44e3803a016a266c52d00ca133427144df89be0192294c58b0a5113e627c85510a552dc60a081768b33007c02644e78b32139a061c11901852dbe01c804c851701a41454525828e0712277c5990a49136e26d84ee96db025c0654b4989ce166426b44cb899613e22b8c5a10ae1142627c8065099613820bac14102e9085610a80650a12136e2cc84da851f01a4035828e8b0705140c244d189a2160a145c06b051515f625f84d596921262267c5ab0b621354267857d0ad611ac0c98406851302240264287851201d41434b6b855e2da61d5834289a7134c2cb4b67873a04bc1e7410381da040a095c12b051601e41e34b65879e120c19385570a6e0cda5b1c49d098113a627485378b2614da28bc54d0ab6145a2a2c5ad0a8914f62d6853c8a17164c2854b6186d203041ac4b5f893a12f423485ab0b5a15f25aec3cd0b22164c2ab4b5b87e212d41a14b598072022c0d5804c96af131424d43ef89020fbc5aac4ad0ac2164c2d1413d812e02e209cc13d00d204e21c0c38109350f0e0b483f887830f0c03b83c085cf0c141734b5382da057c0094b51875e09f425d4b4f875e12ea5a6c5ad0b392d2e10181c08abf163c283c5a10abd0eee25685070b0a16921d3c3a709750e3625083bb071a0bf425e438b89420e54171838a86430e441c4431386260c8403d4b498b1a2d1e2d685aa968b0524100818c96870e4425083b306560e1a5a0c72706ce1caa24cc47f0931) (q (ReplayFast.packedGroup 6 0x1e263c488ed08821e9a62ac12f178d1e2621c843b0f111e7662a843b086e1e7262ac983087e1e9a37ec2730ef50fe622183f88d4f1bf421f86a6870f0cac1c3492b876a24aa629c4c306fe126a628c1fb08e1313e627839507222372627c9530736235a626c8990722228a625c2730efd31261dc83b5126d1f2e3e583950fad311e127825b0c5131162af84988d871b041c886c28b4b11fc2d24c43877224c2620c25904b6180a447c397073a223a61ecc3d114505660ac83f28d4b10c421a86a4984310c46104c3f84aa1eba61ec39d0d9530ee61d86dd07361be261dc3a3073a237261ccc3710be0e8c3614c3787360e7435d480390060e444024b5d96ba126261ac43f0a4530ce1948c31864e24ba608cc110d55305e13a8c16982b0e8460a4c2f887e1dea4a8c39307322542616c3930732223a615c459097930a61948bb0984f0a8c5bb4c2584e6309246ac393073e0e6446a4c2582a22ffa611c25b0c21308621a8776860b0c141754c1f88f608c219ec33d0ac930761db84bc98370e643594c1980ea04da5d8c4831761305e13986a2982b0e643614c0998121f1a5b0c44100aa2d82609c5090aea304a607c431181d304e1f0845907d9304613b875891c3238421f843d0f1123863ce844111c1303e21a84330f091b86256805509da041a0ecc3bb03b11b4e438839d0d791b3e3698c0f0d9e0e6c3704c0f873a0e8c46246d3873e0e641d086d298171b446054c0d8dd60e8c4674c0b90b20e8c35e4bf390f62fcc3da4c07980e08c2604c4590f7d301e23d833a867b14ec19e4c05849e1fe2601c7af04a61c4a5bccb79067930061db8bc697ff127c1ef843117fb2d541f54bd9893e0f7c2188bd897f7096c32a4bf997160f325c9cb930d8924ae1db892a97ef15cc2ad8bd297eb096c3274bf3849e1f9a5f8c25b0cb92fbe12787ea97db096c32d4beb84b6195a5f4c25b0ca52e4622a84688307060c2074b6d96da2e425f3c191080d2f9629d856497c7105c24c4be185620fc25efc4eb020d2f761ee8411086e2eaa5edc16507f12f4622b84bc923f247c22b891692d7115422c896a9233115422c891891eb0ed41db88f4979f0ca45e84933877224ca052c0a5014617ba5dec973076a25725dcc4531239011622a8044974f15d42d984be8f9f11fc24187ce974b115c25f4ba3893a16925cecb8507d52e5e2c78498972704bc32b4b918f6209c4355466786ce199a5b6c26d04ea1ad25b0c48304ea02945de49bf849e1fca029c2fd00a5010e0f480428af7025c2bd45c988221722266c2ff09990f5601a8ba6824710c44df410384e2040a06ec12307a9005e06e8016969f0e945ad4b3382420332598c43117452ba62178bce95bb10445d2440b840e102a262c39917250e06262838094df028c5db4a1b86ee0d0a504c415029e10fc5ca4a0583f6062a4efc1450311160e0d3858285870a4c16149c981b2011a4e1c2710d7d1b461c986d0937f0a8c5d149bd937a26fc21c843711c126fe4de8983087a23b24dec42f086610c447146d187420e7c36840fd81fa29ba07cc0f9141229722f2c3a50689178e04582248bbf246c15188e889ab007c09e4103872e040a040c4d50979010607280810081084613c821088bf05140c6445d88ba01e422f45c987ba2e9422b8b908aa30d941b4836b121913360278037069e047426682888a6310f41f4452187260ca419a41bd973a0f4a07cc0ff01f228120cac3ad068905e6200819503d6020c0008179000600140de450188ae1012269c4d3093113f61c98bb888b7163c29a833c878b0f7c21883ea87570eac5b642c588860fc2039c327066901be162806f090e126c261845b0bad01be039806f078913ce06d89c289c3035c4de4463938603544df440381ca038406c8a1a858b13842dc837f00de01cc1bd83c708c60d7c01f803d0072122c24382c5080611bc0d985bd02e61712162c06f00e60f1c01d8039058913862dc806f00e60dec1e3837f06be00ec01c845b0916121c162c5c90bca177c2f189c9064e04b41624463807a00ec01c89df01b2290222dc07300e200fc01e83fb08c6100c5738add07fa2ba2201c40316620ffc59944038802100c59f43d1972e154a162c3d1041b08345b0421384f62d3a108c16b0469083629e8552837b07ac26e40bd817a02dc0bbc3ad0685050603b806d0275014e162845b0aa214c2021c0370806014c2128141008613740bb84f309f60844290845a808708340de850109fa1484021821308b50836107820d09c2116a5ecc5090aea0fb22a5c5750a952f5e30680550bd52f561bf8b6a97a70f7c1f4433188ee0cc417245b1873216c25e8c391076a0e1a5e7c45307c20fb215bc2a9056e004a2c4c0070b11009e0138062979b082c2354ab384862aca299c533179714f41ac4bc98732120c1158281140510a6219842895a729141228ad29393030451c80e513912f1e5ce83ce978b110c25d4bc385c62d0a5e0c3a506ea0d12270c55109c12efe50a81d1157d2ef625684ed020928360e881c914192eee1ef83ea97730ca419b4bb7864e0d9419b442987be06e41718428976b14242688468975714242b183e894af06e41f085a880630be401845a98b52109a501c4a304de2eaa4fec9fd140503f651580fd142527f64fe8a2301fa281a501ca0314ad2ece26983368b5b) (ReplayFast.packedGroup 6 0xdc43c742858b9209040dd426389720d12130c56d0b6506ee5d28b7115b905c628f81ac828709c4291413387c2115424f847f04a6133c2e98b8718ce047c0dd846b0afe16042b8856115d2109c202840703e60d3c0b8813303720a14131851a826707cc08f814308fa0e1417c852304c204ca17cc34f05f60f2c1de854f04c714a417c41bb88aa0f840c984070ac2160462e414384c6050c099c1330375174e1f08455174212640c988d48a2f0f7c2b18575182e0faa1c4c51707110a5e251812f04e206f2029c29707fa014a144c2ff05110be617c8297057d02162dc824d0b8901f624585da806301f4018401580fa0054042406f8ba6176c03784890bc21772671c39b0a45338612d85c099270e6c1e645e1876e0ed42f04a41848609045204bb39766126260bcbd3029a06dc0f04c158a6a01ca608c279046d0fb621883ec97a710c464946d3982a1b4a5accc1718212d262258bda966710c45e949c988922d620aec44b02b905d604b8b32822b04540ba40c7848a065c0638b49139130d62408c3499bf0f345c58b6299bb0dac24c4cdb84f233660b08234994b0fc40ac82b689d30e5c19480a1066e13a40814c6b97620a841f845ab8b56126262dc3b516c501b6035806d08c1312603a807708c1257e2488c288f97251c4ba83b312bd1f263e487ca987f316c3dd4c29994a31ac61f4953872630a20aec15d07e523d662488f512a533066188cc0996f0edc2bb490f921e321e38c8bcf84aa180a487c25d190d14862908bce83af06e40eb48dd888210d443248cf91ba24341cd88ce91bb0e641cf88dc91bf32dc487839f11bd335e3b883990ee907060fc81c099a701e46694cd583f206fa092c12501992dfe03a8b7e843f0a2c0fe821e99a701b410f4ccf828e070a620c1250136032a019c09100651f3e24287ce96a709ec5a94205840a061a618cc410c4a0974389420984121192481cccf0f5913fe27f82488d131a246188902999b09bc41b4b53999a2d4a668c56f084d33266648718999f266c0dc8856999b02a411b4ccb8152004a2d1c27b0b453326140871e998f081c0c3492f906a0a043fb48f5876e24ba33ac8f50ce933163f984590fe1302660487c09987214c22c884e996f0e641cd88d091ff32e465b40ab875a004c05583448d031984460825b0f8d19d647b83b911fd19ce3398681077219d2343c687076619fa660c7c50e6a095c32f41cb8fee072c39a49eb904e0a043f349d593d606940d1819913a932fe3f282811049042e09d810a98bf317c4154cbd8bb616f420d85d698071ee41dc87b684b309646014cb999720d8c65c83710ca132ee1b5866c997321b41b5864e996f21ec44583650cbd311e6238c3e8dfb1bf43e04cb58d0a0e5433243ed87be0fb2611cc230eb132ce3d9825b0c9932c6165837905c12fd65fa87b4851b07f414649bf937e1f02657c7f504aa1972647c329191d2e8622a8ba10931113e22784ba98f731ec2c545438a8612f25bacb75174924c64988393072a233a498c903073e235a344c329065623ea0e4c41108a607222a5c68906d624c21c5c54b071532ae1b38caa995b2fac3de4cab86e619da406c393101932a664b88f706d619a2303c3710c0d329e1b586908a87150c1ac4c3f987e18925f4cbe90f712f2e5e5858c994b31ac3e2455f8862157a651c377068932860ab81670025301660287c6993f0a8c19e8122993b10fc21887a899371fbc64cc2550cad2ffe3f682550ca92fbe5f787b897771fcc0e7c2550cb5072e128865e839310fc24081cb0a46162c5ff857f0ade11ac0e48c928397072c2bf85070ae22eec0e78c9297ef2fdc649455f8932157c5dd4c9786e20d8c33a4b9d8a0e14d45dd8b9d066d31e62a0835892f30944395496b92d631e44bc4c958762024a5c6cb8d16c52e7604e814d047507560a6823483970f7c23581cb03aa2e74649479d8f3a10bc21a84310f3d0f461e883ce8f2f0ed43cb4673876a0edc3394c5f876a317a5d3cba719270f7c2134c91893e2d545e9431b84a21892188c3110635309619d8be517a5303e2408c2491c3303c4704c8f864e21fa646c3270a65322e395825d0ca93226129875e8e471c8c12e864c990f094c314420d841a0f32642c20f0e49320e1b8865481a7034c1e74c81841e1ca263fc16907e931f629b8549066d31ee2a283888a93027411b45218a9214dc2904c7988a625ba63bc5230b5e12f246ac5950ada101a462c44307e51e4e46a88c28f071e0c22084330f251e0e46584350f05230e462839b0722230a462c8c5072a23fa625cc4b0f8931d61cc839312a5096612c824f0e3131ce1c889028fb30c6426447d587c2114c21347d18fa21f641d987d48fa30edc1da87d08f930e6c1c887c898e331c412682570e3131c6314824b0c0531be1b383730ca131b6250849f12b92256250849f112931ae62387f7049a197a634c7ed049a1952633c455097931961d68a1a8f131e242198435085e1e2a480c901086a10bc3d548ef91de10cc21a878c91df1ea422088ee98c710d4217876497f30edc1b38bf9097931866308433086a1dba630c77b0882219262fc3b710fd317622b841708d1316e451824f0fd9316615982c497c311245f04c5788920ae41f84081876e0d9c0404c29894230a2480c99708761ea2476c399072224023d3c3b716cd))) (q (q (ReplayFast.packedGroup 6 0x11f22cdc3610b35136e26d868a86b7097421082530c6505261ad8148813f027c05186bc8e9b1a8c13786b48e9709dc138876a85fb120c5bc429585fa0a52004c009001a02e23a4c06b1831050e25181428e8f11545e946f9837219aa361c0c308e60fa2275c2a31849040e13884eb02050f461da83d08d2323d44bd44db8332136a345c4db032e06444e846878022070a222c36d0b490e9e22284c7074d19ce2638b8885970a8c29841838596060a2a8c3a1014216b20bac5510ce60dc41b988f6828f051c0ba46738aa224dc2a8836f11f519a649683b7129d199e333868f0cde0d8433e46678cce325c334466786da199a279c99f13422f7a26ec4dd09e5076613b844100aa0e8c0ec466b885e1f52133c1b904560a0413782668bbf123c5ff459b864e0a8c1cf833483e707cc1d0839d121914be63a8c73121914ae47a84bc852310ec22983e1052114a63148661050218fa292c1ff08de088a14ac295173d146e1b3836d10d9087610e808d0369143e32687b304b621a2270c4e10a1e1d620f5c447043607aa28bc89b06da21ca287c4e104de1ec2281c7ef050220b227fc75f0ed20a043c042fb8c22193431286550bde193c61b8b6083170bec0c544f389e6273406c8a3689e703a427944fb81d2272a27cc92f118113de140882a85f7117c0da42f985f20bea270c27304da1da2149c2931735137e2ef897e89b7136c55a81a5139d136e0ce819f13c1118e5208ad28807180c395812f0d3d0496201812508c513361d083a31191132e16783f085eb0bd40d944b5864e31aa200c32706c60cda1eac32901420cda07cc0f909c10bfe1598a1a85eb058411142c389022f6215fc44d16a10a4606681b919a2140a144c40113e909964e9842513c5097e22483f08433111c5c141f5893e10cc1d1852283e71bac1cc86f883e30e741cc86e283db223c36141eb84f205840f041e984ee0e7429141d785462cca02ec2f500b906fe1ee8baa82ff10c46484175920e0dcc335414786da0dc4345412986da0dc4346411d840e06ca08dc21902fe06ca08cc6730d0e1a4208ac49d050209c45d641138a362814238411188a611a2087c20b0a2d04360a783c4819b09bc0eb40cb96ee2e5a011c02300c503160b280bd88960fca053c779116206e441740958232044c08e8a38810712d425b810e80a32f041d2837500560d0a027c2810456099a01bc41108ae2d7a01ac1bb0d390006046856b012e06a4000812909fe166a000c08d00420b5416f856b0352063c29682db012e043401a8003019e03342458075000200dc05e815702c206fc02780e711fe02543288b4f06ce1952027ca7f16062c9426d8ae4806f2aac5528aa9069e222c32888ff06e62d3c4404001812e00d4067848b031e013c04b80cd022201d4067800303da00dc5918ad1160e2c6c17f808303d610040004037847a149401b805114ee136c57e4037806e2b8a028c40103ea029c17f805100020a4c0418b0c814f097c06240518802032a027c097006a033c245823d031e00ec0278051028e004c14880a715122a8c5538a9b08020bfc065c1f509f1029e24b809591fe197c4458369169e228a027c097019e122c11e8003031e0254053804f1512297408d8a9a814f031454e84db1515025652d8a9909b62a1a028ca9115262a3c027c34f092e222a01ac18f012e00ec1a68489092231040658075022205d424681e9006a013c0288a91150602545474051831e014452a8a89150a099424b883480a3014454d8a99012b125c20088b480a3090404a84fb014e136c52d828914b1013e5468a61153e136c54a403583d21244244834d031e04546148ca1052200d45348ad9158a2b7c5658ad515ca07cc04184cc806b013c01a8b1f14f6136c57f403585fe0afc2958529099600d457c8aef01060f5201ac03503e2025426f824101062c22027c051009e29aa08ac491022907a60a380bd02c206fa0bcc8b7105e0a043f84115869a30a40ab816902c206fc2468037022a09043fb852f0fe104560f68b1b160e0bfc0bc4037806e2b3c5668ac714c62b04568808303d2133201bc1ed14ca2b0c5648adb009e0994041803705fe045431f8255106905d604b80cb00ea31040c780c502ea0b0c57181ed15cd0b0e1618b291672090407386288587063c614815702c206fc0f68b2304bf136c58041ed892e039c32f417595562a9c54e8a8b0482125c3fb410d812e04342488174818b29c453a8a6d14ce29f453c8a8103da100412080c509ee13ec28780a704be0b0c073834d02ea297a2f0c5e10346067c0cc8ab08bc317840c8819b1595178655c81931569174e24183a10a4516ce20e8c9089c327fc51080fb1449106627084190e961d54208874e89c313842d98749082e1d1a2d9c413083a1d32270c41b0842108c4be441989c2262420c897e89c3105420f899089bb035c07280e7138d0b061be85e4840308ac134414982520342092c0df025a100c270409b848228ea002c14904020612001c09b0249000600082c10006001426e456d8ca204bc35f454f914a198409786cc86070c0c1e6451d812e033a28dc20703150b463f2824f0f6500b6016851d02dd06be16881ae899f05a4213c235096e0fca1e5c32706c62eca1dec41d086e287a1c2c0b3044d0be617c861906da184a17dc7950f360dbc30f42f986e6) (ReplayFast.packedGroup 6 0x22bc0ef86f30cfe19ac32b882d0652220c25e8beb070a1ef225ec3b706e61b145b38553097a2242194c329075a328c0598cac865315f4430839b0cae0dcc23f86c504b61ef466d877708820a5a0efc67f0a2e19fc44d867f115e1274335847f0cae20b4439825b07321ef466d877704de077c113809d11220ca42d68747984222a20efc82d10e6195c36281df11211bce33f848f114d02ae15380aa8d8f2f94172467f8826123c44e8413091e19fc36388b68de310f467146c7893a104c335848f08fe196441783730de222141db825b0f7e336c1c287790d8e19c421f868a8de319641b9847f0afa218c21e839b04b61efc1c282970d8d19fe209848f028e22dc24e84130cd6123c23f8659105e21d41cc867f0d8e096c3df8cdb044e1de404e843f04de16b419488928cff104c24781df112519ae247866b114e106c39646718e9a09c413b87688cd7104c210872e8bbb0e8c46345db8cd625322ecc11904b61f4203dc31500f5175e60a85ae8bab10fc2a840b58e6e10844574013816a004a2e8c3930732211a057c0af044d173e3aa836306d619c203dc32300f517362e6893906e619fa2e6c367194d16f62de8413083a123c4594099813203d2282c4a30a0912f61dc8b470a7a12f41fe888e8b9711040ed4013815a004a2dec8ab091e16f22a8c3270aa1171624e849f130d17064548b87115d16fe04b80f88b7b105c45345b983e20e84379456f86e22202190c2710502316c1da80ed064216ba1bac375017d145613b8c348a0b09bc61a44f3837225fa1fdc0ed072e0fea215c1b90e8d084e264821287f7162c288842a87ab0154279438b81da0cac1c5842886a315742b78bd284fb0484068405984fa016201cc03919490c6e01c8b52815700e4055431180720c42189c03919410ade01c82b680f700e403d42f580720c4a009c03900250aae1ea8b9684ff0534100c09d04710796076831b0a2a080202cc44d00b20792087c4d1086e043c235420b85c61bc2066c0c11351032e1558b68815f00e40578cca814703644fc409b9012026c51e408588ea2eca03ec32711a901c6193847c80df0c9c1ac406788b225fa01fc27d00b211340f3403d887a032a01dc3a114b900e601f807d007601c4033803d00720bd4037407d80fa02142e0407d94ce01f201fc03b00e2019c01e80390b7a08944ea403b8076175c01e803f081e00e40518a650b79028e01d85d7007a00fc207803908de2752037c03d007206c426d85bc80770fec0378495007a00e401d8cbd082606c40d985d5029a082c10d831902d2316416285bf0b9a17042e782a104e60e7c06685050a1614dc60380a30b71033606685be807701bc01d85bd04ba16e201dc5db0b8a01bc01e80390366086c2df8a67007a00e40d8814d0076092413f803f092205a42e885d50bba10fc5ca855d0ac62d1c2ca8b6309320d441a78a4a819b176406685ca94cf33842dc4a6588de06ca2edc06f04aa16e2037c5db070201ba531c43117392986217811094bf0e5c0a14a5d86c601ca52dc3dd08220fa2354c26f04e21aa23ebcac5032e27923e9c37f16891bee1d080a108011bc65998b8507d91bbe37886ef07721bea3e8c7d10fa61f5a450c89711420ecc4444a598cea21f20d4c0210352013252ac3b911312906240848312291b4636886e88ccf05d4333435386a60d541a88b1a86a72c741a98b2294771fa444582530e4d28e6195886e946f0e5c43748cd8d3e1ab412986ca8da31b441d188cc944b1c6438f82810e6d288614d82b105d101060ce8040940b197412d87c293ff036406a89c093eb287407089c493c309e40b0823a92e325ac4b8496786c632ea3edc4b308e2023c5be47d38fb60ee43e9466b9886259a2d0cbe30b4219aa404c2451565200660683a1073e1b72317c801101218ec1b1862e90130d941b8880a900318b4400836b10111ece4ca899d082226323c7c92906de25ea19ec7b30f1d0b2e1cf82a3067a0b2a4e9c9d311ca11043d049d3887e10f43c649d1887e10f43b749cf8aa60f320aec4b3096e086c0ae847089d30b6c0da41df825e0dbc274417f890205fa0aec27d096e05945ed815d03bd0c86289854704d211ec19044f18fde10f43f2415389e2054a04fc09f0c9d077e02e81de939b0e5c32949c78ff2094c39b4389874203b419483890401268635a86cd05021ab24afc2790912257a38ac483090a1c524cfc97706de2492355c6ab0bde096c3654991902e10c440f492f925e227a4b0ccad1159140e28188ae911f0cac1dc83568a4b23d44b043d5887a223a18dc39307a9092e125831a819b10d40664037886e00da043c08f0a490176043805c92ff10c45d3497d88fe2e8a0e4c49f03910c061cf8c9e80870c04021457b800e15ea4a7c43117ed24be32d812f0d91032e1cd82a306da032a1e9c39b07a524b6105846c921b0edc66f48fd88e2160c167840e91f7104c21f85a491ef10e423448d5890616b2458cbcb093122961cb80ed18f5223e1cf8c268aa3120c2a8488181422eca3eac5070a6a0fac2538bb68f671ecc4c88459132d1ece22a8457131d1e6e60288c08f1f26544ce845313350eee2188c2e84070f8422c840683b709dc02a83a30776076a0efc20303bd1e0618f83828ed70ac4162475591fa0dc433f4229845209b4118468b873a315223ec4a30456)) (q (ReplayFast.packedGroup 6 0x93e12786e9073a242a127c39907421bda0f5c455130100c658d89ed164e2aec5098b2100320ff4018415d86161182027c04f040a08440ae804f040a062e10d816103d62dec0d64165831606ca08dc0fb188d02d60b282ac809f0c7c1278c59009e001c08d404f863e093c0278443016a0fcc0af867f001e0c6a29bc63106e22012168c669076a24ca079c2b7058902d62708537112a001c05a879308fe03cc4df8bef0cd60b4229bc76b049d14860598ca289d3051c2098516892f104c0bc404f863e013a156c5dd0dc501ee26686e4809f01ec027824f056631fc102424f816a029e00380a70826326a053c00704be1fc203dc0b5000e029c20d820900f505ae0b5869e81e71fc412787be814f1cbc12987f0809f001c08d83190d9e225400380b5009e0bec33880b5000e318423f8cc50fe61d7c52b87dc809f1b3c3388863055a225423f84ad0a32148c2d78179097e3314053804f105d02d607980b5070a081223dc26f105502d618f80b486b7181431440b586321e4c05a40af8b3a055c05742e78fda0e6c1cc87fa816b0c7c05a42e38c7e09bc308415d800e0d6c64340b5892e02d418c82e7058a23141508169092a001c5f98c610f3630fc1688bef02ba148417186fc85cf001c17382fb06690b9e003811b091a0c644708007112a11fc2ef857705f60edc3f4411b85f61fe205ac0f3023609ec05a82c5118a0aa418d40b5800e02d417343358fba09bc3af42fb84aa195432d86610c7e18445e4864e85cf0b9c4e382530b261c94398872b17921c32173c895000e11fc17383350a6e0bec2dc8a0304de030c23d849718f903ce18f80f3063230e2265c4e9073a0e8c3fe4297852e1bb41cf86de852f0e841d188d083b7068c12a85ef0742193a0d1c6ad07421f9a095c12b100a0e74358416587420e7c36a40f3840a0a5c4628169000e125446689c701e605ac13b8c8881e7132c23f829718b22f8416282a1092e08144628169000e12542468a3b093a189c2d788cd029a03cc22884bf02ca068c0ed44cb852e132c10246278a6a148c039878283b7127423f8cc909fe094c46e81db0fc903ce0038205052e23140b48495119a125c246831517c20b1401382a118b2110c18f88fd078e12cc0798237070604e404e8c61012a0bf452c44cb918a05a40038495091a28ec162815f00ea2dfc0c2831f0996114416d8bf913aa1caa265c4430996103a2a9c2550d590a5e33882970aa6001c23f86c90d461ab4366849f0b16144413386b4884310843b84297863e0a5a2f3cbd70c550a5e3388895092e001c23f83bb0b16144414b82550cb618442f38660852f0eec3ee87ed052e18a2302c65b0c22179e133863e8b7f0c643f245b98b721d8421887628b7310d421f88148843209c133887687770eec3a340b5816a001c66484210a05164e129871e8aa71a943534537800e1c5c21087de89d31abc1cd86b288672d5459841f183e216e44824335800e1d84210870a85f7001c40384210e350b9e003881508421c720b8c1eb02c2086c0b842ad888210cc3d1425f84aa196212cc44d0b2508f64ab83b3127d082612a8718840b001c62341e78efa09bc41941df87420e7c36d418788ea0cd20b5c2770e19059666484be82bb254c5f7412b8742306a094c3931121046e0038258821705140c3408f811e088a077c1ff0365028e156825e80f7180c20d86588077051c20b807a800f077c01d84cf0146001c20b848f0f7d001e0ef803b099e001c05187c281d722e421988668147028c247841704b61962064c55311b20e7c48340a3800e2fc204bc49d093e266203dc12912160dcc336405d85662d3a01dc007091e00ec02e4079846e01ae25c834880bb001c2478733082e1cba021c49f0ea500ee211841b1165005603580790649001e18f800718b2077a003c1df0886010c0038bdb0436059427440078076077c02184430072001c18c8491002a000c04b80c906462e0408540158086077c22181590072003c01d80af0922077c22180430072125418c803b07820e0c1628667000e063c11e85d905b6005408d80ef00f500565268b8105b6028c00a403b8086077c221803b17b6086c0ae816500ba079a01dc49703be010c267849103be110c02180390632001c0318b59017612541c181390d9e1a04355850f093a03e407582c5054204ac3da803b08821d6201dc47f018614dc17e803b0142189a095c25b05f503ee0b483f2802b28644fc8a4d002a29f2021c1df18b2010a04aca1914fa03ec553404383be30c422186c502be19fc007831b1862077c362816b199e05b424a831900c6123c09c84910706110c0af867f001e181404a8127058a110c18a82e709960b6c0214127800616fa04ac6790bce106c2fc4043912a04e426e80950256087c10281270412046402146c5918a077a33fc2b707e1181e0c38cc718a118160a3841b0c0e19fc1b986048c0f0db43034127824e03ca33fc90708361cea28dc51b195119e612e869e812b110c16282a1084e057c0b58249198e1f6c338865b046e1b4c3278611086a027417e404394fa2cbc59b8ae3161e2c0459d80950085198e32c825b0f7d186e2fb866300aa186a2dec39f0dad077e2de831f03bd19ae21982e3182516b63bb826f1059154e1cc839b119112f63bc826f105d0ca61b983670cf1077e33f889b0cfe) (ReplayFast.packedGroup 6 0x11604f8629013e011412e8718813f011402c4067814a027a02cc253179d011602280590fe500fe496803e80b301140278059021e019c6318111188e05a424f8571026227240d185a480cf0164033810f063a0114027813082e30e9417f413188fe1ab42b887e503ea2e5a088c045021e016424f8c4702fa1d7c3f786ad0ae21fc447d83970fd5043e027804502e2311c0be821712be0584087844b0fe21fd45f1842f08a616842ca81b709a22f340f0410f808a05c4623817d009e17043f887f517c61654268811080cf0164022804f00ce127c3af87ed0d5a15c421a839d0b49019e623821102e2311c0be821712be011402c818f009e17040e387f50fda1fc43f786ad08a62f8c1ce85950b2e13440878559089a019a02cc059008a013c24c859509a21fd409887f880b301641d48c4704f6131c5e28045042e311c02c84ef0fce1fbc02782ab0b7d016624f8045009e07bc181805918c60cd43f6841b0fcd016618181ef008a311c0be804f02c216e43fa87f10b42099c0db805880cf18a42e185c70fea1fb403387e48607311c181844301f50c0e0228171066a07bc623817d093e1d7c3f687e70fe21fbc1cc88fa82e3311c0be817084cf1fb43f387ef007a1f920f7cc470a42085a0e7ccc50ff104c62178b90808b01140e7411b91960e6c4844067992623dc1e9811708da0c0c0f78130808b013c08d84990b1e144c0338c4702fa16e413380450b2a13440278a6084cf1df445f82671065011645b81790089046e03384430235085641381b90ee1019e64c8215188e05f412a825f0c2218fc33085290372019a316c76f04de209210accdb188d04c60988214842f085c3f98217039d06360fd818c8b7305a405e447d88860f0a10bc217009e12642c785350a0e013c623807108fa1f9c31487e90fe21bec316859d19b605340b485b9172a1fba23ec47f04be09541f0864f0ca20c9c23e863e842f013c24c858f042e311c2c987f3188e0e14316847f0fde10c43ee8a5f0fd5085e02784990b22163c23f8c4704aa196c10b85931931085e24f83850bde141c2188b330542085c061839d169e1952316c5530bdd189e5c9889a826710bc0994605886e296a020c0190081180623f8a408bcb128c45245a9893e16a2275c4810d85040e2518102888b10f427543d187220f4220dc3990889031e06c80c68267106c099431b863616722e0c991086e10bc40a42e384e61d7a0cac6ad025e1fb20bec17d092a336c17185c106be19c40ca82f90b4609bc1b6882a832b02cc0ca42e399b601c40be85c10bca13bc2d1837105c5179666d867102f9170666d817d009e132c2e0814d02d2157c2d645c182fa09ac11a45a38ee209bc413407182fa013c66d8070895712ac1b5858d8bde09dc30845718d5a09dc3af44ab8ee609dc35f43df8fba09c435642178bde09c431f4073913e21dc262888680e3132c24782170ce212ac24c858f0a6a01c42d6816918fe0a842d183df04de209c039882887bf1dc4039877280e312642c783350ce212ac135855f07be05342d1807104de209c2b8882880e311fc3b8877300e21da22b8c32714c5132e3bd826f106110a63b882770d790d2e3bd82770d91085e24a8217070a23fa10bc21704e2270c1b585ee842f18fc1b58828841320c413886c8838b016401f8217038905f666d84cf091e05f20e0c503087e13fa0d7c2c1169d05f60be831f035d05f60e0817d04110bee4f5887c84130bec30041c182fa15c424a851705f210fc104417d82fa0e140f6417d891a06bc027847f112a15c41af854b09960c6428483fb0ac61fcc1e28b33029a0a841a5842902fa06b60a581c1035915c61dd804f07f625f43fc44cb863223820d7c48f035e32ba215c27b047510864ba839912450c4e0098313047506be24781af0f3a013c24a848d084218bc21584ff0ec601143b3442b809e1fcc24a862f0932163c2b887f90fba10ac3f74421839e013c23f8cb90932163c2c68513168e108426585c1111a0f7c03888368ba3335c2f28951037217422f2c5e5037220f41c8883e8c03200c1cc880c8bcb23b448445df8bca193a2e0c4990b2a13445c845b3947221b2265c5030b810fee23f88950b16144412a834786b61982104c47f112a148c2c7804f05f60fec24c41af870a08245a782c102ae05f40d7814a85830a9c00982c08413013c44a82090f3a07b42d24209891e1e74104815703f108261af8b6b04120a841a3842980260b24182c305053d0d2e1a584b90475108e12a865b0c9a18fc30884290ca50e3e1c7834284130d7c5b58209091a152a104c47f0412132c2d9880f06e618da104c47f04aa30e42d9865a840b1c4c139870c83f305f40d681b1029607e40258222835f2d2c0e081af081d013e1028007009e108c2ef860504121802302c4cf000e013c20e85df0fdd152e655854a8a430eb429045df809e177c20e8c988bcb0db464145df840a133c0278423179d104e4c584131325177640f876503721f822dec2a5015d164e1598c7e8aef14742f2404f809e001c3fa8255009e197229bc32b07722292266c2550fe91086210887c88c3259c47c83710cf50fee29b836d06e618b21f9c3f307320e8437a43f3920e0e74372407b80f613342de430b86161b9c1cf86d886170e841d188ca83bf077c3684043893a010a156c27107f5)))) (q (q (q (ReplayFast.packedGroup 6 0x268427f85030a2a15542d5835d0ada0a0462f435d8902268444a86d30a2a167c04b85af0a76319c03941f58c2618642d886148077000411a816102d200ec09541958cbe029c0fa403b883608d40b08671050e00ec0b480010c0204e42f585c3035200a421a85d5032a199c27481f30f1e0b5418c835d13a632522eac2870272000411a816102d2106c2f582df0b8700a427a451380b6170220dc23502d20584000812b046a0584338828702d204e4000841b0052123426e86670352065417f87e70d5a1d7c3f48503019a175220dc001091a0e0a1ffc2d506b90eee23682f9825e228a01dc001046a05840b4803b025701140f98512807708d40b08671050e05a400086010272170c0d4812b05be00a42f584350626065417c803b077607cc20d878f16ea0ffa0cac2ff032a2a6a2f5c4f905f60dc433889a109fe140c27c849705f610fc1d085df81420442095c23503520584338828702d2053400082df0052123433382ff02561fd43fb85db877a1fba2e3c07508f605922e1c13900020a1c014855d09e917064fe846c8b73120431389aa8b67191432586430b621902066c139093a128c2a7888d019a1f8a2d5c88d0aa221f22b6c7e90aa21e9c40240979112025c2a888788a6f10746574313827212742a789ac83eb16ac3304111810a1692000c23502ae06bc11a81f502ae058411b8169022208d40008157046e02b4189857d054e0b1c18a82eb053d125e281849709f10dde143843509fe140c0bc843f064b0f7427741f5846e0b7c1bb851d046a0dfc000831902d205841438139008a148427c84f4800308d40b081690b6608dc0ab8b6b0002044605680cf16d60a1c09c8013054e0d0c1e084b10936011429084f906da07d454e8b2306d215b2000c287046a16cc29b8237015a055c189804b058e000408883248a6f16cc11a816902c2055c11b80ad02720a1c338801301960a9c01283fb071e22542dc80cf078213742948321023214dc61a8a9d0b5e16fe5b1854e8b730a9c06582c7060916ce16f8377046e14741bf8139046a058414386710782011448084f906da30f427a89b301261a722d0c3c1112a04e4143804511c2148427c836d086a26cc5898abd07ce0ab20fac3c1126e0db40fa8a44822b045434e459387460fba2c8c6390c6a18cc0dd863c8b0b2c8457a8425164d157602284f88a6f225430d86770bee191c34a8683134614da2a9c553148603644f6455381b603a44e24525850e04e4294832113fa17c42fa85ff0bf617b45e485ea8a43011461d85138c9218ec11580450a52187c32486930d3212045014511886a077c52280d7153913d627a80e501ae271227aca3501b2272a277c48117f913ae3498c990c65131e32983b50ca911ee03a8069044511b62a986ca889b0a1c09c8529153e153c32e86270376196221aca4701ae2a7a1c5c6990bfa19f434286490d2619941c5861e882f30cc46a44138a4616bc5c3809312e60edc4a2438988ae25a214bc33d08d508f62098417083a26020efc23d114101ee05a81df00f606ec14b4289863a17f414486850c7619bc1c486488847266c479892906022632206c8110d1a25c449a80c114a107ae22981ea85c306cc20682e088371a5c48d836f12d90ffe4cf869a84ef1c2410588f304ee0f521fdc3fb087610e421b878487f70fec3cf844111c50fee21e843f0f150ab6156898c847b0fec1688411125608f2168c2d112b60ecc4a143fb87a610442ed43d385a225ba0f2c2d110a2247440e895b03ca1c0a1ddc43b087e26221b6c8f50d2214941d9894a86b71eac4cb885512ee208c4928bc913390c8630685e90c1e186430b83210c410cd63cf8963102e262c48989831792212a18ec6a90e961ada156c6ff12aa2134156881885c7266c410834b177a0b8a184c4f5046d0c0e55480d7149d0a2633e868507721a7203fc07f13b20ff44f1407f87fe0a22032c07f00c906860d08193032e27a20d0c9dd03422b2217fc2ff048a090452142ff947e2b42171c7051242214c1c4895c859709c429b40b9801e002c05c42678b0a08ea132c2cb04ce066413242cb834a065c3eb8aeb084a2b82132c26513b5099e4fb89e5084a27ea08ac5fd0c7604543244217908206e43c8420b8d3a25ec097870883eb1a3c0608812827b06e43ca4029846a08dc014813c83cb09c40f241ef88220f7416541e190b60dac326410f821e21741cb86ba839f28dc35e4129825221ca0e3c3670b49068e2ef837306e221c20b8c2e30f5d046e08d839f0732236a098c58f0b22141c275411186120d7204fc3a1013d043e1d183950d8101662d1836d00b102962d288c308fe148c20d839f10bd027e1c986c080e3323c2d9405988f61dd2022cbbb00b218a402c804506e21f9c022837306d6016403887e902e21fb2038c04506e60dac02c804f0fd21fb43f783750afa123415087e5039e082c3f5405980b20954038809f0c22193c2f7858d086a0e841fd405984aa027c0278661188e01642ce814d02d2195c08783c480e301c4623859300b101c612a809f009e195c1dd80a500e20dd415086611666043e2ae851106b501c6052809f04aa18446238059070a01c42f78659139a072418f8cae814b027c12a8611093e0114027847f0caa0d9c328857d0c9a0e6c6078625070a163428485750845027e6238cdb00b1) (ReplayFast.packedGroup 6 0x284421281d10f51074e44a828715f6285c4818bad03a61dfa0eac001010604240228385050e08ac00881c303d60c6414381db027600ec44a88cf047e05e40e281df07ba0584284856310d20a8c0ea82e4847f225458b8afb120604f4151862d175907ae0228385001e123416482d7081e16740d48667019e0e0c0f5422b80020424022838509f20bec26783190af212240e0835f0502167411b814d013a0bac44a835f0f2601f2109c1df109d07ae2a985850d31077e3d2898f132a25b45e4881a838b248448d8459125105e6661885682c3132c22c8ccd0f59042617982a501060bcc000801102c2028c180838502f2077c08481eb0669042604182f3112a0004008816101461e7414383850d0e05e40ed830103be0bf40e2858b0a8a148c2d78045067a12241d7800f04260a74169849b095e0bdc11b810905aa033c26e824e84270e140e280a305da0f041098b1d16522c4c57b829307fa0f9c1f285270a2a13944ad894312de0a545a14213914208ac2298ba50f95077e0518287165a084c0ef83c11655084e163848904be084a0bcc001070a0bcc008816101461e741808895008a13e417d848905020c140bc82fd038a152403e417980020e1417d808305e6011427c830100220584051848905020c9c18281790a0612041ee879d0d0e0a7c15e8235029a08fc1ee8405171e0faa14fc38505f6011427c80a309120a0419381790a0612041ee8687001e0a7c11fc41103ce1e7444a81df07822c142ee85d1047e161a14fc48905022cf459a8529019e294c06b8355155e2cfc0a080dc838b07141cc897112d60e24210425f85e20a7a09ec921027a21120f5c1eb1151071612f8919123d05860b081c486030bcc0418001054a0b2414f848705ad0bce66c82f306020b542e38015060e0592182c3650a510c0616482f285fb079c265845309790bce66d830505e60b8616d82e085a30bec140852906ca0b42179c00f00220c1415b89bd00020e1444a8045090e123427c88cf0c02336c2ce82370cce0d6c0a6809d05d6104c21142e1802a023c0b242d785360e14207848d0b3a0e0c0d481a705c103be16f818c810700040578083061e004420582fd05e615e4243846505ae03ba17ec08305921172179c2c70592124a14ec29d015d00ee426898d10321e8448a803b12c9088e28482fd1762158c198413b894e327401a4083810604ec00085bd044504ee180800081ef035c54d408384460c6400080af001e11740368c490106121c109408381ee0bcc09d808285a3140c17d817905020c9c1ee86c70671088e66d822305b600041688301853e02ba111c0870366081c204816483ff07fc11142e793e2039454f42c385ce0b0a175c5ad0b46132c180862c8587238444a8bad058601f443e42c3928e0b0c49f41db8902076a173c8e10a52140c17d828105d6237c173839909ed0bae44a8bb70a7215d41f684cb00f90a06140888c85a30c3417542818fd20a04414425f924e2ee4491423d893a31da115c2d107a5085e43e8675012507d622d8498806b011427c8034839f26841d082fa813f027c0e741d7912a0114240833d09f2030c2c5855b168e12fc4cd8929047a075c47941db890626bc10b8910831b06d40c681b0837725ec4a588f30b3624a201ac84d103226141158034826f127425189a50d7220ec02a876c80772f244c24035909a280c3d0400180760e0466d8000805314dc275400180760c7c00081f5029a05a40148035012f025c0ed866f074217f204bc6710cbe23fc32e83bd09d500d6294814d091a025c34d8697006a1a4a04bc591195e13ac12f81bb0cc100a6014803b0002076c18b880080f723fc025cc6d06420ddc5c389450e0a1544490402983ea05a40148267000205340258671050e01ec2a981a911fe0a1c17f80970fed01ee000803b03ea00a40a68169009601ec300867106be04dc04b81a905ae31b429185af06422eb4228840f06ee2e944a087010aa2246a1bbc949124a15443834321929624a42a8870884cf15ec067413783ea05340b48029000200ec025828707b2170a04bc2550bb632ba03dc1690641012e33889a109fe140c27c843f11fe012c25283a113d616aa025c3bd012d00a600081f502d20534143803b06f200a424682670aa6012c09b831700f5036e022845d067a2c9c06d8a48826f1234300867106420a1c1bc8553112a148c2d7837707620efc5b18137086a08f611e87b286ef0de41ff4321862e0fea133c6010ce2268427f850309f205e424b843f172a158c12a81db0a121f9c23a856e83f71a64324869b0c3e2e6434e41f58002099c024803b036a06c423d81fb05e903360fa8620807700ec11b40718a4616bc2948287019900ee11a80710a52058401d848902ae000404e85b3038614a41438139078204641908a9d15ee0d1e0dc892e849f12b428c8346819b04e41e081190b7e2a72038c4e9007608d4000823702c20a1c24481690272027428e80cd0af2106c33884ff0a0610fc369857906be122444a82fb00e22352066c169091205840a680cc83e307c4127841107e50d7609c85b8819b117428e809d112a19c414381390da60f04288837706ba033444481df06d2103228ac481093a13bc0ef8092819b19c427f850302f2033421f83dd082213ba274c4870075106e16f84f486bb1b4c44a86710f3a)) (q (ReplayFast.packedGroup 6 0x413d803b001208cc01a83f9005209e4135818d00c6002e02280b30c0207cc09d88c100160584109845905c5018e16f8578807700d418f8001046600d41fc827904f612e450d831918a601c2014c035063e01ec000848704f209ec13580630542011444a81f3011e05340b48601025600ec09d802912e624841b78222811f08e4031800100f600d413d802b0172133c18c82ba80c7000413d8139090e01ec01a828704f209ac23e8601011e011444a812b027613e401d81f30096030c620855b047205340b38319008a018c43489fd0e0a048c375408f80f60004243803508fa09e413d82330256023c26a8319091a1682047c04509f204e414384f5091a147203dc001090e00d4143827904f609ac62c848d008a225427c831f06ba01ec09d82af1876148c46085af06da2d8a03dc00109720d240008279006a123462c848704f608cc18c80718a3a168201ac03500020a1c13d807107020b6c03d808f008a117419e84f913e60324119865f01c228c2064c097001208e204bc2db0319023e03d800104f600d403882db07020a1c13c837d055e0acc1fd804508ba0cf427c89b5164e27cc0748cb5022901ee000827b006a01c416d838104f201ec02280c9046605a40b3848d012d01ee01a800104f20a9c160815700f501c601a800104f209ec259826b01b6133c244848709360d7c16e837f112a1e7404780fb0472053403840fb8966126c1bf848704f608cc00480fc81b70004143827904f609ac06d80fb008a1174480833d09f226d40b040fd85ba063207dc0db000209ec09c803505420a1c13c826b055e0acc1fd80ef008a117419e852107762a82077c49709f214a461c85030262095424c83730fd9036e00084b701f6036c000827b008a07cc13c835b12020a1c2ae831304d6180408d88c081b700d4000828704f209ec13582af056612341fd8045112a13e461d835d1182104c45e407b847207e40094035800209e413d84b3096e09ac1e1803507021224243849b06be0dfc44a879d00f60534119808f05be01c6143835d0f3a04e42e380d1024a11340f8889500e1023e4d082fb05021544294407b800200d4259849b06fe09ec24380ef0471012e02580df01ae2872025ca2301aa28d201ac001096e0f0c143827904f612e4135808f0096011422e879d067a13e44da831700f620040eb803480f7011427c828706fa286c2bb80db0715012e0478001096e0f0c143827904f612e41358045112a1e7427c807b0692180408484e3062e200432f85230b5e123407e835f00950426000810902ce12dc1e184b904f201ec1a48045011e09ec658809789f20a1c04b8c4101a201a409085130511042611c807b8002011427c8279096e0f0c3ce8895011e0a1c13d84b904d62d6c3008317001220040e185230b5e04242468bad08a201ec0fd40fd91fe28ac06a846d1486310407e4097829a0a1c0418096819306c40da818108f60bd2047c001096e0f0c143827904f612e4135808f008a11743ce833d09f226d40b08a1b0692011427c828704f209ec05680cf0272292455080d70191058602284f9112a07cc29185af097e04220aeca2d153a29c400b89ee826b0bec0e081cf092e044427c40ef801203ba059c5eb0a51023e00084b7078609e413d84b904d6023c02288950f3a13e41a480b2823712342094109808a230206cc0ff0bdd023e00084b7078609e413d84b904d6011444a879d09f2023c1a180b38c0207cc29185af02561234333804a811f000413c823305be06d40d88181011d02be62085c080db21340dc87a0805322542198034801724842d1892912362ebc3ca400180160c7c0004011946a09145424001800202bc008806d13c2070c022800b070213e4143802908ba0cf4518800f016607ec06780d5149101b6022800b070213e414380290166147432f8045067a117406d82df00d902ce022800b070213e4143802908ba0cf4008837919b62c9c0e181fb01b6039c1848aa0810727fc4fa406d949203644f94029800202bc164800b090e000402284f90b3a336c6678237016612342678267050e01b4014840f03f606a42a94029989200a40c082f4805313e4143802911fe290c17f83d706a6202a036ccdb00021674036848d0016121c2678267008a13e4667828705be020a07bc26f1069032634c86490d261a74279861e81070ea40d9818102ba07ec27a813507b60c44227406d834e103c03681fe805323fc14380830a5200a432f4083850e0c0c04180f71485020e27c8503083a1332014c0291649017e3cb8774801700040578109031604240bc800101060e14191800b001e00440e1822b02c20c642bc848900be0d7c24380cf0b3a08dc0a6809d05d6032416c81aa8193053417588e1050e00440e181db112a032410b811b038a0a8c11141c580fa24ec3cc893d175e24fa08dc8950236071422c886a838b01f4469411b91ce1e1c41c88d90ffe2f2447540c991be032422c811a83570a1c0ed8b1715f6285c52481c503560e7c17782c283571dbc0e68b0b0356069c4f98ad701b2091431541c5838a085408d41c591c222545d682c305de23420bcc2a908f9058600082870106042400881c3045607ac44a8045070a0c8c0ed803b02760754150829b05320a945b988cf03a605e40e281df07ba0584284856307d20b941fe8b1915e6) (ReplayFast.packedGroup 6 0x1244005833d08ba336c480867100220c5c09c8c3d07820db44dc8aad047a082a013c3190021006e1cb8102802300042458001092200441c2827b0b4e002c32f8cdb044e027400d8175004d006e005801104f6169c1c28227063e006a013c00911c222544988023882e21ea00dc09d004d004600084910002122c66d8671112a006c00881690c02002c40088ef115a00ec0a6809d0046148c2d784df07ba13bc03180b911820c7c3c083150a560db41e08667059a0ff4597402390020162008c00b0036200466d88ef112a19c421388ad0c02004418f836d0a46167c2d7853b037601dc03640118016336c00d84270021006e0058cdb11de00ec011809d00e200ec0058cdb11de008c04e801b000200ec0058cdb0072016c02081ae807308d425b80ad007100ee000848b19b608e40b488e1029a2254338800b007601d43008801063e0db403580610a46167c26f85af0a7606ec03bcc2b11750166470867100b101d611c803b0016336c0b488e1029a19c403c82a1063e01ae61d8059912a22b424080588077002c66d823902d200ea031c6010a12158c456806300d5004633888951002004200dc31f003501c60ab81af003501b64a0891b11d2166c4b6406b8b3e142429d856305ca11dc1ee833b1235018663688e50dfe1e8403081d880c7137c56e899711e2048c492406180da261202dcc4f002d00463008011117901665aa82e516620f744c74027804e22f200dc13918760c7400d403b821e005a01ac4111169005e45e88ad002e22d200dc01b0efd0046456801110f5009e45688ff116a21a40f7887a80371b2c434801907a9004e220843b11e1002e66d84cf02fa004c18c80450922004c18f8045006a00ec1af8895070a19c447080070a96009c1ee801b029a055c277838f0016011a00dc045006a00ec1af8385004e152c44a8671000e08d425c83430542006a01dc013063e011401a8385112a19c447080071872169201ac045006a053401d8227013a004c18f800700b100ee0228895006a05344708007002619c418f805b0d9e00ea02dc5a50616157c05a4059912a23843c9805b00b200ea02dc8e105d6169201dc147064a145a01ac04509222254022823504d61674470800700260c7c28d86cf0b49006e23f89d1021e06fa009c17d008a124401d8157003600d41af8047001600d401d815700360d7c02280470026032c1fd814d070a12ac00380bf071e152c2e6849d09de0f74013404784c608da01dc045007601060bd81ac8077006c1af8035047208d425c800b068500d6022801b0067124465c401b808a006c1c28671000e22543ce80330b4a0c5c0f640338ce2001c087879d112a1692015cc4507d5006e0be879d008a006c2ce814d000e00ac09484990abe163c2838b9512b20e4c48b402b800e2e5c283802b03ce16b456e84bc80371e740228671013e001c23f801b172d00c61ee84068037141c29a852308e6128c2e283eb04fe006a015c00708fe141c29184730946127c2e283eb108605341008084805302942c740278652227200dc4a108ea0cdc41e40198cbe0be43654017917607243bf4011916a21a41518bdc80170a9c009400981ee1dfa000c0350012002c18c8000801f003c4e080e51445003e07080df1395002e0b48238800300d4000827904f6003c0138009002216240058381091215e409c80cf05ba049407a8524801700d418f8011000209ec014827904d6002a008c029006a314c00084b90012328c13d831f0aba04e40078279004e0a1c1a2835f006604640ca400f806a0c6400b857905be00d400084b304f609e40148319002e15e4244800904720b4c23e8381050e00640a6802b06ba1b3c09c84b7007609ac007801b03ba00c40208011141e03fc54b40418bf217fc2f48baf0bf5006e238811d02c90046143813913fa03c41ae86cf034e07744708031003600442a780ff012626ec5008a11141602441aa80c68023281c00885e6806304e451180cd0b660d1c513400f800209ec1438009006a09e401483190076005c1c0848900321b3c2bc835f08fa08e40a6802b006204dc1ae813904d608b40258c410292033c06889fd02ba003c03a80770dde0794166816508be11bc470807f01ca06f2018c139145e0b9c50a8a9f0a9e03fc2fa890d0be500ae4d082fb0a52140c0e080a105a20a8c65f886a802f006401a847d001200a4000827904f609ac01d8017063e0a1c01881390056029c32f8139006702bc025402b964a28bc50a8a9f01c6036200bc00104f609e41358029001200d423e80190076063c18f822d05be0e0c1a68287006204e4015835f002e029c019403b804a0874030403393a604e4143803309ea197a019c287062604e43008c4113fa0ab443d82a30db9005e09c8287162a28bc54f89f105ce006c00b8047032a29cc26b811701e2139c0198a468063268417d84f90a520dc405081348057283c5148a9701be036200cc00900d60002004c029000212dc119803b0012056404b4009800209ec01d8233005200640048096803300ec16d800104d609ec13c802900760a8407d82af006a0c7c0388139054e0d040158233043a016c143822d031e06c40c681b50a3e04fc00c8315059e11bc174852100c600c200cc9f1153e2afc57c804100322efc0a984d880e30704077406381ce13ea01dc035063e))) (q (q (ReplayFast.packedGroup 6 0x16c24e80010056001c24080af0932163c2cb85590052023c016843f03d2322a016c7730eea01643084029801a001c00080af0932163c29a83850b3a089c0a6809d0abe01ca006c02b000e0f8c032802f00e2019c0068c23062e10fc5fa84950d562d641f180290a1e0534016802500aa0a8c4d383ee801b01445e080b7001a05bc01e4067892a1aac1d183a10a1e15f45fa402f8056001c24a8481184610fc03f8bf500ce00bc1b886250d0209cc0a8849d018613bc1f7850b08f20ccc118402f80fe2fd40328007092a00ba03fc071005612545f4857d0a1e0e5403f40718056308c003849500ce01c45fa88ff010a18943db8cdd064e163c29a8bb701aa22c4601868080e3019c0158c23087e019424a8007090201c45a782a1091e1a04331849d037e09cc312836b0f6d01c60158c23000e021431287b719ba163c28287b080cf019c5fa839317d1019e0328495169e0abc287839517d101960158007092a029c032807116b21aac1ce8c23087e024c5fa81a300ce177c31240938056308c05384950d560e74003809f0126303c019409f8056308c21f84950d560e745ac8007143e053401e4071814e00ac04f8bf503460e64270802b184610fc24a800700e1027e04f8065005601fe270807e810b10fc1398084813f01940538495073615f4287407f800e3194150817f006501960538007016a01942ec8b5c80cb029c1c88be8808b30b402240578e4a0d8c393403f800200ac00384990b1e015c04f803e80af1c940b5869f0e6e12742e9403f807e12040a7876902861a8a024c6bd0ee2216464285ca807f157c1a58a1e805700ac18b803e8057124401580010e4600ac0248279046a053400384950161012601f802b04f208d40ad81ae807f00ac13c8235029a30440038049070a124424a809d0cce00fa024c02b04f208d40a680070092015c2488139092a199c1c1855f125e2aa202bc49504f21f6412c404980560004391802b0002023c13c8235029a012424880ae80930e8c21e80070abe082450f403f8abe134c039403d8afa00a2015c491091e00f424a800700562fd465c802f85560c5c287402b807a0c7c50284370cc60f74003802f062e00fc014814d005500be01e837d074a12546608007005e01940bd815500661a0422c8048807f00f424a831f140a10dc1ee80070d560c5c2878029074605345ca85070d02127403f80a509dd00f624780a7000e125402b8bf5007a143c18c80a717ea0e6405a8495070626dc502803f086e04e435580bb0b4a2aa40808a3280af02d424a8cc100ae086c18c8663000e02d424c858f0a0e0f7424a8cc10a1e10f4298802b054205340da802905be05da02bc663000e12642ca84d100ae281205acc6f014d02c647f855f055621da057cb4104ba02bc32a40ab89fa100443f406f81aa01ba01fc49517ea28143318cb9055610dc24c83dd0056143c2ca814d09a200fa03fc5690b5e01fa033c06704ea0442036c4990b2a134402bca61006501261a1814b054206dc4a7402f80ae058c02482b5016200ba032c0ab02ed0116437839110e1006e24e859f0a9a12b428c84ed0a4616bc076806d003609a41c68105023e0a0c032404183261722014c0290082011400080b38e5a097432b4045805232b4020c04104d608d402240a58f6e09d435f404596da0106020804500021c8a04bc85b07962162022ccb30083010461c8041087a011400380970002016c24e897d087a001c2488b4104ba029432a40af86ce194204bc495012e1a02053cbfb0f75025e21e8045000e25f424e80410126096c32a8097014b071c3284097808210f4022800712fa024c12d849508fe127429185af1982131c11e84510306198c6158032812718941b987ba8083010424a805b0d010106049800100820e8c047c6790bdd01060228007087a024c11a849d08fe124425684ed12fa09e40008041011e09740a786510c7e17bc2e582cb19020c7c44b408f8d3e180c02a808e8127043c0228007093a10f423f85230afe00cc5c8831f140902461ee855b0ac22f9c5ca408f81ce038c083408582a2287a03fcbd1069e140203dc37112f901de24f866a80eb0d942a8406d84e21792035c39f0889013e10785ca805300a42478044805300a41fa403397da1f02014c2b3084e1254014803316923302019c0330052109c24a847f18c22fd4287866307f20dc41cf889509c214242ba804f0f82182c3e186f90c45013e5f8863f0cb61be430840338052109c24a8cc117ea143c1fc80751692109c027839f112a13842d24029817a00a40198044805300a41508427009e13840354029884e318444a84e1063e068c027802880d71254035402980521262035cbf50a1e01b41cf806a80db1254287806d08722fc203ac0eb087210bc432406b88fe2e5c29a806a80e325f4340406d80da1d7422087cc80db10e421d875a80d7061c291406383fa0892030c25d0cb61964099865c80b7000439b825d0cc101661b487a6804f009c39a4039837200e2020c61106d61dca01dc90f0395009e01388bc80730d441e24027841e1dfa00bc00113be08d2009c15f01e5002e005871108821ce2008c0130f1a10e43d5400b887610e438740018016123c000400b8016122c000400b80220c640058039004e09ec66d85a710f622641c9801680730e14013c0270002) (ReplayFast.packedGroup 6 0x118402483630ee6013c35f40259816010c24c858f0a6a02aa00cc48b0066004400380350422002c00a8025000608cc0af8001035e1c8c047805b015e13241d18019085a018401f4019800e0004057805b09760cfc0154011802a00cc01a800b0006122c108831d0022004c056877f18da21ec43484830cbe110418f8018802300cc01a82110916005400580250006057c0a680110002084402e40118002009c1108011063a02740d7877f027230ec13b806b07820db44d84043981610a43c1897d10f900fe0b580430b4900ae1e08139093a023c1d186710132169404a844100bd00565f08034801700cc21380348007000c0198035091600ac023831f04720844000803f00b60c5c24e88ff0e4619c400a800b0872110412e861c807f053418b805c8057000c0198035091600fc18f8237096e08e4108800100560fc202ec77f18da009c434887b0906172c365402b84420d7c0a6867105620b7400589d50216091c3a488950f12049400a86970c921a643bf8027052222f2005c6710086002c00a802a807f000c01980350472057c0d74015800e023c2d283a30e45000e0198237096612dc01a823902da057c2458211000204e401f83830cce01741f882b1056e0094001860705b627546698cd5043e092404381271442023c13287048007009433383830442000c00a824903420a2c5b74015802a042a001c667070604e40018127000e1b2a001c2210cce0e0c09c8003048e1b4c03681a1003a03e404786ca80db19c439a87330e1a010c21d85a480bb04e42018735000e2aa201fc2b300f100d6019800d8002003424580b3115900ce0398033018a00342458960806700fc18f8035092a0034656806d091e198c6118681000e11fc01f8a0508ae01d4287837900ba2fd4019845d073e2fa459e807706e209cc312406d807e0c7c01a800d195a00fc03e8007140a123c036866280fb017465c4075862e00fa01ac48f007e01d42458c4b00ba1f3c43d88bb116a1a0418b850f073e00d203ac03f001a0e04456407389163302035cc6d0b162d1c19e852a807f00fc053849109161a0401f806b091e001c3db8c09010101ae2458681007e123c003825b0cc619440408459006500fe01f848b114500fe248803f091601cc62584430d021dfc24e82c511160ac4159850f0cce21ec2978441096900fe01f848b0f8900fe247848b00d61a0445e877f116a22ec41a83e108ae09cc21d84850df206e42b985a90a1600fa039c48b00d70034456403f87360e4429788d707560ae4224809d07ee0534114884880730edc1e68b8b17a10036247800c8057182403a86a0801b124401f848b0056003401c809109160034039809d005601f413c8085088e0e9c3398689117621a4035887a80fb0034015848b063e009c110807e807300fc039848b0056003411c8c11029a1dfc21f807d007222ec08685070afe0c7c45e8027052d00e63ab874f0ea21c8422c803880fb0f8c18f841880eb1d0403a873c807f124424780930916003401f807300fa09e411a814d091600341c288bb078a15942ac865f1146230444580590d95024e006802b0916024203ec07d001a00ac245848f01231cd420a88b480fb12442458073001a01f4245800d063a1204636877f087e197c00cc8a31182222c00c8c3d06d2300203fc45d00fd021646088bd0e6a010445a407f867a2c4203ec385007f199c1c1803e80f712043784073891600ac660407187320c9c1db8070808310dc020407180e2037c06b8533098901c619383cf16ca155c06a8c7880cf127460080df00f9010620f845701221604235819b00810146117805080cb1cac3dd82570ca901561da8742805700ac000800d091620d413687c480a312a42088b9508ae141c2bf8468807f0f041b68b388057122c248803f063e00aa01fc03f001a000445d88bd086e222c43d84810d02115444c83b9072608f201fc491007e0034000888b005622ec18f84310d02120445e845514aa08f201fc02b0002003444c83950a1e0abc5a7402b801a123c01580010a5e22d445184810d0222ec2188459047a0ed444c402b80560034000848f116a00fc24086810afa143c45d803580ee2262015c02b06320034000888b007e228c240850f087a22ec636858b0a8a2f0c44c402b801a000424788b5090222f421b8035189a00ac340403f801a313201ac035117900f624e8cb6805f175c60e402b893a115c5da401b88ae006a014cb710c09006e1db823c801b00ac003800d0002016c017808f00360974386816b087e00a439283a100f500a6015800d000200bc00d825d02d6023c0148007007e0dd41508729007a1cc201fc02b001a000400d825d0e1a10fc017816b011e016c24e80070e4e0dac2d283970e51006e0068001005e023c01483c900b612740158007090218442dd85b70c06163421f814f007e014432783a10c7e25f41f784ef06660cbc23c801b0ca501461ba82a1139a0fba01fc02b0c2210fc000808f00b6125402888ff007d014630880010c06053c21f858d093a001c028835f169e2dac150859303c10146308843f093a001c4e685a4807b0e5c0bf402f801a00041c2859d044e053404e84910056001c24a88ff0932123c2c78507005e097439287270e5e0f743ea402f8c22180c504865880531244014402d8e4a13f43944029801a)) (q (ReplayFast.packedGroup 6 0x11401680030066011c330800306be006c0108009064e001a001c017002200ec0018047001e0034000800500421c340128065040a1ccc21d83b7006e004c01a801f008a1c5401e400380060044000800d00760094002800f0e66115c0118013002e019400a8391003900560128411000a0052011c001008e0034010800f006a112c00b800900ca008c1f84025800a1cba00fc001008e00340108035002e00241b08064802b1c4c0028719004a1cba009c0050e59003e00a800d803200341968045002200ec0008013064e002c013802d0cc20d840074013808e0082006c0010016004c2588019008e007c01d801100120d0c15081190016009c32b8659001a198200fc0030026004401d8017095e0fc40628be105c100462bc8010802f2d5c008400f8006001c01c87f0800f001c1db89ce800f14f45a383b7002d0006001801109120a1c0038005003e0004301851d001e00aa003c0050002001c3014015800a1cda003c0050002001c00f8019000200a400a8a350112078c21581388053007c00c80050aa613d40a080dd148a00a400e401f8006000400f401389360042007c02f002609f4007402f8106078c025402b8a3a08e2014c0010052015439f402980020ecc1dc8744802f005c260402385420d84011402780161972011c399005d00863288005007e002a00fc0051449007600e800b0ca5007600080050e51005e121835880130024005864e8013000439280058022000c00f8043000a121c00b4005808609e40c78003003e001414380270036094c0048189030a081c24388bd118213e441a877f173222ea004c04304f2007c0a2818f0006007c00282870042009c00d82510a5218440048ab715da0674506801d13cd0086021801f004e063c0018583008208d200fc01b004209040c88199004e063c00f85e109b62afc0fe85e2803f000c143801b004209040c98199003e14b458440218042006c1288003050e14a456a40218046006c12880290c4a067c013801b031e000c01085e1050e022c110809b04f215ac11d40218042063c02640238046007c00d8251000614a2011c9d5004e063c0018022804f004400d82510056195c2438659082a05cc0218661004e122432883b70062196a015c4430032006c128818f000600441258655090e130c089821109121984162865105b60edc0158cd316fe034414683c708c5010e014800b0c49010613c82208053063c020400b8022002c2bc837f005a006c12680110f8e12243db83b707921ed402283270085002e00d824d0f861f1c00584550f81002e016801b049a00443e384890f6e00a40058bd50f6900a600d824d002200a424487b68053006c12687c7005a006c12683c90f920edc021832b0f710096142822f093a0094014404386d20832020c00318e100fe0008726803f007c4f8819715a900ce1bf8010806330ac1308202805b00640018c69004e00643dd402780321954000801b003225e200dc01900061fb401680030066009c01f849d0062120400d80430ebe0da41db843f00921f9c02083850d5a15c4345404180061d7c21f836909021ebc0b88151186a2f1c256853f01ae037c2868c1f06b1006e0218011007e009c019802d0032000c1b4801b08ce130c5a6804104d601c410c87e7075a0f7a020c547076e0da41a68481093a148c03d84f108620afc09c86ad025e01643f583c1171a155c19583d1070e2aac0fb854100a60d5a00dc03f0066006c01dc4870021006e240800300761fd43f8843700a2006a01dc0410076000400187ae8083000c3fa80410fe100ee0018718804f00cc0168003004e00fc01d80a318ae0c6c3f387af06de011c3f483b714de015c29a80d7175100fe00187f8807700fc01380030076120c24287e7070a1eba01fc0030fc900ee0088033005a000c01d80d701ce013c01f80030f5e00441db80570fa61f9a02bcc8d14dd013e001802d0076039c013803304220e143af87e70882011c3f4804980e2019a023c489002100ee01d80438022000c01fc4890fd100ee0088033005a000c1b483b7079e15542ab85350a821f4c3f3806f176d009e00887d317c200cc01680030fca1f9c35687f909060284097849d004e08443d780c518e1009e3568571004e1d7a01ac7d3002100ce1c880030fd500c600187ee805b000c31440198702004600c80108057044c4ea4029890210dc2c5402788821b8200cc0010031009622b8b470ace2e94120803080470a3c031401f833206944eb4015802a0066001803a802b04b400180e701be02345b7801f009628ac1bd801381a2033c03485988023000c614400d80522f42005c361076e0e641938c1d0a8616bc2da85350ab2034c5db40098c22083c32e40078e32030439340038922123c01980030b3a089c054800700260032003c0090066000c245838511fe089c00383850932163c29a805b013a0004030802c801300cc001859d044e02a400680130066000c245838511fe00cc00080030b3a089c245800d063608440518869004e088404e838508ba0cf4667800915e20e7c09e400998da1dfc45e843b0012008a001c033000200d41088003013a002c00a8011000e006400980ad058a0a84012831f015d009660581f50085006601a80330016000c108814d002a004400c80011816001c23f809d004a173c24e8057012e) (ReplayFast.packedGroup 0 0x2002c00180330032)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17349 : (runProg 6 (evenMask 217) (s17349,get4 s17349 0) p17349).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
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
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 33] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h64 h69 h76 h89 h93 h96 h100 h104 h109 h116 h117 h123 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s17349 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z5464,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u71 Z1167 71),Z6908,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2623,(R Z4753 u76 76)⟩,⟨⟨(R u7 Z339 7),(R (R Z5618 u32 32) u96 96),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1566,(R Z7395 u116 116),Z1566,Z1566⟩,(R u62 (R u57 Z2970 57) 62),(R (R Z4876 u76 76) u109 109)⟩,⟨⟨Z664,(R (R Z5764 u109 109) u117 117),Z664,Z664⟩,⟨(R u7 Z1996 7),Z7682,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3525,Z5049⟩,⟨⟨Z950,(R Z5856 u127 127),Z950,Z950⟩,(R u100 Z2285 100),Z3828,(R (R (R Z5246 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5504 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1230 u96 96),Z7064,(R Z1230 u96 96),(R Z1230 u96 96)⟩,Z2681,(R (R Z4783 u76 76) u127 127)⟩,⟨⟨Z453,(R (R Z5635 u32 32) u96 96),Z453,Z453⟩,⟨Z1712,Z7460,Z1712,Z1712⟩,(R u62 (R u57 Z3130 57) 62),Z4919⟩,⟨⟨(R u71 Z736 71),(R Z5784 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z7783,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,Z3613,(R Z5113 u93 93)⟩,⟨⟨(R u28 Z987 28),Z6043,(R u28 Z987 28),(R u28 Z987 28)⟩,(R u62 Z2367 62),Z3875,Z5301⟩⟩,⟨⟨⟨Z162,(R Z5545 u93 93),Z162,Z162⟩,⟨(R u28 Z1346 28),Z7224,(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R u62 Z2792 62),(R (R Z4816 u76 76) u93 93)⟩,⟨⟨Z503,(R (R (R Z5652 u32 32) u96 96) u127 127),Z503,Z503⟩,⟨(R Z1788 u36 36),Z7569,(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R Z3234 u59 59) u64 64),(R (R (R Z4983 u32 32) u96 96) u109 109)⟩,⟨⟨(R u1 Z823 1),Z5809,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2177,Z3719,Z5163⟩,⟨⟨(R (R (R Z1073 u69 69) u93 93) u117 117),Z6739,(R (R (R Z1073 u69 69) u93 93) u117 117),(R (R (R Z1073 u69 69) u93 93) u117 117)⟩,(R (R Z2448 u109 109) u127 127),(R (R Z4262 u32 32) u96 96),(R (R (R Z5348 u32 32) u96 96) u117 117)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R (R Z5602 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1449,(R Z7305 u116 116),Z1449,Z1449⟩,(R (R Z2875 u117 117) u127 127),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127)⟩,⟨⟨(R u28 Z560 28),(R Z5739 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R u100 Z1868 100) u116 116),(R Z7621 u116 116),(R (R u100 Z1868 100) u116 116),(R (R u100 Z1868 100) u116 116)⟩,Z3388,Z5014⟩,⟨⟨Z901,(R (R Z5837 u109 109) u127 127),Z901,Z901⟩,Z2243,Z3778,Z5216⟩,⟨⟨Z1124,(R Z6816 u116 116),Z1124,Z1124⟩,(R u57 Z2518 57),(R Z4590 u109 109),(R Z5428 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5471,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z1175 71),Z6942,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u123 Z2657 123),(R Z4766 u76 76)⟩,⟨⟨(R u71 Z365 71),(R (R Z5622 u32 32) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1602 u93 93) u96 96) u127 127),Z7419,(R (R (R Z1602 u93 93) u96 96) u127 127),(R (R (R Z1602 u93 93) u96 96) u127 127)⟩,(R u123 (R u121 Z3047 121) 123),(R Z4883 u76 76)⟩,⟨⟨Z689,(R Z5770 u117 117),Z689,Z689⟩,⟨(R u104 (R u71 Z2012 71) 104),(R Z7703 u116 116),(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3545,(R Z5056 u127 127)⟩,⟨⟨Z967,Z5860,Z967,Z967⟩,Z2318,Z3835,(R Z5264 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5512 u32 32) u93 93) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u57 Z1242 57),Z7137,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2741,(R (R (R Z4800 u32 32) u76 76) u96 96)⟩,⟨⟨Z472,(R (R (R Z5639 u32 32) u96 96) u117 117),Z472,Z472⟩,⟨(R u100 Z1741 100),(R Z7484 u116 116),(R u100 Z1741 100),(R u100 Z1741 100)⟩,(R u62 Z3192 62),Z4935⟩,⟨⟨(R u71 Z749 71),(R Z5788 u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u57 Z2089 57),(R Z7794 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3645,(R (R (R Z5119 u32 32) u96 96) u109 109)⟩,⟨⟨Z999,Z6175,Z999,Z999⟩,(R u126 Z2390 126),Z3879,(R Z5308 u117 117)⟩⟩,⟨⟨⟨(R u100 Z183 100),(R (R Z5564 u93 93) u109 109),(R u100 Z183 100),(R u100 Z183 100)⟩,⟨(R (R Z1388 u89 89) u92 92),Z7264,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,(R u126 Z2815 126),(R (R Z4824 u76 76) u93 93)⟩,⟨⟨Z531,Z5712,Z531,Z531⟩,⟨(R u100 Z1794 100),Z7584,(R u100 Z1794 100),(R u100 Z1794 100)⟩,(R (R Z3315 u96 96) u127 127),(R (R (R Z4987 u32 32) u96 96) u117 117)⟩,⟨⟨(R u65 Z849 65),Z5814,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2187 u105 105) u122 122),Z3737,Z5180⟩,⟨⟨Z1077,Z6761,Z1077,Z1077⟩,Z2454,Z4350,(R Z5365 u109 109)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5606 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1470,(R Z7330 u116 116),Z1470,Z1470⟩,(R (R Z2899 u40 40) u64 64),(R Z4861 u76 76)⟩,⟨⟨(R u28 Z566 28),Z5745,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1920 u69 69) u117 117),Z7631,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,Z3454,Z5018⟩,⟨⟨Z905,(R Z5843 u117 117),Z905,Z905⟩,Z2249,Z3786,(R (R (R Z5222 u32 32) u93 93) u96 96)⟩,⟨⟨(R u7 Z1132 7),Z6835,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2581,(R Z4734 u76 76),(R (R Z5434 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5491,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1198,Z7002,Z1198,Z1198⟩,Z2667,(R (R (R Z4771 u32 32) u76 76) u96 96)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1659,Z7430,Z1659,Z1659⟩,(R u123 (R u121 Z3060 121) 123),(R (R Z4888 u76 76) u127 127)⟩,⟨⟨Z705,(R Z5775 u117 117),Z705,Z705⟩,⟨(R u104 (R u100 Z2057 100) 104),(R Z7732 u116 116),(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,Z3589,Z5070⟩,⟨⟨(R u28 Z972 28),Z5866,(R u28 Z972 28),(R u28 Z972 28)⟩,(R u62 Z2351 62),Z3860,Z5271⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1313,Z7144,Z1313,Z1313⟩,(R u62 Z2777 62),(R Z4806 u76 76)⟩,⟨⟨Z484,(R (R (R Z5643 u32 32) u96 96) u117 117),Z484,Z484⟩,⟨(R u100 Z1750 100),Z7490,(R u100 Z1750 100),(R u100 Z1750 100)⟩,(R u126 Z3202 126),Z4956⟩,⟨⟨Z776,Z5796,Z776,Z776⟩,⟨Z2145,(R Z7830 u116 116),Z2145,Z2145⟩,Z3668,(R (R (R Z5123 u32 32) u96 96) u117 117)⟩,⟨⟨(R (R Z1020 u92 92) u116 116),Z6521,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,Z2401,Z3883,(R (R (R Z5327 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5580 u93 93) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1402 28),Z7291,(R u28 Z1402 28),(R u28 Z1402 28)⟩,Z2825,(R (R (R Z4829 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z544 u76 76),(R Z5716 u127 127),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u100 Z1848 100),Z7601,(R u100 Z1848 100),(R u100 Z1848 100)⟩,Z3335,(R Z5004 u109 109)⟩,⟨⟨Z882,(R (R Z5819 u109 109) u117 117),Z882,Z882⟩,Z2196,Z3756,(R Z5188 u117 117)⟩,⟨⟨Z1082,(R Z6804 u116 116),Z1082,Z1082⟩,(R (R Z2479 u40 40) u64 64),(R (R Z4434 u32 32) u96 96),(R Z5382 u109 109)⟩⟩,⟨⟨⟨(R u71 Z328 71),(R (R Z5610 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u62 Z1510 62),Z7367,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R Z2926 u116 116),(R (R Z4867 u76 76) u127 127)⟩,⟨⟨(R (R Z646 u69 69) u93 93),Z5750,(R (R Z646 u69 69) u93 93),(R (R Z646 u69 69) u93 93)⟩,⟨(R u104 Z1953 104),Z7642,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3489,(R Z5029 u109 109)⟩,⟨⟨Z921,(R Z5847 u117 117),Z921,Z921⟩,Z2258,Z3803,(R (R Z5237 u32 32) u96 96)⟩,⟨⟨(R u7 Z1141 7),(R Z6854 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R Z2607 u113 113) u116 116) u122 122),(R Z4741 u76 76),(R (R Z5438 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5497,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1215,Z7031,Z1215,Z1215⟩,Z2673,(R Z4777 u76 76)⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u65 Z1689 65),Z7454,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R Z3092 u59 59) u64 64),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u7 Z716 7),Z5780,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z7776,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,Z3596,(R (R Z5089 u32 32) u96 96)⟩,⟨⟨(R u28 Z979 28),(R (R Z5870 u117 117) u127 127),(R u28 Z979 28),(R u28 Z979 28)⟩,(R u62 Z2360 62),Z3866,Z5279⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5537 u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z7199,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,(R u62 Z2786 62),(R Z4810 u76 76)⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5647 u32 32) u96 96) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1755,(R Z7520 u116 116),Z1755,Z1755⟩,(R u126 Z3209 126),(R (R Z4978 u93 93) u127 127)⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z5801 u127 127),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z2160,(R Z7849 u116 116),Z2160,Z2160⟩,Z3712,Z5145⟩,⟨⟨Z1032,Z6705,Z1032,Z1032⟩,Z2413,(R (R (R Z3998 u32 32) u76 76) u96 96),(R (R (R Z5344 u32 32) u96 96) u109 109)⟩⟩,⟨⟨⟨Z293,(R (R Z5598 u32 32) u96 96),Z293,Z293⟩,⟨(R u28 Z1409 28),Z7299,(R u28 Z1409 28),(R u28 Z1409 28)⟩,Z2836,(R (R (R Z4833 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z554 28),Z5733,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u104 (R u100 Z1855 100) 104),(R Z7610 u116 116),(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,Z3352,(R Z5008 u117 117)⟩,⟨⟨Z894,(R (R Z5828 u109 109) u117 117),Z894,Z894⟩,(R Z2212 u59 59),Z3762,(R (R Z5195 u32 32) u96 96)⟩,⟨⟨Z1101,Z6811,Z1101,Z1101⟩,(R u104 Z2498 104),(R (R (R Z4454 u32 32) u96 96) u117 117),(R (R Z5396 u109 109) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5614 u32 32) u96 96),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u126 Z1544 126),Z7380,(R u126 Z1544 126),(R u126 Z1544 126)⟩,(R u57 Z2946 57),(R Z4871 u76 76)⟩,⟨⟨Z653,Z5758,Z653,Z653⟩,⟨(R u7 Z1990 7),(R Z7658 u116 116),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3505,Z5040⟩,⟨⟨Z942,(R Z5851 u127 127),Z942,Z942⟩,(R u100 Z2273 100),Z3824,(R (R Z5242 u32 32) u96 96)⟩,⟨⟨(R u71 Z1158 71),Z6878,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R (R Z2612 u116 116) u122 122),(R Z4746 u76 76),(R (R (R Z5442 u32 32) u96 96) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5465 u109 109),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u71 Z1171 71),Z6923,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2632,(R (R (R Z4755 u32 32) u76 76) u96 96)⟩,⟨⟨(R u7 Z342 7),(R (R Z5619 u32 32) u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1568,Z7411,Z1568,Z1568⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4877 u76 76) u109 109)⟩,⟨⟨Z675,(R Z5766 u109 109),Z675,Z675⟩,⟨(R u7 Z1997 7),(R Z7683 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3527,(R Z5050 u127 127)⟩,⟨⟨Z952,(R Z5857 u117 117),Z952,Z952⟩,(R Z2291 u76 76),Z3829,Z5258⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1232 u96 96),Z7073,(R Z1232 u96 96),(R Z1232 u96 96)⟩,Z2684,(R (R Z4785 u76 76) u93 93)⟩,⟨⟨Z456,(R (R Z5636 u32 32) u96 96),Z456,Z456⟩,⟨Z1729,Z7470,Z1729,Z1729⟩,(R u62 (R u57 Z3131 57) 62),(R (R Z4924 u32 32) u96 96)⟩,⟨⟨(R u71 Z740 71),(R (R Z5785 u117 117) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u104 (R u100 Z2075 100) 104),Z7791,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,Z3620,(R (R Z5116 u32 32) u96 96)⟩,⟨⟨(R u28 Z988 28),Z6065,(R u28 Z988 28),(R u28 Z988 28)⟩,(R u62 Z2368 62),Z3876,(R Z5303 u117 117)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z5547 u93 93) u117 117),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u28 Z1347 28),Z7261,(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R u126 Z2809 126),(R (R Z4817 u76 76) u93 93)⟩,⟨⟨Z514,(R Z5709 u109 109),Z514,Z514⟩,⟨(R Z1789 u36 36),Z7574,(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R u126 Z3301 126),(R (R Z4984 u32 32) u96 96)⟩,⟨⟨(R u1 Z828 1),(R Z5810 u127 127),(R u1 Z828 1),(R u1 Z828 1)⟩,(R (R Z2183 u105 105) u122 122),Z3722,(R Z5164 u127 127)⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),Z6749,(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,(R (R Z2450 u109 109) u127 127),(R (R Z4317 u32 32) u96 96),(R (R Z5349 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5603 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1458,Z7323,Z1458,Z1458⟩,(R Z2876 u127 127),(R Z4853 u76 76)⟩,⟨⟨(R u28 Z562 28),Z5740,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1879,Z7627,Z1879,Z1879⟩,Z3390,Z5015⟩,⟨⟨Z902,Z5840,Z902,Z902⟩,Z2245,Z3780,(R Z5218 u117 117)⟩,⟨⟨Z1125,Z6817,Z1125,Z1125⟩,Z2560,Z4602,(R (R Z5430 u93 93) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5479,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1182,Z6962,Z1182,Z1182⟩,Z2658,(R Z4768 u76 76)⟩,⟨⟨(R u71 Z366 71),(R (R Z5623 u32 32) u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1603 u93 93) u96 96) u127 127),Z7420,(R (R (R Z1603 u93 93) u96 96) u127 127),(R (R (R Z1603 u93 93) u96 96) u127 127)⟩,(R u123 (R u121 Z3048 121) 123),(R Z4884 u76 76)⟩,⟨⟨Z699,Z5771,Z699,Z699⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7704,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3566,Z5058⟩,⟨⟨Z968,(R Z5861 u127 127),Z968,Z968⟩,Z2320,Z3854,Z5265⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5514 u32 32) u93 93) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),Z7141,(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2744,(R Z4802 u76 76)⟩,⟨⟨Z473,(R (R Z5640 u32 32) u96 96),Z473,Z473⟩,⟨Z1743,(R Z7486 u116 116),Z1743,Z1743⟩,(R u62 Z3193 62),(R (R Z4939 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),(R Z5790 u109 109),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u57 Z2095 57),Z7795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3649,(R (R Z5120 u32 32) u96 96)⟩,⟨⟨Z1008,Z6313,Z1008,Z1008⟩,(R u126 Z2391 126),Z3880,Z5310⟩⟩,⟨⟨⟨(R u100 Z186 100),(R Z5574 u93 93),(R u100 Z186 100),(R u100 Z186 100)⟩,⟨(R u28 Z1396 28),(R Z7276 u116 116),(R u28 Z1396 28),(R u28 Z1396 28)⟩,(R u126 Z2816 126),(R (R (R Z4825 u76 76) u93 93) u127 127)⟩,⟨⟨(R Z540 u76 76),(R Z5713 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u100 Z1799 100),(R Z7586 u116 116),(R u100 Z1799 100),(R u100 Z1799 100)⟩,Z3326,(R (R Z4989 u32 32) u96 96)⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z5816 u127 127),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R Z2188 u122 122),Z3738,Z5181⟩,⟨⟨Z1078,Z6784,Z1078,Z1078⟩,Z2455,(R (R (R Z4370 u32 32) u93 93) u96 96),Z5366⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R (R Z5607 u32 32) u96 96) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1500,(R Z7341 u116 116),Z1500,Z1500⟩,(R Z2900 u64 64),(R Z4863 u76 76)⟩,⟨⟨Z599,(R Z5746 u127 127),Z599,Z599⟩,⟨(R (R (R Z1921 u69 69) u109 109) u117 117),(R Z7632 u116 116),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R Z1921 u69 69) u109 109) u117 117)⟩,Z3456,Z5019⟩,⟨⟨Z908,Z5844,Z908,Z908⟩,Z2252,Z3787,(R Z5233 u93 93)⟩,⟨⟨(R u7 Z1135 7),(R Z6837 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2582,(R Z4736 u76 76),(R (R (R Z5435 u32 32) u96 96) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z5492,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1201,Z7005,Z1201,Z1201⟩,Z2668,(R Z4774 u76 76)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u1 Z1663 1),Z7431,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R u123 Z3069 123) u127 127),(R Z4892 u76 76)⟩,⟨⟨(R u7 Z707 7),Z5776,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z7773,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,Z3591,(R (R Z5075 u32 32) u96 96)⟩,⟨⟨(R u28 Z975 28),(R Z5867 u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,(R u62 Z2354 62),Z3861,(R Z5273 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5518 u32 32) u93 93) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1331,(R Z7168 u116 116),Z1331,Z1331⟩,(R u62 Z2780 62),(R Z4807 u76 76)⟩,⟨⟨Z485,(R (R Z5644 u32 32) u96 96),Z485,Z485⟩,⟨(R u100 Z1752 100),Z7492,(R u100 Z1752 100),(R u100 Z1752 100)⟩,(R u126 Z3203 126),Z4959⟩,⟨⟨(R Z783 u32 32),Z5797,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2151,Z7831,Z2151,Z2151⟩,Z3707,(R (R Z5124 u32 32) u96 96)⟩,⟨⟨(R (R Z1021 u92 92) u116 116),Z6589,(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,Z2402,Z3884,(R (R Z5341 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5582 u93 93) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1403 28),(R Z7292 u116 116),(R u28 Z1403 28),(R u28 Z1403 28)⟩,Z2826,(R (R (R (R Z4830 u32 32) u76 76) u96 96) u109 109)⟩,⟨⟨Z547,(R Z5721 u117 117),Z547,Z547⟩,⟨(R u104 (R u100 Z1849 100) 104),Z7602,(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,Z3337,Z5005⟩,⟨⟨Z885,(R Z5821 u109 109),Z885,Z885⟩,Z2198,Z3758,(R (R Z5189 u117 117) u127 127)⟩,⟨⟨Z1084,Z6806,Z1084,Z1084⟩,(R (R Z2480 u40 40) u64 64),(R (R Z4442 u32 32) u96 96),Z5383⟩⟩,⟨⟨⟨(R u71 Z329 71),(R (R Z5611 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u62 Z1518 62),(R Z7368 u116 116),(R u62 Z1518 62),(R u62 Z1518 62)⟩,(R u57 Z2942 57),(R (R Z4868 u76 76) u109 109)⟩,⟨⟨(R (R (R Z649 u69 69) u93 93) u109 109),(R Z5752 u127 127),(R (R (R Z649 u69 69) u93 93) u109 109),(R (R (R Z649 u69 69) u93 93) u109 109)⟩,⟨Z1960,Z7653,Z1960,Z1960⟩,Z3500,Z5036⟩,⟨⟨Z926,(R Z5848 u117 117),Z926,Z926⟩,Z2261,Z3805,(R (R Z5238 u32 32) u96 96)⟩,⟨⟨(R u7 Z1143 7),Z6855,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R Z2608 u113 113) u116 116) u122 122),(R Z4742 u76 76),(R (R (R Z5439 u32 32) u96 96) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5501,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1221,Z7038,Z1221,Z1221⟩,Z2675,(R Z4778 u76 76)⟩,⟨⟨(R u65 Z424 65),(R (R Z5632 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1692 65),Z7457,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z3123 u92 92) u116 116) u122 122),(R Z4901 u76 76)⟩,⟨⟨(R u7 Z719 7),Z5781,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z7778,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,Z3609,Z5092⟩,⟨⟨(R u28 Z981 28),(R (R Z5871 u117 117) u127 127),(R u28 Z981 28),(R u28 Z981 28)⟩,(R u62 Z2362 62),Z3868,Z5296⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5541 u93 93) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1340 u92 92) u122 122),Z7202,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,(R u62 Z2787 62),(R Z4811 u76 76)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5648 u32 32) u96 96) u117 117),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1763,Z7535,Z1763,Z1763⟩,(R u126 (R (R Z3210 u122 122) u125 125) 126),(R (R Z4980 u32 32) u96 96)⟩,⟨⟨(R (R Z809 u76 76) u96 96),Z5802,(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨Z2161,Z7850,Z2161,Z2161⟩,Z3713,Z5150⟩,⟨⟨Z1044,Z6722,Z1044,Z1044⟩,Z2415,(R (R (R Z3999 u32 32) u76 76) u96 96),(R (R Z5345 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5599 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u28 Z1410 28),Z7300,(R u28 Z1410 28),(R u28 Z1410 28)⟩,Z2848,(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117)⟩,⟨⟨(R u28 Z556 28),(R Z5734 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u104 (R u100 Z1857 100) 104),Z7614,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,Z3382,Z5009⟩,⟨⟨Z895,(R (R Z5831 u109 109) u127 127),Z895,Z895⟩,Z2222,Z3763,Z5197⟩,⟨⟨Z1102,Z6812,Z1102,Z1102⟩,Z2499,(R (R Z4462 u32 32) u96 96),(R Z5402 u127 127)⟩⟩,⟨⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z5615 u32 32) u96 96),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u126 Z1545 126),(R Z7381 u116 116),(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u57 Z2947 57),(R Z4873 u76 76)⟩,⟨⟨Z654,Z5759,Z654,Z654⟩,⟨(R u7 Z1992 7),Z7659,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3506,(R Z5041 u127 127)⟩,⟨⟨Z945,(R Z5852 u127 127),Z945,Z945⟩,(R u100 Z2276 100),Z3825,(R (R (R Z5243 u32 32) u96 96) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R Z6883 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2613,(R (R Z4747 u76 76) u117 117),Z5454⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z5466,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z1172 71),Z6928,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R Z2634 u59 59),(R Z4758 u76 76)⟩,⟨⟨(R u71 Z361 71),(R (R Z5620 u32 32) u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1574 u32 32),Z7414,(R Z1574 u32 32),(R Z1574 u32 32)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4881 u76 76) u109 109)⟩,⟨⟨Z677,Z5768,Z677,Z677⟩,⟨(R u104 (R u71 Z2007 71) 104),Z7686,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3530,(R Z5052 u117 117)⟩,⟨⟨Z964,(R Z5858 u117 117),Z964,Z964⟩,Z2306,Z3830,Z5262⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5510 u32 32) u93 93) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1233 u96 96),Z7078,(R Z1233 u96 96),(R Z1233 u96 96)⟩,Z2735,(R (R (R Z4786 u32 32) u76 76) u96 96)⟩,⟨⟨Z459,(R (R (R Z5637 u32 32) u96 96) u127 127),Z459,Z459⟩,⟨(R u100 Z1739 100),(R Z7472 u116 116),(R u100 Z1739 100),(R u100 Z1739 100)⟩,(R u62 Z3182 62),Z4931⟩,⟨⟨(R u71 Z742 71),Z5786,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u104 Z2080 104),(R Z7792 u116 116),(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3642,(R (R Z5117 u32 32) u96 96)⟩,⟨⟨(R u28 Z990 28),Z6067,(R u28 Z990 28),(R u28 Z990 28)⟩,(R u126 Z2386 126),Z3877,Z5305⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z5549 u93 93),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u28 Z1349 28),Z7262,(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R u126 Z2812 126),(R (R Z4819 u76 76) u93 93)⟩,⟨⟨Z515,Z5710,Z515,Z515⟩,⟨Z1791,(R Z7576 u116 116),Z1791,Z1791⟩,(R u126 Z3302 126),(R (R Z4985 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),(R Z5812 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2185 u105 105) u122 122),Z3733,(R Z5177 u127 127)⟩,⟨⟨(R (R (R Z1075 u69 69) u93 93) u117 117),Z6755,(R (R (R Z1075 u69 69) u93 93) u117 117),(R (R (R Z1075 u69 69) u93 93) u117 117)⟩,(R (R Z2451 u109 109) u127 127),(R (R Z4318 u32 32) u96 96),(R (R Z5350 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 Z317 7),(R (R (R Z5604 u32 32) u96 96) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1461,Z7328,Z1461,Z1461⟩,(R (R Z2877 u117 117) u127 127),(R Z4857 u76 76)⟩,⟨⟨(R u28 Z563 28),Z5741,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨Z1894,(R Z7628 u116 116),Z1894,Z1894⟩,Z3413,Z5016⟩,⟨⟨Z903,Z5841,Z903,Z903⟩,Z2246,Z3782,Z5219⟩,⟨⟨Z1127,(R Z6827 u116 116),Z1127,Z1127⟩,Z2563,Z4654,(R (R Z5432 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5481 u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1194,Z6983,Z1194,Z1194⟩,(R u123 Z2659 123),(R Z4769 u76 76)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5624 u32 32) u96 96) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z7421 u116 116),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,(R u123 (R u121 Z3058 121) 123),(R Z4886 u76 76)⟩,⟨⟨Z700,Z5772,Z700,Z700⟩,⟨(R u71 Z2019 71),Z7708,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3570,(R (R Z5060 u32 32) u96 96)⟩,⟨⟨Z969,(R Z5862 u127 127),Z969,Z969⟩,Z2321,Z3858,Z5266⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1288,Z7142,Z1288,Z1288⟩,Z2772,(R Z4803 u76 76)⟩,⟨⟨Z476,(R (R Z5641 u32 32) u96 96),Z476,Z476⟩,⟨Z1744,Z7487,Z1744,Z1744⟩,(R (R u62 Z3194 62) u64 64),(R (R Z4953 u32 32) u96 96)⟩,⟨⟨Z758,(R Z5791 u109 109),Z758,Z758⟩,⟨Z2136,(R Z7796 u116 116),Z2136,Z2136⟩,Z3651,(R (R Z5121 u32 32) u96 96)⟩,⟨⟨(R (R Z1018 u92 92) u116 116),Z6315,(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,(R u126 Z2393 126),Z3881,(R Z5312 u127 127)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R Z5575 u93 93),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u28 Z1397 28),Z7287,(R u28 Z1397 28),(R u28 Z1397 28)⟩,(R u126 Z2818 126),(R (R (R Z4827 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z541 u76 76),Z5714,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨Z1817,Z7597,Z1817,Z1817⟩,Z3328,(R (R (R Z4990 u32 32) u96 96) u127 127)⟩,⟨⟨Z864,(R Z5817 u109 109),Z864,Z864⟩,Z2189,Z3739,Z5184⟩,⟨⟨Z1079,Z6789,Z1079,Z1079⟩,(R (R Z2475 u40 40) u64 64),(R (R Z4426 u32 32) u96 96),Z5370⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z5608 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u62 Z1507 62),Z7350,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R Z2904 u40 40) u64 64),(R Z4865 u76 76)⟩,⟨⟨Z609,(R Z5747 u117 117),Z609,Z609⟩,⟨Z1924,Z7634,Z1924,Z1924⟩,Z3458,(R Z5020 u127 127)⟩,⟨⟨Z910,Z5845,Z910,Z910⟩,Z2254,Z3789,(R (R Z5234 u93 93) u127 127)⟩,⟨⟨(R u7 Z1137 7),Z6852,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2585,(R (R Z4737 u76 76) u93 93),(R (R Z5436 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5495 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1203 u32 32),(R Z7007 u116 116),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2670,(R Z4775 u76 76)⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1666 1),(R Z7432 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z3071,(R (R Z4893 u76 76) u127 127)⟩,⟨⟨(R u7 Z713 7),Z5777,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z7774 u116 116),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,Z3593,Z5078⟩,⟨⟨Z977,(R Z5868 u127 127),Z977,Z977⟩,(R u62 Z2356 62),Z3862,Z5275⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5519 u32 32) u93 93) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z7193,(R (R (R Z1336 u89 89) u92 92) u122 122),(R (R (R Z1336 u89 89) u92 92) u122 122)⟩,(R u62 Z2781 62),(R Z4808 u76 76)⟩,⟨⟨Z486,(R (R Z5645 u32 32) u96 96),Z486,Z486⟩,⟨(R u100 Z1753 100),(R Z7499 u116 116),(R u100 Z1753 100),(R u100 Z1753 100)⟩,(R u126 Z3207 126),(R (R (R Z4966 u32 32) u93 93) u96 96)⟩,⟨⟨Z788,Z5799,Z788,Z788⟩,⟨Z2157,(R Z7832 u116 116),Z2157,Z2157⟩,Z3708,(R (R Z5125 u32 32) u96 96)⟩,⟨⟨(R (R Z1022 u92 92) u116 116),Z6597,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,Z2404,Z3885,(R (R Z5342 u32 32) u96 96)⟩⟩,⟨⟨⟨Z267,(R Z5584 u93 93),Z267,Z267⟩,⟨(R u28 Z1404 28),Z7294,(R u28 Z1404 28),(R u28 Z1404 28)⟩,Z2827,(R (R (R Z4831 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z549 28),(R Z5725 u109 109),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u104 (R u100 Z1851 100) 104),(R Z7603 u116 116),(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,Z3341,Z5006⟩,⟨⟨Z891,(R Z5826 u109 109),Z891,Z891⟩,Z2207,Z3759,Z5190⟩,⟨⟨Z1087,Z6807,Z1087,Z1087⟩,Z2487,(R (R Z4446 u32 32) u96 96),(R Z5389 u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5612 u32 32) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u62 Z1519 62),Z7374,(R u62 Z1519 62),(R u62 Z1519 62)⟩,(R u57 Z2943 57),(R Z4869 u76 76)⟩,⟨⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R Z5753 u109 109),(R (R (R Z650 u69 69) u93 93) u109 109),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R u104 Z1963 104),Z7656,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3501,Z5037⟩,⟨⟨Z938,(R (R Z5849 u117 117) u127 127),Z938,Z938⟩,Z2269,Z3806,(R (R Z5240 u32 32) u96 96)⟩,⟨⟨(R u7 Z1146 7),Z6868,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R (R Z2610 u113 113) u116 116) u122 122),(R Z4744 u76 76),(R (R Z5440 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),(R Z5502 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1227,Z7044,Z1227,Z1227⟩,Z2677,(R Z4781 u76 76)⟩,⟨⟨Z440,(R (R Z5633 u32 32) u96 96),Z440,Z440⟩,⟨(R u65 Z1698 65),Z7458,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4903 u76 76) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z5782 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u104 Z2070 104),Z7779,(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3610,(R Z5098 u117 117)⟩,⟨⟨(R u28 Z984 28),(R Z5872 u127 127),(R u28 Z984 28),(R u28 Z984 28)⟩,(R u62 Z2364 62),Z3873,(R Z5299 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5543 u93 93) u109 109),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1341,Z7206,Z1341,Z1341⟩,(R u62 Z2789 62),(R (R Z4812 u76 76) u127 127)⟩,⟨⟨(R Z490 u76 76),(R (R Z5650 u32 32) u96 96),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1765,Z7536,Z1765,Z1765⟩,(R (R Z3232 u59 59) u64 64),(R (R Z4981 u32 32) u96 96)⟩,⟨⟨(R (R Z810 u76 76) u96 96),(R Z5803 u117 117),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨Z2162,(R Z7851 u116 116),Z2162,Z2162⟩,Z3716,Z5155⟩,⟨⟨Z1046,Z6731,Z1046,Z1046⟩,Z2423,(R (R Z4138 u32 32) u96 96),(R (R Z5346 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R (R (R Z5600 u32 32) u96 96) u109 109),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u28 Z1414 28),Z7303,(R u28 Z1414 28),(R u28 Z1414 28)⟩,(R (R Z2872 u117 117) u127 127),(R (R (R Z4835 u32 32) u76 76) u96 96)⟩,⟨⟨Z557,Z5736,Z557,Z557⟩,⟨(R u100 Z1859 100),Z7615,(R u100 Z1859 100),(R u100 Z1859 100)⟩,Z3384,Z5010⟩,⟨⟨Z897,(R (R Z5833 u109 109) u117 117),Z897,Z897⟩,(R Z2237 u105 105),Z3775,Z5205⟩,⟨⟨Z1103,Z6814,Z1103,Z1103⟩,(R u57 Z2509 57),(R (R (R Z4466 u32 32) u96 96) u127 127),(R (R (R Z5418 u32 32) u93 93) u96 96)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u126 Z1546 126),Z7392,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R (R u57 Z2948 57) u59 59),(R Z4874 u76 76)⟩,⟨⟨Z657,(R Z5760 u127 127),Z657,Z657⟩,⟨(R u7 Z1993 7),Z7669,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3519,(R Z5043 u117 117)⟩,⟨⟨Z947,Z5854,Z947,Z947⟩,(R u100 Z2279 100),Z3826,(R (R Z5244 u32 32) u96 96)⟩,⟨⟨(R u71 Z1163 71),Z6892,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2619,(R Z4749 u76 76),Z5457⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z5467,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z1174 71),Z6937,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R Z2635 u59 59),(R Z4761 u76 76)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R Z5621 u32 32) u96 96) u117 117),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R (R (R Z1601 u93 93) u96 96) u127 127),Z7416,(R (R (R Z1601 u93 93) u96 96) u127 127),(R (R (R Z1601 u93 93) u96 96) u127 127)⟩,(R u123 (R u121 Z3046 121) 123),(R (R (R Z4882 u76 76) u109 109) u127 127)⟩,⟨⟨Z678,Z5769,Z678,Z678⟩,⟨(R u104 (R u71 Z2010 71) 104),Z7701,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3531,Z5054⟩,⟨⟨Z966,(R (R Z5859 u117 117) u127 127),Z966,Z966⟩,Z2316,Z3833,Z5263⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5511 u32 32) u93 93) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1234 u96 96),Z7109,(R Z1234 u96 96),(R Z1234 u96 96)⟩,Z2740,(R Z4790 u76 76)⟩,⟨⟨Z461,(R (R Z5638 u32 32) u96 96),Z461,Z461⟩,⟨(R u100 Z1740 100),Z7483,(R u100 Z1740 100),(R u100 Z1740 100)⟩,(R u62 Z3191 62),(R Z4933 u117 117)⟩,⟨⟨(R u71 Z745 71),(R Z5787 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u57 Z2086 57),Z7793,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3644,(R (R Z5118 u32 32) u96 96)⟩,⟨⟨Z997,Z6071,Z997,Z997⟩,(R u126 Z2388 126),Z3878,(R Z5307 u117 117)⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z5559 u93 93) u109 109),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u123 Z1387 123),(R Z7263 u116 116),(R u123 Z1387 123),(R u123 Z1387 123)⟩,(R u126 Z2813 126),(R (R Z4820 u76 76) u93 93)⟩,⟨⟨Z517,Z5711,Z517,Z517⟩,⟨(R u100 Z1793 100),Z7579,(R u100 Z1793 100),(R u100 Z1793 100)⟩,(R u126 Z3304 126),(R (R Z4986 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R (R Z5813 u117 117) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2186 u105 105) u122 122),Z3735,Z5178⟩,⟨⟨Z1076,Z6760,Z1076,Z1076⟩,(R Z2452 u127 127),(R (R Z4319 u32 32) u96 96),(R (R (R Z5351 u32 32) u96 96) u127 127)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R (R Z5605 u32 32) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1469,Z7329,Z1469,Z1469⟩,Z2878,(R Z4859 u76 76)⟩,⟨⟨(R u28 Z565 28),(R Z5743 u117 117),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1919 u69 69) u109 109),(R Z7630 u116 116),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩,Z3422,(R Z5017 u117 117)⟩,⟨⟨Z904,(R Z5842 u127 127),Z904,Z904⟩,Z2248,Z3784,(R Z5221 u127 127)⟩,⟨⟨Z1128,Z6830,Z1128,Z1128⟩,Z2576,(R Z4733 u76 76),(R (R Z5433 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5490 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1195,Z7001,Z1195,Z1195⟩,(R (R Z2662 u113 113) u116 116),(R (R Z4770 u76 76) u93 93)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1605 u93 93) u127 127),Z7427,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,(R u123 (R u121 Z3059 121) 123),(R Z4887 u76 76)⟩,⟨⟨Z702,(R Z5773 u127 127),Z702,Z702⟩,⟨(R u71 Z2022 71),Z7727,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3585,Z5062⟩,⟨⟨Z970,(R Z5864 u117 117),Z970,Z970⟩,Z2348,Z3859,Z5270⟩⟩,⟨⟨⟨Z87,(R (R (R Z5516 u32 32) u93 93) u96 96),Z87,Z87⟩,⟨(R u28 Z1299 28),(R Z7143 u116 116),(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u62 Z2774 62),(R Z4804 u76 76)⟩,⟨⟨Z483,(R (R (R Z5642 u32 32) u96 96) u127 127),Z483,Z483⟩,⟨(R u100 Z1749 100),(R Z7488 u116 116),(R u100 Z1749 100),(R u100 Z1749 100)⟩,(R u126 Z3201 126),Z4955⟩,⟨⟨Z771,(R Z5794 u109 109),Z771,Z771⟩,⟨Z2138,Z7827,Z2138,Z2138⟩,Z3663,(R (R Z5122 u32 32) u96 96)⟩,⟨⟨(R Z1019 u116 116),Z6457,(R Z1019 u116 116),(R Z1019 u116 116)⟩,(R u126 Z2394 126),Z3882,(R (R Z5314 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5579 u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1398 28),(R Z7288 u116 116),(R u28 Z1398 28),(R u28 Z1398 28)⟩,(R Z2821 u117 117),(R (R (R Z4828 u32 32) u76 76) u96 96)⟩,⟨⟨(R Z543 u76 76),Z5715,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z7598,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,Z3333,Z5002⟩,⟨⟨Z877,(R Z5818 u109 109),Z877,Z877⟩,Z2194,Z3753,Z5185⟩,⟨⟨Z1081,Z6793,Z1081,Z1081⟩,(R Z2477 u64 64),(R (R Z4430 u32 32) u96 96),Z5380⟩⟩,⟨⟨⟨(R u71 Z327 71),(R (R (R Z5609 u32 32) u96 96) u109 109),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u62 Z1509 62),Z7366,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R u104 Z2914 104),(R Z4866 u76 76)⟩,⟨⟨Z626,(R Z5748 u117 117),Z626,Z626⟩,⟨Z1931,(R Z7641 u116 116),Z1931,Z1931⟩,Z3469,Z5022⟩,⟨⟨Z915,(R Z5846 u127 127),Z915,Z915⟩,Z2255,Z3801,(R (R Z5236 u32 32) u96 96)⟩,⟨⟨(R u7 Z1139 7),Z6853,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2586,(R (R (R Z4738 u32 32) u76 76) u96 96),(R (R Z5437 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5496,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1209,Z7008,Z1209,Z1209⟩,Z2671,(R (R Z4776 u76 76) u109 109)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),Z7453,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u28 Z3091 28),(R Z4896 u76 76)⟩,⟨⟨(R u7 Z714 7),(R Z5779 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z7775,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,Z3595,(R Z5088 u93 93)⟩,⟨⟨(R u28 Z978 28),(R Z5869 u117 117),(R u28 Z978 28),(R u28 Z978 28)⟩,(R u62 Z2358 62),Z3863,(R Z5277 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z7198,(R (R (R Z1337 u89 89) u92 92) u122 122),(R (R (R Z1337 u89 89) u92 92) u122 122)⟩,(R u62 Z2783 62),(R (R Z4809 u76 76) u117 117)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5646 u32 32) u96 96) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u100 Z1754 100),Z7513,(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R u126 Z3208 126),(R Z4977 u93 93)⟩,⟨⟨(R (R Z805 u76 76) u96 96),Z5800,(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z2159,Z7837,Z2159,Z2159⟩,Z3710,(R (R (R Z5126 u32 32) u96 96) u127 127)⟩,⟨⟨Z1023,(R Z6695 u116 116),Z1023,Z1023⟩,Z2407,(R (R (R Z3997 u32 32) u76 76) u96 96),(R (R Z5343 u32 32) u96 96)⟩⟩,⟨⟨⟨Z290,(R (R Z5586 u93 93) u127 127),Z290,Z290⟩,⟨(R u28 Z1408 28),Z7298,(R u28 Z1408 28),(R u28 Z1408 28)⟩,Z2830,(R (R (R Z4832 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z552 28),(R Z5730 u109 109),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u100 Z1853 100),Z7604,(R u100 Z1853 100),(R u100 Z1853 100)⟩,Z3351,Z5007⟩,⟨⟨Z892,(R (R Z5827 u109 109) u127 127),Z892,Z892⟩,(R Z2210 u59 59),Z3760,(R Z5192 u127 127)⟩,⟨⟨Z1098,Z6809,Z1098,Z1098⟩,(R u104 Z2489 104),(R (R Z4450 u32 32) u96 96),(R Z5390 u109 109)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R (R Z5613 u32 32) u96 96) u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u62 Z1520 62),Z7379,(R u62 Z1520 62),(R u62 Z1520 62)⟩,(R u57 Z2945 57),(R Z4870 u76 76)⟩,⟨⟨(R (R (R Z651 u69 69) u93 93) u109 109),Z5754,(R (R (R Z651 u69 69) u93 93) u109 109),(R (R (R Z651 u69 69) u93 93) u109 109)⟩,⟨Z1975,Z7657,Z1975,Z1975⟩,Z3503,Z5039⟩,⟨⟨Z940,Z5850,Z940,Z940⟩,(R u100 Z2270 100),Z3823,(R (R Z5241 u32 32) u96 96)⟩,⟨⟨(R u7 Z1149 7),(R Z6872 u116 116),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R (R Z2611 u113 113) u122 122),(R Z4745 u76 76),(R (R Z5441 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z63 65),(R Z5503 u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1229 u96 96),Z7059,(R Z1229 u96 96),(R Z1229 u96 96)⟩,Z2679,(R Z4782 u76 76)⟩,⟨⟨Z452,(R (R (R Z5634 u32 32) u96 96) u117 117),Z452,Z452⟩,⟨(R (R Z1706 u105 105) u113 113),(R Z7459 u116 116),(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,(R u62 (R u57 Z3129 57) 62),(R (R Z4908 u32 32) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z5783 u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u104 (R u100 Z2073 100) 104),(R Z7780 u116 116),(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,Z3611,(R (R (R Z5102 u32 32) u93 93) u96 96)⟩,⟨⟨(R u28 Z985 28),Z6041,(R u28 Z985 28),(R u28 Z985 28)⟩,(R u62 Z2365 62),Z3874,Z5300⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5544 u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u28 Z1342 28),Z7223,(R u28 Z1342 28),(R u28 Z1342 28)⟩,(R u62 Z2790 62),(R (R (R (R Z4813 u32 32) u76 76) u93 93) u96 96)⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5651 u32 32) u96 96) u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1787 u36 36),(R Z7537 u116 116),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R Z3233 u59 59) u64 64),(R (R Z4982 u32 32) u96 96)⟩,⟨⟨Z811,(R Z5806 u127 127),Z811,Z811⟩,⟨Z2175,(R Z7852 u116 116),Z2175,Z2175⟩,Z3718,Z5158⟩,⟨⟨(R (R Z1070 u69 69) u93 93),Z6733,(R (R Z1070 u69 69) u93 93),(R (R Z1070 u69 69) u93 93)⟩,Z2434,(R (R Z4202 u32 32) u96 96),(R (R Z5347 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z296 u69 69),(R (R Z5601 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R u28 Z1419 28) u32 32),Z7304,(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,(R (R Z2873 u117 117) u127 127),(R (R (R Z4836 u32 32) u76 76) u96 96)⟩,⟨⟨(R u28 Z558 28),(R Z5737 u127 127),(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u104 (R u100 Z1862 100) 104),(R Z7616 u116 116),(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,Z3385,(R Z5011 u127 127)⟩,⟨⟨Z899,(R (R (R Z5834 u109 109) u117 117) u127 127),Z899,Z899⟩,Z2242,Z3776,(R (R Z5209 u32 32) u96 96)⟩,⟨⟨Z1123,Z6815,Z1123,Z1123⟩,(R u57 Z2512 57),Z4570,(R Z5425 u93 93)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1553,(R Z7393 u116 116),Z1553,Z1553⟩,(R u62 (R u57 Z2966 57) 62),(R (R Z4875 u76 76) u127 127)⟩,⟨⟨Z663,(R Z5761 u109 109),Z663,Z663⟩,⟨(R u7 Z1995 7),(R Z7671 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3522,Z5045⟩,⟨⟨Z948,Z5855,Z948,Z948⟩,(R u100 Z2282 100),Z3827,(R (R Z5245 u32 32) u96 96)⟩,⟨⟨(R u71 Z1165 71),Z6897,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2620,(R (R Z4750 u76 76) u127 127),Z5459⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17349 ok17349)
