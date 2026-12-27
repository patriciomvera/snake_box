import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s34553 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008900880973791243) (lf 7969849213937586257956) (lf 90117)) (node (lf 846773498580123788) (lf 7084387488397454164012) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 48933972254741) (lf 1008916274136842312) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147495) (lf 936849886958714892) (lf 8121147495) (lf 8121147495))) (node (node (lf 1543675923) (lf 1008892084880736284) (lf 101166881767472) (lf 1543675923)) (node (lf 136352328261814) (lf 105565599039546) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584816600607743361050) (lf 9150593983432754987092) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 7305703368091958116372) (lf 3293449) (lf 3293449))) (node (node (lf 85837127537679366701088780) (lf 1026906483658948636) (lf 936856481612562500) (lf 85837127537679366701088780)) (node (lf 869299194036617376) (lf 139653412798566) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025113761) (lf 134700510019610) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506491) (lf 7969759134248457289750) (lf 3506491) (lf 3506491))) (node (node (lf 1351717) (lf 900825483422728232) (lf 1351717) (lf 1351717)) (node (lf 5973286981) (lf 8486403096093294919738) (lf 5973286981) (lf 5973286981)) (node (lf 57731273269289) (lf 134704670769240) (lf 57731273269289) (lf 57731273269289)) (node (lf 3514795) (lf 7010501426313609642016) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 100060658843659) (lf 828759099599880230) (lf 172037)) (node (lf 35737416622121) (lf 9150449846254446313516) (lf 35737416622121) (lf 35737416622121)) (node (lf 9003002018649834291348) (lf 1117002666804428872) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2039929) (lf 5903633724897170210836) (lf 2039929) (lf 2039929))) (node (node (lf 117108525670533) (lf 100066027552796) (lf 1071953475720249392) (lf 117108525670533)) (node (lf 855786745484361882) (lf 123158187999296) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241869853) (lf 1035953265466703958) (lf 6241869853) (lf 6241869853)) (node (lf 3277079) (lf 7969876226739257507860) (lf 3277079) (lf 3277079))) (node (node (lf 103914386137229) (lf 9150566931048665137180) (lf 8781650087062056714310) (lf 103914386137229)) (node (lf 1613893) (lf 8265006136212335362102) (lf 1613893) (lf 1613893)) (node (lf 15369789635) (lf 1103489671851704356) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7453376400973216923670) (lf 3227973) (lf 3227973))) (node (node (lf 10846928735012546469922) (lf 116553870311464) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 50033081294923) (lf 1026922976333447226) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315693645) (lf 7969660049559096819724) (lf 7315693645) (lf 7315693645)) (node (lf 3309935) (lf 855785095008075808) (lf 3309935) (lf 3309935)))) (node (node (node (lf 106507) (lf 981890277923356683) (lf 7305766428382346068006) (lf 106507)) (node (lf 12550824099) (lf 1144008871808434220) (lf 12550824099) (lf 12550824099)) (node (lf 66526963769431) (lf 9372062992111659581512) (lf 66526963769431) (lf 66526963769431)) (node (lf 1711434936395595868) (lf 828747003763834900) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 5972877333) (lf 7822239228152575868956) (lf 999907981276201030) (lf 5972877333)) (node (lf 11732417495893935570990) (lf 14630469708) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 53332690034775) (lf 9150621013826612281444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211553) (lf 8191327227616722354196) (lf 3211553) (lf 3211553))) (node (node (lf 1826967) (lf 94563771711528) (lf 1826967) (lf 1826967)) (node (lf 125907571875973) (lf 1035927976699068470) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076771388835266596) (lf 1103503966308384816) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3178833) (lf 999881587628425238) (lf 3178833) (lf 3178833))) (node (node (lf 7046766629) (lf 136347495612456) (lf 7046766629) (lf 7046766629)) (node (lf 100344827939107644646129676) (lf 8265042170506912530496) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15973613744) (lf 7010456379322219577356) (lf 15973613744) (lf 15973613744)) (node (lf 3187075) (lf 7453376406470775062560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 647185) (lf 139646433148939) (lf 891813892698193962) (lf 647185)) (node (lf 135802102669463) (lf 9371972904725949218860) (lf 135802102669463) (lf 135802102669463)) (node (lf 136904298930389) (lf 1117015860944044108) (lf 136904298930389) (lf 136904298930389)) (node (lf 140204243140798) (lf 7969714097152671875092) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 12550643867) (lf 8486367050803601473564) (lf 7674737351848366751806) (lf 12550643867)) (node (lf 175926223028272) (lf 15435874390) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 134702523645972) (lf 1843297) (lf 1843297)) (node (lf 3391789) (lf 7231862349700968775702) (lf 3391789) (lf 3391789))) (node (node (lf 123708011454621) (lf 15435874344) (lf 123708011454621) (lf 123708011454621)) (node (lf 13423403202) (lf 9371981917422762115126) (lf 13423403202) (lf 13423403202)) (node (lf 127008828350631) (lf 1103496271069052996) (lf 127008828350631) (lf 127008828350631)) (node (lf 3391835) (lf 8781415875692177211418) (lf 3391835) (lf 3391835))) (node (node (lf 11068262641749675245580) (lf 109962706092076) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12396576851988690042896) (lf 1144019866924793920) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 7969732107153134878732) (lf 2007219) (lf 2007219)) (node (lf 837755296490422283) (lf 7969741127546529169444) (lf 837755296490422283) (lf 837755296490422283))))) (node (node (node (node (lf 286731) (lf 12885426187) (lf 7969885242734605287460) (lf 286731)) (node (lf 3288719399) (lf 8043618180232095678508) (lf 3288719399) (lf 3288719399)) (node (lf 102762974726246480931749908) (lf 1144024264971223112) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523800663) (lf 7969849200743446724620) (lf 8523800663) (lf 8523800663))) (node (node (lf 10134659219) (lf 1144000075715117084) (lf 7969876242132420296752) (lf 10134659219)) (node (lf 11585104751532957909034) (lf 12482953274) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 122610245066955) (lf 9371972926716181774420) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 792714905257377812) (lf 3244301) (lf 3244301))) (node (node (lf 10478164982626875768844) (lf 8043735265026314502172) (lf 7674755370644922777670) (lf 10478164982626875768844)) (node (lf 5033730115) (lf 837769591349788726) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 101165808181280) (lf 123709622460577) (lf 123709622460577)) (node (lf 3277119) (lf 7969786155846221561878) (lf 3277119) (lf 3277119))) (node (node (lf 125905692565667) (lf 1026926274868150312) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047159881) (lf 1026922976333365306) (lf 7047159881) (lf 7047159881)) (node (lf 66527500509225) (lf 5682263784414951669772) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391845) (lf 8191093047033168429088) (lf 3391845) (lf 3391845)))) (node (node (node (lf 4630618117) (lf 1026920777309929483) (lf 7969786164642314584102) (lf 4630618117)) (node (lf 91880723694654925561987088) (lf 900814489246040108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470487) (lf 8486484168583169130568) (lf 52232641470487) (lf 52232641470487)) (node (lf 1693419988130267224) (lf 828744804740546580) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 116558232961156) (lf 10469605404) (lf 936853188446388286) (lf 116558232961156)) (node (lf 12953559213) (lf 139650862661696) (lf 12953559213) (lf 12953559213)) (node (lf 6241820749) (lf 1144040757645852758) (lf 6241820749) (lf 6241820749)) (node (lf 3522841) (lf 7969885233938512265236) (lf 3522841) (lf 3522841))) (node (node (lf 8117414157133615939732) (lf 9150593952646429409308) (lf 936859780147445834) (lf 8117414157133615939732)) (node (lf 46734412161093) (lf 900819986133090358) (lf 46734412161093) (lf 46734412161093)) (node (lf 1859779) (lf 134701181108260) (lf 1859779) (lf 1859779)) (node (lf 3293511) (lf 891795196571336726) (lf 3293511) (lf 3293511))) (node (node (lf 12215181474) (lf 126450682921000) (lf 12215181474) (lf 12215181474)) (node (lf 14698504387) (lf 8486484160886587736122) (lf 14698504387) (lf 14698504387)) (node (lf 69826438291535) (lf 6272568601973985820684) (lf 69826438291535) (lf 69826438291535)) (node (lf 3391859) (lf 936849888300892192) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1155085) (lf 1026930672914726923) (lf 7674737338654227218470) (lf 1155085)) (node (lf 34638307581975) (lf 8412670155297269645356) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901719) (lf 1035944469373550668) (lf 8120901719) (lf 8120901719)) (node (lf 16376365244) (lf 7674539170375017906196) (lf 16376365244) (lf 16376365244))) (node (node (lf 270357) (lf 9150404801462079504412) (lf 972888582535184458) (lf 270357)) (node (lf 12953575611) (lf 16643981388) (lf 12953575611) (lf 12953575611)) (node (lf 69825498701903) (lf 720652914045222924) (lf 69825498701903) (lf 69825498701903)) (node (lf 3162407) (lf 7305604289999667413014) (lf 3162407) (lf 3162407))) (node (node (lf 4362346525) (lf 1116987273641295912) (lf 4362346525) (lf 4362346525)) (node (lf 1026930679425286276) (lf 8265096208204882935862) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 134155788370084) (lf 134704134553680) (lf 134155788370084) (lf 134155788370084)) (node (lf 3375445) (lf 7010483408616565243930) (lf 3375445) (lf 3375445))) (node (node (lf 90067113590792198824411146) (lf 1026943867054456872) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 105558888251456) (lf 6376005711) (lf 6376005711)) (node (lf 974947) (lf 7969687071156861091852) (lf 974947) (lf 974947)) (node (lf 3416479) (lf 8781541979780278698016) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1216014783430656010) (lf 1026943867054456843) (lf 7969849217236121141290) (lf 1216014783430656010)) (node (lf 105015642742935) (lf 102266795671606) (lf 105015642742935) (lf 105015642742935)) (node (lf 123159866671304) (lf 1144040757645852748) (lf 123159866671304) (lf 123159866671304)) (node (lf 3227907) (lf 7010501419716539875348) (lf 3227907) (lf 3227907))) (node (node (lf 120409073885339) (lf 7822320292945868685340) (lf 7969903271426765963326) (lf 120409073885339)) (node (lf 106115691421881) (lf 125358956118106) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332689952801) (lf 720658412006014998) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 8191093041535610290198) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 864791188308672552) (lf 2885984291) (lf 2885984291)) (node (lf 15436669122) (lf 864793388808405050) (lf 15436669122) (lf 15436669122)) (node (lf 135805189808295) (lf 134703328591940) (lf 135805189808295) (lf 135805189808295)) (node (lf 3539291) (lf 891813891624452122) (lf 3539291) (lf 3539291))) (node (node (lf 11068532859376786243596) (lf 119858310889516) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 9371927879724791709760) (lf 1728595) (lf 1728595)) (node (lf 1859795) (lf 8191102043237306908684) (lf 1859795) (lf 1859795)) (node (lf 85767678558219) (lf 828759099465662500) (lf 85767678558219) (lf 85767678558219))))) (node (node (node (node (lf 1204357) (lf 704523) (lf 7969903257133114802212) (lf 1204357)) (node (lf 4228243499) (lf 9371783753541599313964) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 8412670170690432434248) (lf 121510599237829) (lf 121510599237829)) (node (lf 7986667575) (lf 7969885229540465754124) (lf 7986667575) (lf 7986667575))) (node (node (lf 10403111059) (lf 774704902915325980) (lf 891809490222497840) (lf 10403111059)) (node (lf 105016045559979) (lf 126456320278586) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867162) (lf 1026940568519524438) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162383) (lf 936849887495585812) (lf 3162383) (lf 3162383))) (node (node (lf 121506572230805) (lf 9371900838335818137628) (lf 8781560015069509140550) (lf 121506572230805)) (node (lf 14161584323) (lf 8264979114614571089974) (lf 14161584323) (lf 14161584323)) (node (lf 1013431976446263456) (lf 1103500666699710496) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375425) (lf 936849887629803542) (lf 3375425) (lf 3375425))) (node (node (lf 1026915284114751620) (lf 109956263641128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 119311039013063) (lf 954865381355978810) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040878251) (lf 6272559594774731063308) (lf 16040878251) (lf 16040878251)) (node (lf 3539301) (lf 7305658338692754096160) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13221601413) (lf 954865381221548043) (lf 882806693175001126) (lf 13221601413)) (node (lf 12886352044) (lf 8486403088396713525292) (lf 12886352044) (lf 12886352044)) (node (lf 103367511405016791359471638) (lf 8486511190180933402696) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1121531563521802424) (lf 7453160227091591118868) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 3691175955) (lf 123155772080156) (lf 891820490707484740) (lf 3691175955)) (node (lf 1564735) (lf 119860189937736) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 8486529214475047567450) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7674755343157132083220) (lf 3277083) (lf 3277083))) (node (node (lf 1319067) (lf 9371981903129110954012) (lf 972891875701358672) (lf 1319067)) (node (lf 46734412128261) (lf 8265042165009354391606) (lf 46734412128261) (lf 46734412128261)) (node (lf 57731139264581) (lf 134701315325990) (lf 57731139264581) (lf 57731139264581)) (node (lf 3162443) (lf 8191264178321450680342) (lf 3162443) (lf 3162443))) (node (node (lf 126456052375714) (lf 1008922871206674472) (lf 126456052375714) (lf 126456052375714)) (node (lf 59928551710789) (lf 8486529196882861523002) (lf 59928551710789) (lf 59928551710789)) (node (lf 13503584176538181550126) (lf 7453160222693544607756) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3252619) (lf 7305766425083811184672) (lf 3252619) (lf 3252619)))) (node (node (node (lf 81000834017446539126980612) (lf 139646433067019) (lf 936839988938145830) (lf 81000834017446539126980612)) (node (lf 11437512784544503480342) (lf 1116987273641639980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 66526426865737) (lf 125351037157452) (lf 66526426865737) (lf 66526426865737)) (node (lf 14093884496544902529086) (lf 6051252713483388846100) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1261056276323024916) (lf 7822257242551085383708) (lf 114361558171728) (lf 1261056276323024916)) (node (lf 17114341567) (lf 123159530176596) (lf 17114341567) (lf 17114341567)) (node (lf 69825364418639) (lf 134702523580428) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 7010483406417541988374) (lf 3326247) (lf 3326247))) (node (node (lf 53330676293661) (lf 12885426216) (lf 53330676293661) (lf 53330676293661)) (node (lf 1630279) (lf 1008906378532274230) (lf 1630279) (lf 1630279)) (node (lf 57731273482279) (lf 12349038696) (lf 57731273482279) (lf 57731273482279)) (node (lf 3490133) (lf 7969714100451206758426) (lf 3490133) (lf 3490133))) (node (node (lf 12550774955) (lf 1035953265466703912) (lf 12550774955) (lf 12550774955)) (node (lf 7449731147) (lf 1144019866924712000) (lf 7449731147) (lf 7449731147)) (node (lf 1007699) (lf 6125039685380314759180) (lf 1007699) (lf 1007699)) (node (lf 3539325) (lf 8781587015776552484896) (lf 3539325) (lf 3539325)))) (node (node (node (lf 5435957261) (lf 774704900767809564) (lf 7969885246033140170794) (lf 5435957261)) (node (lf 9076626847213796245654) (lf 116560447045686) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1117015867454554312) (lf 1035944469373567060) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3350935) (lf 738671709728833556) (lf 3350935) (lf 3350935))) (node (node (lf 981886983818403986) (lf 8412616103305648078876) (lf 7674737355146901635140) (lf 981886983818403986)) (node (lf 106115691323553) (lf 125359358771296) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600452128) (lf 101165137092630) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3359031) (lf 7305658333195195957270) (lf 3359031) (lf 3359031))) (node (node (lf 11476967587) (lf 864793387331960872) (lf 11476967587) (lf 11476967587)) (node (lf 57729259987013) (lf 8486367067296275890234) (lf 57729259987013) (lf 57729259987013)) (node (lf 1108012517094375590) (lf 1103500669249847366) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3244383) (lf 7674728324857902694426) (lf 3244383) (lf 3244383))) (node (node (lf 103915460059301) (lf 136350985551916) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 9371954901322555981888) (lf 14698586323) (lf 14698586323)) (node (lf 991349) (lf 7453250294686092181516) (lf 991349) (lf 991349)) (node (lf 100059182333963) (lf 855785095276511268) (lf 100059182333963) (lf 100059182333963))))) (node (node (node (node (lf 1597587) (lf 15435874315) (lf 999889284209819684) (lf 1597587)) (node (lf 7449600047) (lf 8043645201829859950636) (lf 7449600047) (lf 7449600047)) (node (lf 9003002018649834406084) (lf 981894675970048072) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783975) (lf 972854492306014220) (lf 17114783975) (lf 17114783975))) (node (node (lf 7748434236364146507923) (lf 8412490002516081475612) (lf 936845486496284720) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 12885524544) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1810525) (lf 1026943867054456918) (lf 1810525) (lf 1810525)) (node (lf 3293455) (lf 7305766418486741418004) (lf 3293455) (lf 3293455))) (node (node (lf 103914654638229) (lf 1116978477548617756) (lf 8781587036667273412678) (lf 103914654638229)) (node (lf 15235342531) (lf 7379562420672666271798) (lf 15235342531) (lf 15235342531)) (node (lf 6778806307) (lf 1103475378200330276) (lf 6778806307) (lf 6778806307)) (node (lf 3506497) (lf 7969849206241004863510) (lf 3506497) (lf 3506497))) (node (node (lf 1368103) (lf 1026930672914726952) (lf 1368103) (lf 1368103)) (node (lf 118760746303684) (lf 9150539925943575281722) (lf 118760746303684) (lf 118760746303684)) (node (lf 15973761194) (lf 7231790286609372577804) (lf 15973761194) (lf 15973761194)) (node (lf 3309929) (lf 7969759139746015428640) (lf 3309929) (lf 3309929)))) (node (node (node (lf 335889) (lf 1144016568389681163) (lf 972878685722574886) (lf 335889)) (node (lf 3959840787) (lf 94563771973676) (lf 3959840787) (lf 3959840787)) (node (lf 48934106603593) (lf 9150611991234194735176) (lf 48934106603593) (lf 48934106603593)) (node (lf 1007675) (lf 675621314945531924) (lf 1007675) (lf 1007675))) (node (node (lf 12282159251) (lf 139648446742556) (lf 107764488405060) (lf 12282159251)) (node (lf 69823350956079) (lf 136352864600136) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 9150612004428334268512) (lf 15101304989) (lf 15101304989)) (node (lf 3440925) (lf 7969930269934786052116) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 837764092583575592) (lf 1071975465952804952) (lf 1269911)) (node (lf 125907571876035) (lf 9371846809433940754486) (lf 125907571876035) (lf 125907571876035)) (node (lf 57731139018789) (lf 1103489672657010736) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391821) (lf 936831192845123606) (lf 3391821) (lf 3391821))) (node (node (lf 3288670247) (lf 1144030862041055272) (lf 3288670247) (lf 3288670247)) (node (lf 44535388872717) (lf 900825483691229248) (lf 44535388872717) (lf 44535388872717)) (node (lf 17114718439) (lf 6051225687487578062860) (lf 17114718439) (lf 17114718439)) (node (lf 3449251) (lf 7305793446681575456800) (lf 3449251) (lf 3449251)))) (node (node (node (lf 10470137988) (lf 1144030862041055243) (lf 8781650069469870669862) (lf 10470137988)) (node (lf 105015777091751) (lf 8486511174787770613804) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510288969) (lf 1008926169741606988) (lf 6510288969) (lf 6510288969)) (node (lf 140204310257855) (lf 7231844334202947633172) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10404368996933625331722) (lf 9150422815860589019164) (lf 1071975470918910040) (lf 10404368996933625331722)) (node (lf 17114325175) (lf 139652204838996) (lf 17114325175) (lf 17114325175)) (node (lf 15101321435) (lf 999876090942701580) (lf 15101321435) (lf 15101321435)) (node (lf 3195179) (lf 6125057705276382412822) (lf 3195179) (lf 3195179))) (node (node (lf 10625756967207516209168) (lf 704552) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12027664488512367419458) (lf 8412697182392592056374) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 61029808136231) (lf 1103503967247908926) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424599) (lf 7010510430214329516058) (lf 3424599) (lf 3424599))) (node (node (lf 26941055131685) (lf 1144040757645852712) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 981890277923536960) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 7305631306099873546252) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 3441023) (lf 1071944679627227168) (lf 3441023) (lf 3441023)))) (node (node (node (lf 3288604689) (lf 85767007567900) (lf 891813893100847152) (lf 3288604689)) (node (lf 12886417590) (lf 125356540198966) (lf 12886417590) (lf 12886417590)) (node (lf 52232909840411) (lf 8486484175180238897236) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 7969741118750436147220) (lf 3383707) (lf 3383707))) (node (node (lf 51129505521691) (lf 954848888547278876) (lf 7674755369545411149892) (lf 51129505521691)) (node (lf 106115288670369) (lf 126459138850916) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212113) (lf 972859991139221526) (lf 123710025212113) (lf 123710025212113)) (node (lf 3522871) (lf 747680008495218710) (lf 3522871) (lf 3522871))) (node (node (lf 12013854883) (lf 1026922976333217832) (lf 12013854883) (lf 12013854883)) (node (lf 5973286983) (lf 900822185827434554) (lf 5973286983) (lf 5973286983)) (node (lf 57731273498697) (lf 1103512764146368586) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375457) (lf 891797395594592282) (lf 3375457) (lf 3375457))) (node (node (lf 97318390243469) (lf 819749695282135084) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 9372062987713613070400) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 792710507210866700) (lf 2007269) (lf 2007269)) (node (lf 139646432772107) (lf 972878685588357156) (lf 139646432772107) (lf 139646432772107)))))) (node (node (node (node (node (lf 155653) (lf 1026915279751708683) (lf 7305793448880598712356) (lf 155653)) (node (lf 846771849111306380) (lf 7379535393577343860780) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 102762974726248130400632900) (lf 1026930672914759752) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8121147479) (lf 972878683977744396) (lf 8121147479) (lf 8121147479))) (node (node (lf 1812111379) (lf 1026906483658653724) (lf 7305766433879904206896) (lf 1812111379)) (node (lf 16644571321) (lf 109963645616186) (lf 16644571321) (lf 16644571321)) (node (lf 122610379350219) (lf 9371954912317672259668) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 7674638249566820237332) (lf 3326217) (lf 3326217))) (node (node (lf 10478164982626875818004) (lf 1035913683047907356) (lf 972885278631592004) (lf 10478164982626875818004)) (node (lf 869298094524989600) (lf 139654620758136) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123709890961617) (lf 1103472079396962336) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522875) (lf 7305703369191469744150) (lf 3522875) (lf 3522875))) (node (node (lf 55528357404707) (lf 105558888153128) (lf 55528357404707) (lf 55528357404707)) (node (lf 7047028805) (lf 9150485882748046737466) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738633) (lf 1103512765085892696) (lf 66527500738633) (lf 66527500738633)) (node (lf 3539297) (lf 7231862355198526914592) (lf 3539297) (lf 3539297)))) (node (node (node (lf 303109) (lf 954863182198259723) (lf 7010555472807673069606) (lf 303109)) (node (lf 35737416605737) (lf 9371810775139363586092) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1144024264971305032) (lf 52232775720983) (lf 52232775720983)) (node (lf 13872496543863466164312) (lf 6051207677487115059220) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 85771907383428) (lf 102265050841116) (lf 882809992917844030) (lf 85771907383428)) (node (lf 12953559227) (lf 125357211287616) (lf 12953559227) (lf 12953559227)) (node (lf 6510321749) (lf 1117018059967332438) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 882786897804951572) (lf 3326231) (lf 3326231))) (node (node (lf 121506572181645) (lf 9371927859933582409756) (lf 1071965570348154950) (lf 121506572181645)) (node (lf 55530236715075) (lf 8412580088802280210486) (lf 55530236715075) (lf 55530236715075)) (node (lf 15369789603) (lf 1103490771363348516) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 7674737329858134196246) (lf 3162439) (lf 3162439))) (node (node (lf 10847144907794660253730) (lf 5771984936) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 50032947060803) (lf 1035930175722405946) (lf 50032947060803) (lf 50032947060803)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613)) (node (lf 3342703) (lf 882806692772347936) (lf 3342703) (lf 3342703)))) (node (node (node (lf 221195) (lf 1008911876090232843) (lf 7969849215037097885734) (lf 221195)) (node (lf 12550824083) (lf 954857684774584364) (lf 12550824083) (lf 12550824083)) (node (lf 6510288983) (lf 981901273039798348) (lf 6510288983) (lf 6510288983)) (node (lf 2007261) (lf 7010456383720266088468) (lf 2007261) (lf 2007261))) (node (node (lf 270359) (lf 819740899860201500) (lf 108864000032838) (lf 270359)) (node (lf 11732696719620923899950) (lf 15033172044) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 53332690034767) (lf 9371981942711529554020) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244321) (lf 972858890352525332) (lf 3244321) (lf 3244321))) (node (node (lf 1827007) (lf 1008900880973791272) (lf 1827007) (lf 1827007)) (node (lf 125908377182341) (lf 1116992771199696950) (lf 125908377182341) (lf 125908377182341)) (node (lf 107598678076773038304034852) (lf 96765278486576) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3211601) (lf 6051252716781923729434) (lf 3211601) (lf 3211601))) (node (node (lf 7046832169) (lf 139646433148968) (lf 7046832169) (lf 7046832169)) (node (lf 100344827939109294114897932) (lf 8412616123096857378880) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15973613744) (lf 7231817308207136849932) (lf 15973613744) (lf 15973613744)) (node (lf 3219847) (lf 7674737335355692335136) (lf 3219847) (lf 3219847)))) (node (node (node (lf 385035) (lf 1008926169741606923) (lf 936849888971980842) (lf 385035)) (node (lf 105015642841255) (lf 9150620983040286703660) (lf 105015642841255) (lf 105015642841255)) (node (lf 136903762026697) (lf 1035953265466703948) (lf 136903762026697) (lf 136903762026697)) (node (lf 140203706269886) (lf 720657311219318804) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 14698127515) (lf 9150449837458353291292) (lf 7969885257028256448574) (lf 14698127515)) (node (lf 175926223028256) (lf 16643981398) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690051161) (lf 101165002874900) (lf 53332690051161) (lf 53332690051161)) (node (lf 3457325) (lf 7305649325995941199894) (lf 3457325) (lf 3457325))) (node (node (lf 123158188531868) (lf 16643981352) (lf 123158188531868) (lf 123158188531868)) (node (lf 126457260597442) (lf 9372062982216054931510) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726941383) (lf 1103500669115629636) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440987) (lf 7305703371390492999706) (lf 3440987) (lf 3440987))) (node (node (lf 11068532859376786292772) (lf 11543347244) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12396644407632502259728) (lf 8265123235300205346880) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2023651) (lf 6494001588452941152268) (lf 2023651) (lf 2023651)) (node (lf 864776894657298443) (lf 8191102056431446442020) (lf 864776894657298443) (lf 864776894657298443))))) (node (node (node (node (lf 286739) (lf 13422362635) (lf 8191246171619522560036) (lf 286739)) (node (lf 4228259887) (lf 8264979109117012951084) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 954873077937373256) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8523800631) (lf 8191210129628363997196) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094675) (lf 94568469331996) (lf 7453376415266868084784) (lf 10403094675)) (node (lf 11585104751532957909018) (lf 119859250413626) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 122610245001371) (lf 9371981933915436531796) (lf 122610245001371) (lf 122610245001371)) (node (lf 3260685) (lf 855785094202769428) (lf 3260685) (lf 3260685))) (node (node (lf 121506840682651) (lf 8265096193911231774748) (lf 7969903275824812474438) (lf 121506840682651)) (node (lf 5033746499) (lf 7822257256844736544822) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764496) (lf 1103486373048336416) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309887) (lf 792716004769005590) (lf 3309887) (lf 3309887))) (node (node (lf 125905692565637) (lf 1035933474257109032) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877828) (lf 1035930175722324026) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282196222757367775272) (lf 5903624713299868942348) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3424613) (lf 738678306798600224) (lf 3424613) (lf 3424613)))) (node (node (node (lf 4630683653) (lf 1144014369366392843) (lf 8191147093527231856678) (lf 4630683653)) (node (lf 11215841098488869093392) (lf 8043681230626878980140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 9150566955237920948296) (lf 52232641372183) (lf 52232641372183)) (node (lf 136905775325369) (lf 7010438369321756573716) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 954848892909928580) (lf 116558702215196) (lf 972881985465417790) (lf 954848892909928580)) (node (lf 12953559197) (lf 13422395464) (lf 12953559197) (lf 12953559197)) (node (lf 6241820701) (lf 1144050653250650198) (lf 6241820701) (lf 6241820701)) (node (lf 3162395) (lf 8191246162823429537812) (lf 3162395) (lf 3162395))) (node (node (lf 8117414157133615939724) (lf 9371954881531346681884) (lf 8781587038866296668234) (lf 8117414157133615939724)) (node (lf 55530505183301) (lf 7822320307239519846454) (lf 55530505183301) (lf 55530505183301)) (node (lf 1859747) (lf 101166210785318) (lf 1859747) (lf 1859747)) (node (lf 3342663) (lf 8781541974282720559126) (lf 3342663) (lf 3342663))) (node (node (lf 15436406946) (lf 136347495530536) (lf 15436406946) (lf 15436406946)) (node (lf 14631395522) (lf 8412724206189379584058) (lf 14631395522) (lf 14631395522)) (node (lf 69826438291503) (lf 828744804203675660) (lf 69826438291503) (lf 69826438291503)) (node (lf 3424627) (lf 972878685319921696) (lf 3424627) (lf 3424627)))) (node (node (node (lf 42334217805837) (lf 1144024264971190283) (lf 8191246172719034187814) (lf 42334217805837)) (node (lf 11437260579116744491030) (lf 9371900847131911159852) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332287332425) (lf 1117009263874179148) (lf 53332287332425) (lf 53332287332425)) (node (lf 2089087) (lf 7969687075554907602964) (lf 2089087) (lf 2089087))) (node (node (lf 5972959253) (lf 9371765730346996776988) (lf 111063023288394) (lf 5972959253)) (node (lf 140200686117051) (lf 17046683724) (lf 140200686117051) (lf 140200686117051)) (node (lf 52232909938767) (lf 720652914447876108) (lf 52232909938767) (lf 52232909938767)) (node (lf 3211559) (lf 7453178242589612261398) (lf 3211559) (lf 3211559))) (node (node (lf 6509830173) (lf 1144008871808172072) (lf 6509830173) (lf 6509830173)) (node (lf 8412670170696942895236) (lf 8412670160794827784246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1099004218327990436) (lf 134704671424600) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391829) (lf 7231844337501482516506) (lf 3391829) (lf 3391829))) (node (node (lf 10994466657705893576714) (lf 1035951066443415592) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 7449747535) (lf 981890277923455040) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 8191048000041778364428) (lf 974931) (lf 974931)) (node (lf 3441021) (lf 7969903254934091546656) (lf 3441021) (lf 3441021)))) (node (node (node (lf 139277) (lf 1117015860944044043) (lf 7969876238833885413418) (lf 139277)) (node (lf 7010591510958326464662) (lf 105565330604086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007636) (lf 1144050653250650188) (lf 136354476007636) (lf 136354476007636)) (node (lf 3252619) (lf 7305649324896429572116) (lf 3252619) (lf 3252619))) (node (node (lf 14698111123) (lf 900805693153017884) (lf 7969930293024530235454) (lf 14698111123)) (node (lf 106115691421873) (lf 126458467762266) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332555800609) (lf 1103472078725873686) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244337) (lf 738672809240461334) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 100060658843688) (lf 2886000675) (lf 2886000675)) (node (lf 1646665) (lf 8043645209526441345082) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 1103512763743715396) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3277149) (lf 909828290133966874) (lf 3277149) (lf 3277149))) (node (node (lf 97318390292645) (lf 123156845821996) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 8412724209487914467392) (lf 5839167571) (lf 5839167571)) (node (lf 1859763) (lf 747674510937079820) (lf 1859763) (lf 1859763)) (node (lf 1008892084880637963) (lf 7305703376888051138596) (lf 1008892084880637963) (lf 1008892084880637963))))) (node (node (node (node (lf 1335429) (lf 14630469643) (lf 936838889426518052) (lf 1335429)) (node (lf 7449468971) (lf 7379562415175108132908) (lf 7449468971) (lf 7449468971)) (node (lf 121510599237781) (lf 8486457146985404858440) (lf 121510599237781) (lf 121510599237781)) (node (lf 17114800375) (lf 8191246158425383026700) (lf 17114800375) (lf 17114800375))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 8781541988576371720240) (lf 12013723795)) (node (lf 105015911276715) (lf 136351925076026) (lf 105015911276715) (lf 105015911276715)) (node (lf 999920078253801626) (lf 1035947767908483158) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3211535) (lf 972878684514615316) (lf 3211535) (lf 3211535))) (node (node (lf 103914386186381) (lf 981870486714236956) (lf 7969930297422576746566) (lf 103914386186381)) (node (lf 15235326147) (lf 8412553067204515938358) (lf 15235326147) (lf 15235326147)) (node (lf 1013430876934635680) (lf 972865488697360416) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3408193) (lf 972878684648833046) (lf 3408193) (lf 3408193))) (node (node (lf 125355399856260) (lf 954873077803057192) (lf 125355399856260) (lf 125355399856260)) (node (lf 119311039013061) (lf 8265096210403906191418) (lf 119311039013061) (lf 119311039013061)) (node (lf 16040681643) (lf 6493920523659648335884) (lf 16040681643) (lf 16040681643)) (node (lf 3359079) (lf 7969741125347505913888) (lf 3359079) (lf 3359079)))) (node (node (node (lf 11074183301) (lf 102260353220619) (lf 891813892429758502) (lf 11074183301)) (node (lf 1466419) (lf 9150485875051465343020) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215052822) (lf 9150593976835685220424) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905573990584) (lf 7674521155976508391444) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 5838921751) (lf 125354795368476) (lf 909834889216999492) (lf 5838921751)) (node (lf 35738356244535) (lf 123158724870216) (lf 35738356244535) (lf 35738356244535)) (node (lf 14832853205) (lf 9371972930014716657754) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7969903248337021779988) (lf 3293467) (lf 3293467))) (node (node (lf 1319063) (lf 9372062967922403770396) (lf 8781623070961850581072) (lf 1319063)) (node (lf 97926681079912863791333380) (lf 8412616117599299239990) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 59930162520133) (lf 91267720347686) (lf 59930162520133) (lf 59930162520133)) (node (lf 3195211) (lf 909809595080851478) (lf 3195211) (lf 3195211))) (node (node (lf 26940786663461) (lf 1026937269984591912) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 9371972912422530613306) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 7969669056758351577100) (lf 1958119) (lf 1958119)) (node (lf 3375481) (lf 7674701306558673305632) (lf 3375481) (lf 3375481)))) (node (node (node (lf 81000834017453136398098442) (lf 116554004594699) (lf 8191327237512327004198) (lf 81000834017453136398098442)) (node (lf 105015777091763) (lf 1144008871808516140) (lf 105015777091763) (lf 105015777091763)) (node (lf 5973385289) (lf 126450683002956) (lf 5973385289) (lf 5973385289)) (node (lf 14093884496544902398014) (lf 6125039689778361270292) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1269787) (lf 837755298369716252) (lf 1071971072872398928) (lf 1269787)) (node (lf 12819325111) (lf 125358553464916) (lf 12819325111) (lf 12819325111)) (node (lf 12913153249393756520526) (lf 1103489670241091596) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3457321) (lf 7674566193072293806102) (lf 3457321) (lf 3457321))) (node (node (lf 4362346513) (lf 13422362664) (lf 4362346513) (lf 4362346513)) (node (lf 47833655337027) (lf 1026920777310191670) (lf 47833655337027) (lf 47833655337027)) (node (lf 61029942616135) (lf 1103489673596534846) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539285) (lf 7453223280784909303834) (lf 3539285) (lf 3539285))) (node (node (lf 12550758563) (lf 1117018059967332392) (lf 12550758563) (lf 12550758563)) (node (lf 6375989319) (lf 954868679890862144) (lf 6375989319) (lf 6375989319)) (node (lf 811091) (lf 828750301761896460) (lf 811091) (lf 811091)) (node (lf 3359103) (lf 972865487422292000) (lf 3359103) (lf 3359103)))) (node (node (node (lf 270353) (lf 10469310492) (lf 7969903260431649685546) (lf 270353)) (node (lf 9076653869361651826838) (lf 12214517814) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 1117009263874195540) (lf 1794139) (lf 1794139)) (node (lf 3449251) (lf 8781388850795878055956) (lf 3449251) (lf 3449251))) (node (node (lf 1286173) (lf 8486403079600620503068) (lf 7969885260326791331908) (lf 1286173)) (node (lf 106115557171377) (lf 126458870415456) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738332016672) (lf 1103489670912180246) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408183) (lf 7674593214670058078230) (lf 3408183) (lf 3408183))) (node (node (lf 12013838499) (lf 900822184887795752) (lf 12013838499) (lf 12013838499)) (node (lf 4899528773) (lf 9150449853951027707962) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 999907976779907142) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277151) (lf 882790196339834906) (lf 3277151) (lf 3277151))) (node (node (lf 95119232770189) (lf 139649520484396) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 8486529200181396406336) (lf 14295916739) (lf 14295916739)) (node (lf 958565) (lf 7969759128750899150860) (lf 958565) (lf 958565)) (node (lf 102258474024971) (lf 882806693040783396) (lf 102258474024971) (lf 102258474024971))))) (node (node (node (node (lf 1597603) (lf 16643981323) (lf 8781650068370359042084) (lf 1597603)) (node (lf 1450033) (lf 8265006130714777223212) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1008916274136924232) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783927) (lf 8781623033578455236620) (lf 17114783927) (lf 17114783927))) (node (node (lf 1220629) (lf 8486276978811053899804) (lf 8781587024572645507120) (lf 1220629)) (node (lf 855787295844221082) (lf 116561118134336) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510321755) (lf 1035951066443415638) (lf 6510321755) (lf 6510321755)) (node (lf 3326223) (lf 7969849205141493235732) (lf 3326223) (lf 3326223))) (node (node (lf 121506840682645) (lf 1144000075715493916) (lf 972886378143219782) (lf 121506840682645)) (node (lf 14161633475) (lf 7822284278442500816950) (lf 14161633475) (lf 14161633475)) (node (lf 13060754226330580041762) (lf 1103478676735262756) (lf 13060754226330580041762) (lf 13060754226330580041762)) (node (lf 3522881) (lf 7453367393773962166294) (lf 3522881) (lf 3522881))) (node (node (lf 30239321546787) (lf 1035937872303685672) (lf 30239321546787) (lf 30239321546787)) (node (lf 118761216090310) (lf 9371900854828492554298) (lf 118761216090310) (lf 118761216090310)) (node (lf 15973564586) (lf 7305577262904345001996) (lf 15973564586) (lf 15973564586)) (node (lf 3342697) (lf 7305703374689027883040) (lf 3342697) (lf 3342697)))) (node (node (node (lf 598033) (lf 105558217064459) (lf 999900283486847014) (lf 598033)) (node (lf 12550856883) (lf 981879282807177260) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 9371972920119112007752) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007725) (lf 6051225691885624573972) (lf 1007725) (lf 1007725))) (node (node (lf 12215050386) (lf 6863008536317934354460) (lf 909835988728627270) (lf 12215050386)) (node (lf 69823216705591) (lf 139651399532616) (lf 69823216705591) (lf 69823216705591)) (node (lf 14832803997) (lf 9371972933313251541088) (lf 14832803997) (lf 14832803997)) (node (lf 3490077) (lf 8191291198819703324692) (lf 3490077) (lf 3490077))) (node (node (lf 1564827) (lf 900814488306286632) (lf 1071978764487688286) (lf 1564827)) (node (lf 125908377182403) (lf 954863182198439990) (lf 125908377182403) (lf 125908377182403)) (node (lf 107598678076773038304280644) (lf 1103490772168654896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3457357) (lf 8781587010278994346006) (lf 3457357) (lf 3457357))) (node (node (lf 57727649128487) (lf 123151745466408) (lf 57727649128487) (lf 57727649128487)) (node (lf 51132727140365) (lf 7822320312737077985344) (lf 51132727140365) (lf 51132727140365)) (node (lf 16040730801) (lf 6125012663782550487052) (lf 16040730801) (lf 16040730801)) (node (lf 3473785) (lf 7674728328156437577760) (lf 3473785) (lf 3473785)))) (node (node (node (lf 11543879812) (lf 119852807929867) (lf 7305703380186586021930) (lf 11543879812)) (node (lf 105015777091735) (lf 9150593961442522431532) (lf 105015777091735) (lf 105015777091735)) (node (lf 8120967257) (lf 1026940568519524428) (lf 8120967257) (lf 8120967257)) (node (lf 140203773386943) (lf 7305631310497920057364) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10404369013426366930954) (lf 9371783744745506291740) (lf 122058139566174) (lf 10404369013426366930954)) (node (lf 1144019871287689398) (lf 14630469718) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 17114603743) (lf 1103464382010146836) (lf 17114603743) (lf 17114603743)) (node (lf 3260715) (lf 6493992586751244533782) (lf 3260715) (lf 3260715))) (node (node (lf 12953329821) (lf 14630469672) (lf 12953329821) (lf 12953329821)) (node (lf 12027736546106405347394) (lf 8412724203990356328502) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 108203214782563847118798886) (lf 134702925938750) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490135) (lf 7969741122048971030554) (lf 3490135) (lf 3490135))) (node (node (lf 26941055131661) (lf 1144050653250650152) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412361) (lf 1008911876090413120) (lf 53331750412361) (lf 53331750412361)) (node (lf 2023669) (lf 7453205258689818394636) (lf 2023669) (lf 2023669)) (node (lf 3506559) (lf 6494001601647080685604) (lf 3506559) (lf 3506559)))) (node (node (node (lf 5436088337) (lf 954848888546983964) (lf 909828291610361904) (lf 5436088337)) (node (lf 136352328261814) (lf 126456051843126) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 9371927890719907987540) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178761) (lf 747678908983590932) (lf 3178761) (lf 3178761))) (node (node (lf 15944730714125) (lf 85767678951452) (lf 909834883848290372) (lf 15944730714125)) (node (lf 869299194305118384) (lf 136354743648356) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025212065) (lf 134700241584150) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359035) (lf 7305676347593705472022) (lf 3359035) (lf 3359035))) (node (node (lf 15235080355) (lf 1035930175722176552) (lf 15235080355) (lf 15235080355)) (node (lf 7047028807) (lf 8043681238323460374586) (lf 7047028807) (lf 7047028807)) (node (lf 57731273498665) (lf 1103500669920936016) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408225) (lf 7969930273233320935450) (lf 3408225) (lf 3408225))) (node (node (lf 103915728511117) (lf 8412535047308448284716) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 954873077803089992) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 2007253) (lf 855785093665898508) (lf 2007253) (lf 2007253)) (node (lf 11543085067) (lf 101166076461092) (lf 11543085067) (lf 11543085067)))))) (node (node (node (node (node (lf 286725) (lf 12214255627) (lf 882795693897973796) (lf 286725)) (node (lf 846773498580074636) (lf 837764093791649836) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 102762974726248130400632852) (lf 1035937872303718472) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8121147447) (lf 101164465848332) (lf 8121147447) (lf 8121147447))) (node (node (lf 1812127763) (lf 1035913683047612444) (lf 7969849220534656024624) (lf 1812127763)) (node (lf 1531963) (lf 12482871354) (lf 1531963) (lf 1531963)) (node (lf 121510733439179) (lf 8486529211176512684116) (lf 121510733439179) (lf 121510733439179)) (node (lf 3178765) (lf 7969786154746709934100) (lf 3178765) (lf 3178765))) (node (node (lf 10478164982626875817996) (lf 1116978477548535836) (lf 8781623064364780814404) (lf 10478164982626875817996)) (node (lf 1597507) (lf 7084387493895012302902) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 1103478676466827296) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211583) (lf 7453277321781414592534) (lf 3211583) (lf 3211583))) (node (node (lf 55528357437477) (lf 981890277923356712) (lf 55528357437477) (lf 55528357437477)) (node (lf 5973352521) (lf 9371846811632964010042) (lf 5973352521) (lf 5973352521)) (node (lf 66527500738601) (lf 134705073422430) (lf 66527500738601) (lf 66527500738601)) (node (lf 3309923) (lf 7305649331493499338784) (lf 3309923) (lf 3309923)))) (node (node (node (lf 565253) (lf 100061329932299) (lf 7305703377987562766374) (lf 565253)) (node (lf 35737416605713) (lf 900814488574951468) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 8265123239698251857992) (lf 48934106488855) (lf 48934106488855)) (node (lf 1693419988264583272) (lf 6124994653782087483412) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 954848892909928580) (lf 105563585773596) (lf 891817192172601406) (lf 954848892909928580)) (node (lf 12685107373) (lf 126456722931776) (lf 12685107373) (lf 12685107373)) (node (lf 6510321741) (lf 1144039658134208598) (lf 6510321741) (lf 6510321741)) (node (lf 3424537) (lf 7453376399873705295892) (lf 3424537) (lf 3424537))) (node (node (lf 6936696433977169445004) (lf 8412724189696705167388) (lf 7969930299621600002122) (lf 6936696433977169445004)) (node (lf 46734412128323) (lf 8486367065097252634678) (lf 46734412128323) (lf 46734412128323)) (node (lf 1892579) (lf 1103492970386636836) (lf 1892579) (lf 1892579)) (node (lf 3227975) (lf 7969885235038023893014) (lf 3227975) (lf 3227975))) (node (node (lf 10847144912193109426215) (lf 123151745384488) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 99739700883462732043010058) (lf 1144016568389910586) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315497005) (lf 666609717644263436) (lf 7315497005) (lf 7315497005)) (node (lf 3482023) (lf 891813892027105312) (lf 3482023) (lf 3482023)))) (node (node (node (lf 352267) (lf 1026926274868150283) (lf 855775195645329446) (lf 352267)) (node (lf 837769598262853778) (lf 8043735273822407524396) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 1008922871206674508) (lf 66526426882121) (lf 66526426882121)) (node (lf 2007229) (lf 7305604288900155785236) (lf 2007229) (lf 2007229))) (node (node (lf 5972959255) (lf 8264961085922410414108) (lf 1071965575314260038) (lf 5972959255)) (node (lf 11732696719070832541742) (lf 15301640268) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 69825498701915) (lf 9372063008604333998182) (lf 69825498701915) (lf 69825498701915)) (node (lf 3277089) (lf 8781623037976501747732) (lf 3277089) (lf 3277089))) (node (node (lf 999903581619568790) (lf 1026915279751708712) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 1026937276696404162) (lf 1144014369366573110) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 125909316706469) (lf 134702926594110) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244369) (lf 6125039693076896153626) (lf 3244369) (lf 3244369))) (node (node (lf 10920940892388331929636) (lf 1026940568519524392) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 5436465227) (lf 8486403099391829803072) (lf 5436465227) (lf 5436465227)) (node (lf 1704112) (lf 7305604284502109274124) (lf 1704112) (lf 1704112)) (node (lf 3375485) (lf 7969885240535582031904) (lf 3375485) (lf 3375485)))) (node (node (node (lf 647179) (lf 1026940568519524363) (lf 972878685991010346) (lf 647179)) (node (lf 105015642841239) (lf 9371981911925203976236) (lf 105015642841239) (lf 105015642841239)) (node (lf 136904298930377) (lf 1117018059967332428) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 6493992585651732906004) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 9371810766343270563868) (lf 891817186803892286) (lf 102814874558611)) (node (lf 1441187619047604256) (lf 17046683734) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690051105) (lf 972858891627593748) (lf 53332690051105) (lf 53332690051105)) (node (lf 3522861) (lf 7453223278585886048278) (lf 3522861) (lf 3522861))) (node (node (lf 1335331) (lf 17046683688) (lf 1335331) (lf 1335331)) (node (lf 126457260597442) (lf 7379562422871689527354) (lf 126457260597442) (lf 126457260597442)) (node (lf 135805726941351) (lf 972885279906660420) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473755) (lf 7453277323980437848090) (lf 3473755) (lf 3473755))) (node (node (lf 11068532859376786292748) (lf 116559775957036) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 15101206729) (lf 8412697187890150195264) (lf 15101206729) (lf 15101206729)) (node (lf 2023635) (lf 828753600296828940) (lf 2023635) (lf 2023635)) (node (lf 85767007469579) (lf 747687705076613156) (lf 85767007469579) (lf 85767007469579))))) (node (node (node (node (lf 548899) (lf 622603) (lf 891802893152731172) (lf 548899)) (node (lf 7449485359) (lf 8412553061706957799468) (lf 7449485359) (lf 7449485359)) (node (lf 119311307530437) (lf 8043735289215570313288) (lf 119311307530437) (lf 119311307530437)) (node (lf 7986798679) (lf 7969876222341210996748) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013707411) (lf 6862963500321660567580) (lf 7674737344151785357360) (lf 12013707411)) (node (lf 11585104751532957843482) (lf 123157785346106) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 9372062998708729348180) (lf 120410684874907) (lf 120410684874907)) (node (lf 3293453) (lf 882806691967041556) (lf 3293453) (lf 3293453))) (node (node (lf 86322065875085) (lf 8412670146501176623132) (lf 8191264204709729747014) (lf 86322065875085)) (node (lf 13356277955) (lf 837769592020877366) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 1103489671583268896) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326271) (lf 855785094336987158) (lf 3326271) (lf 3326271))) (node (node (lf 94569074278532) (lf 1116998268757737512) (lf 94569074278532) (lf 94569074278532)) (node (lf 114912455614661) (lf 1116994970222952506) (lf 114912455614661) (lf 114912455614661)) (node (lf 13282196222757233557544) (lf 6051198665889813790732) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3457381) (lf 6494001599448057430048) (lf 3457381) (lf 3457381)))) (node (node (node (lf 10000375941) (lf 900822184887795723) (lf 792724800862027814) (lf 10000375941)) (node (lf 11215908654132681310224) (lf 8265042159511796252716) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151174) (lf 9371927884122838220872) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 136905708437720) (lf 7231799298206673846292) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 116558702747780) (lf 10469687324) (lf 999903583229689918) (lf 116558702747780)) (node (lf 12684992669) (lf 116561655005256) (lf 12684992669) (lf 12684992669)) (node (lf 6241755165) (lf 8412724223781565628506) (lf 6241755165) (lf 6241755165)) (node (lf 3195163) (lf 891794097059708948) (lf 3195163) (lf 3195163))) (node (node (lf 8117414155484147122316) (lf 8486529180390187106332) (lf 8191327257303536304202) (lf 8117414155484147122316)) (node (lf 55531042054213) (lf 900819986804178998) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 134702523793446) (lf 1876069) (lf 1876069)) (node (lf 3457353) (lf 7674755344256643710998) (lf 3457353) (lf 3457353))) (node (node (lf 126456052375714) (lf 139646433067048) (lf 126456052375714) (lf 126456052375714)) (node (lf 44535388921925) (lf 9150593969139103825978) (lf 44535388921925) (lf 44535388921925)) (node (lf 1648378493358686254) (lf 7010438364923710062604) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3473779) (lf 999900283084193824) (lf 3473779) (lf 3473779)))) (node (node (node (lf 80999653353768227677749252) (lf 119852807847947) (lf 891803992664358950) (lf 80999653353768227677749252)) (node (lf 11437512784544503578662) (lf 1008900880974135340) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769429) (lf 1144030862041055308) (lf 66526963769429) (lf 66526963769429)) (node (lf 69826438225983) (lf 8191048004439824875540) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 729109) (lf 7084387479601361141788) (lf 1071967774337515594) (lf 729109)) (node (lf 12953575607) (lf 14227783764) (lf 12953575607) (lf 12953575607)) (node (lf 69825364451415) (lf 738667312957390860) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227943) (lf 7969687076654419230742) (lf 3227943) (lf 3227943))) (node (node (lf 35736342732817) (lf 12214255656) (lf 35736342732817) (lf 35736342732817)) (node (lf 1026937276495052932) (lf 8486457137089800208438) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 134155788124324) (lf 122058139721822) (lf 134155788124324) (lf 134155788124324)) (node (lf 3424597) (lf 7305631313796454940698) (lf 3424597) (lf 3424597))) (node (node (lf 10994520702000933650442) (lf 1117015860944044072) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 5302214727) (lf 1008911876090331200) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 8781343810401557757964) (lf 974899) (lf 974899)) (node (lf 3473789) (lf 8191291205416773091360) (lf 3473789) (lf 3473789)))) (node (node (node (lf 2214731789) (lf 1144037459110920203) (lf 7453376411968333201450) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 109963377180726) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 1008922871206690900) (lf 136354006204616) (lf 136354006204616)) (node (lf 3293443) (lf 7674584206371291693076) (lf 3293443) (lf 3293443))) (node (node (lf 14698373275) (lf 8043681221830785957916) (lf 8191327250706466537534) (lf 14698373275)) (node (lf 106115691389105) (lf 136354072559706) (lf 106115691389105) (lf 106115691389105)) (node (lf 12986944728738600517712) (lf 1103478675795738646) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260721) (lf 6494001593950499291158) (lf 3260721) (lf 3260721))) (node (node (lf 3422904355) (lf 100061329932328) (lf 3422904355) (lf 3422904355)) (node (lf 44535120453701) (lf 8265006138411358617658) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 1103492972668338246) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3162463) (lf 7305766421785276301338) (lf 3162463) (lf 3162463))) (node (node (lf 103915728511147) (lf 125355869110316) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 8486511185782886891584) (lf 6107603027) (lf 6107603027)) (node (lf 1728691) (lf 7010528436916257636364) (lf 1728691) (lf 1728691)) (node (lf 1026906483658555403) (lf 7969786163542802956324) (lf 1026906483658555403) (lf 1026906483658555403))))) (node (node (node (node (lf 1597573) (lf 15033171979) (lf 8191327236412815376420) (lf 1597573)) (node (lf 4228243495) (lf 864785691555921964) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 9150539933640156676168) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712130791) (lf 8781541968785162420236) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 774704903586414620) (lf 7969903263730184568880) (lf 14161207443)) (node (lf 105015911211163) (lf 139650460008506) (lf 105015911211163) (lf 105015911211163)) (node (lf 990912328639266970) (lf 1117012562409111638) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244303) (lf 999900282278887444) (lf 3244303) (lf 3244303))) (node (node (lf 121506572230797) (lf 1008892084881113116) (lf 8191291226307494019142) (lf 121506572230797)) (node (lf 13624729795) (lf 8486340043499488362550) (lf 13624729795) (lf 13624729795)) (node (lf 1859683) (lf 1103503965234642976) (lf 1859683) (lf 1859683)) (node (lf 3440961) (lf 999900282413105174) (lf 3440961) (lf 3440961))) (node (node (lf 1026915284114751620) (lf 109956934729768) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 972891882211819716) (lf 8412670162993851039802) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15235375275) (lf 828743704692031500) (lf 15235375275) (lf 15235375275)) (node (lf 3457383) (lf 747685506053357600) (lf 3457383) (lf 3457383)))) (node (node (node (lf 13221666949) (lf 981886979388424203) (lf 909828290939273254) (lf 13221666949)) (node (lf 3959873587) (lf 9371846803936382615596) (lf 3959873587) (lf 3959873587)) (node (lf 1777753) (lf 9371954905720602493000) (lf 1777753) (lf 1777753)) (node (lf 1040507) (lf 7969669061156398088212) (lf 1040507) (lf 1040507))) (node (node (lf 47832446984211) (lf 126454307012636) (lf 936856486981271620) (lf 47832446984211)) (node (lf 69823350956091) (lf 125357748158536) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832853149) (lf 9372063002007264231514) (lf 14832853149) (lf 14832853149)) (node (lf 3375389) (lf 8191264177221939052564) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 11543085096) (lf 999913473465630800) (lf 1564833)) (node (lf 97926681115941660810297348) (lf 8486403093894271664182) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 55531981545509) (lf 1103490771766001706) (lf 55531981545509) (lf 55531981545509)) (node (lf 3244363) (lf 8781559988681230073878) (lf 3244363) (lf 3244363))) (node (node (lf 2751782949) (lf 1035944469373550632) (lf 2751782949) (lf 2751782949)) (node (lf 51132458688525) (lf 9371981919621785370682) (lf 51132458688525) (lf 51132458688525)) (node (lf 2089199) (lf 8191029985643268849676) (lf 2089199) (lf 2089199)) (node (lf 3408249) (lf 7969849211738563002400) (lf 3408249) (lf 3408249)))) (node (node (node (lf 95118293049477) (lf 981901273039798283) (lf 972868785957175334) (lf 95118293049477)) (node (lf 101717107957927) (lf 8412697176895033917484) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 136347495612492) (lf 8120901717) (lf 8120901717)) (node (lf 14093884496544365527102) (lf 828750302298767380) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50031738724379) (lf 8264979100320919928860) (lf 999917876880851032) (lf 50031738724379)) (node (lf 140200551866551) (lf 126458065109076) (lf 140200551866551) (lf 140200551866551)) (node (lf 12913288357932669026382) (lf 1103490769752735756) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3522857) (lf 7969714098252183502870) (lf 3522857) (lf 3522857))) (node (node (lf 6510092321) (lf 622632) (lf 6510092321) (lf 6510092321)) (node (lf 47834058006599) (lf 1035927976699150390) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029942616103) (lf 1103492972131467326) (lf 61029942616103) (lf 61029942616103)) (node (lf 3359063) (lf 6272640667264605274138) (lf 3359063) (lf 3359063))) (node (node (lf 102266125508770) (lf 1144039658134208552) (lf 102266125508770) (lf 102266125508770)) (node (lf 7449731143) (lf 9150539929242110165056) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7010483400919983849484) (lf 811059) (lf 811059)) (node (lf 3383707) (lf 8781623044573571514400) (lf 3383707) (lf 3383707)))) (node (node (node (lf 401425) (lf 864776894657396764) (lf 7969930282029413957674) (lf 401425)) (node (lf 9076653868811560468630) (lf 119858981978166) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52233044189211) (lf 1144030862041071700) (lf 52233044189211) (lf 52233044189211)) (node (lf 3514795) (lf 6494001592850987663380) (lf 3514795) (lf 3514795))) (node (node (lf 18143888236565) (lf 9150485866255372320796) (lf 891820485338775620) (lf 18143888236565)) (node (lf 106115557171361) (lf 136354475212896) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944727638820388896) (lf 1103496267982045206) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424567) (lf 7969741119849947774998) (lf 3424567) (lf 3424567))) (node (node (lf 15235063971) (lf 102260353220648) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 900822185156345914) (lf 57729796874311) (lf 57729796874311)) (node (lf 9076870067985174806694) (lf 1103512763877933126) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3318163) (lf 7453376403172240179226) (lf 3318163) (lf 3318163))) (node (node (lf 103915460059277) (lf 7084369473998944649260) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 9371972915721065496640) (lf 14295916691) (lf 14295916691)) (node (lf 958549) (lf 8191120057635816423436) (lf 958549) (lf 958549)) (node (lf 123151745089547) (lf 891813892295540772) (lf 123151745089547) (lf 123151745089547))))) (node (node (node (node (lf 106663500726404) (lf 17046683659) (lf 828755801064947750) (lf 106663500726404)) (node (lf 26941189365801) (lf 8412580083304722071596) (lf 26941189365801) (lf 26941189365801)) (node (lf 9002984002601856041108) (lf 1026930672914841672) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577781943) (lf 8781650055176219508748) (lf 16577781943) (lf 16577781943))) (node (node (lf 5704491029) (lf 9150359765465805717532) (lf 972874283515314224) (lf 5704491029)) (node (lf 855787295844155546) (lf 12885606464) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6241869909) (lf 1117015860944044118) (lf 6241869909) (lf 6241869909)) (node (lf 3211543) (lf 855765300040679444) (lf 3211543) (lf 3211543))) (node (node (lf 103914654638221) (lf 8265123215508996046876) (lf 8781623065464292442182) (lf 103914654638221)) (node (lf 15235375299) (lf 864791189785149494) (lf 15235375299) (lf 15235375299)) (node (lf 15504023779) (lf 134702523777060) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 7674728322658879438870) (lf 3547567) (lf 3547567))) (node (node (lf 56628540153895) (lf 1117002666804314152) (lf 56628540153895) (lf 56628540153895)) (node (lf 118761216090308) (lf 981886979388653626) (lf 118761216090308) (lf 118761216090308)) (node (lf 15168258218) (lf 7453151215494289850380) (lf 15168258218) (lf 15168258218)) (node (lf 3244399) (lf 7969786161343779700768) (lf 3244399) (lf 3244399)))) (node (node (node (lf 598057) (lf 954868679756480523) (lf 101166210678822) (lf 598057)) (node (lf 12282388643) (lf 1008900880974053420) (lf 12282388643) (lf 12282388643)) (node (lf 5973401685) (lf 9150620998433449492552) (lf 5973401685) (lf 5973401685)) (node (lf 1007709) (lf 6125012668180596998164) (lf 1007709) (lf 1007709))) (node (node (lf 2214780949) (lf 7084369465202851627036) (lf 936857586492899398) (lf 2214780949)) (node (lf 69823216705583) (lf 14227767372) (lf 69823216705583) (lf 69823216705583)) (node (lf 1008927827197329564) (lf 9371981940512506298464) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3522845) (lf 936830093333495828) (lf 3522845) (lf 3522845))) (node (node (lf 1826971) (lf 94563100622888) (lf 1826971) (lf 1826971)) (node (lf 125908377215173) (lf 100061330112566) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678076773038304280612) (lf 1103492971191943216) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490125) (lf 972859989864153110) (lf 3490125) (lf 3490125))) (node (node (lf 7046766631) (lf 125351037157416) (lf 7046766631) (lf 7046766631)) (node (lf 100344827939109294114947140) (lf 900825484362317888) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1949904) (lf 6272586616372495335436) (lf 1949904) (lf 1949904)) (node (lf 3506553) (lf 8191237162221244547104) (lf 3506553) (lf 3506553)))) (node (node (node (lf 11544002701) (lf 123151745466379) (lf 7969786166841337839658) (lf 11544002701)) (node (lf 101717107859607) (lf 9371954890327439704108) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901705) (lf 1026943867054456908) (lf 8120901705) (lf 8120901705)) (node (lf 140204243271902) (lf 7453205263087864905748) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10404369013426299748362) (lf 7379562406379015110684) (lf 130854232637544) (lf 10404369013426299748362)) (node (lf 1581121) (lf 15033172054) (lf 1581121) (lf 1581121)) (node (lf 17114587355) (lf 720657312494387220) (lf 17114587355) (lf 17114587355)) (node (lf 3309867) (lf 828752501456273430) (lf 3309867) (lf 3309867))) (node (node (lf 15100813469) (lf 15033172008) (lf 15100813469) (lf 15100813469)) (node (lf 12027736550504854519879) (lf 9371954895824997842998) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 108203214755541699262988326) (lf 1103490773510832196) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3539287) (lf 7305676349792728727578) (lf 3539287) (lf 3539287))) (node (node (lf 24741897609229) (lf 100067101294636) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 1026926274868330560) (lf 53331750395977) (lf 53331750395977)) (node (lf 2007267) (lf 7969714092754625363980) (lf 2007267) (lf 2007267)) (node (lf 3539327) (lf 828753601907441700) (lf 3539327) (lf 3539327)))) (node (node (node (lf 5436219409) (lf 85767678656540) (lf 936849889374634032) (lf 5436219409)) (node (lf 136352328261814) (lf 136351656640566) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961242) (lf 8412724220483030745172) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211529) (lf 7969759133148945661972) (lf 3211529) (lf 3211529))) (node (node (lf 18143888187405) (lf 981870486714155036) (lf 7969930296323065118788) (lf 18143888187405)) (node (lf 869299194305118368) (lf 139653278580836) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025179345) (lf 1103472078994309146) (lf 123710025179345) (lf 123710025179345)) (node (lf 3391803) (lf 7453250300183650320406) (lf 3391803) (lf 3391803))) (node (node (lf 12013887651) (lf 1116994970222805032) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874309) (lf 8265042167208377647162) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500755017) (lf 1103512764549021776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3440993) (lf 936833391868379162) (lf 3440993) (lf 3440993))) (node (node (lf 846773498580123812) (lf 9150404810258172526636) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1744981) (lf 109956934762568) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 882806691430170636) (lf 2023543) (lf 2023543)) (node (lf 819749693805658123) (lf 1071957877390688292) (lf 819749693805658123) (lf 819749693805658123)))))) (node (node (node (node (node (lf 548869) (lf 12482723851) (lf 7453376408669798318116) (lf 548869)) (node (lf 3288719403) (lf 837764094462738476) (lf 3288719403) (lf 3288719403)) (node (lf 102762974708232082422267924) (lf 1117002666804346952) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 8523800679) (lf 7305766414088694906892) (lf 8523800679) (lf 8523800679))) (node (node (lf 3422773267) (lf 1116978477548240924) (lf 855780693203468336) (lf 3422773267)) (node (lf 34638576050203) (lf 116560715481146) (lf 34638576050203) (lf 34638576050203)) (node (lf 121510733373595) (lf 9150611997831264501844) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195149) (lf 8191147083631627206676) (lf 3195149) (lf 3195149))) (node (node (lf 10478164980977407000588) (lf 954848888681562140) (lf 999906876395864132) (lf 10478164980977407000588)) (node (lf 4765294659) (lf 7379535399074901999670) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 134702523744288) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244351) (lf 7674638250666331865110) (lf 3244351) (lf 3244351))) (node (node (lf 55528357404677) (lf 1008911876090232872) (lf 55528357404677) (lf 55528357404677)) (node (lf 7047094345) (lf 102260353368122) (lf 7047094345) (lf 7047094345)) (node (lf 57731139051561) (lf 5534689831825006821388) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375461) (lf 7969732118148251156512) (lf 3375461) (lf 3375461)))) (node (node (node (lf 2483134469) (lf 1008906378532012043) (lf 7674638259462424887334) (lf 2483134469)) (node (lf 35737416572945) (lf 7822320301741961707564) (lf 35737416572945) (lf 35737416572945)) (node (lf 52232641470535) (lf 8412697192288196706376) (lf 52232641470535) (lf 52232641470535)) (node (lf 1693419988264583256) (lf 6493929535256949604372) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 116558702747794) (lf 109961632350236) (lf 909831590682116158) (lf 116558702747794)) (node (lf 12685107357) (lf 136352327729216) (lf 12685107357) (lf 12685107357)) (node (lf 6510321693) (lf 1117019159478976598) (lf 6510321693) (lf 6510321693)) (node (lf 3490073) (lf 7674737328758622568468) (lf 3490073) (lf 3490073))) (node (node (lf 8117288054694580748428) (lf 8486511165991677591580) (lf 8191291228506517274698) (lf 8117288054694580748428)) (node (lf 55530505150531) (lf 9150449851752004452406) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007331) (lf 1103503965503078436) (lf 15504007331) (lf 15504007331)) (node (lf 3260743) (lf 8191246163922941165590) (lf 3260743) (lf 3260743))) (node (node (lf 127005875298467) (lf 125351037075496) (lf 127005875298467) (lf 127005875298467)) (node (lf 12175202411205714526218) (lf 8412697184591615311930) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999)) (node (lf 3359091) (lf 909828290536620064) (lf 3359091) (lf 3359091)))) (node (node (node (lf 614411) (lf 1144019866924613643) (lf 7453376409769309945894) (lf 614411)) (node (lf 1499191) (lf 8265096202707324796972) (lf 1499191) (lf 1499191)) (node (lf 5973401673) (lf 1026937269984591948) (lf 5973401673) (lf 5973401673)) (node (lf 1810621) (lf 7453178241490100633620) (lf 1810621) (lf 1810621))) (node (node (lf 729111) (lf 8412535038512355262492) (lf 936859785516154954) (lf 729111)) (node (lf 106115691405495) (lf 15435874380) (lf 106115691405495) (lf 106115691405495)) (node (lf 69825498701911) (lf 1103463281961631756) (lf 69825498701911) (lf 69825498701911)) (node (lf 3293473) (lf 999880488116797460) (lf 3293473) (lf 3293473))) (node (node (lf 1318945) (lf 1035922479140667432) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 954863182332723254) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 134155788370116) (lf 108864000188486) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342673) (lf 828750302701420570) (lf 3342673) (lf 3342673))) (node (node (lf 1400875) (lf 1035947767908483112) (lf 1400875) (lf 1400875)) (node (lf 5436465223) (lf 9371846814931498893376) (lf 5436465223) (lf 5436465223)) (node (lf 1007735) (lf 7453178237092054122508) (lf 1007735) (lf 1007735)) (node (lf 3391869) (lf 891800694129475616) (lf 3391869) (lf 3391869)))) (node (node (node (lf 647215) (lf 1144034160575987723) (lf 7305766430581369323562) (lf 647215)) (node (lf 100617327796375) (lf 9372062976718496792620) (lf 100617327796375) (lf 100617327796375)) (node (lf 1117015867454554312) (lf 1144039658134208588) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3195139) (lf 828752501322055700) (lf 3195139) (lf 3195139))) (node (node (lf 120407060603027) (lf 900805692481929244) (lf 8781541996272953114686) (lf 120407060603027)) (node (lf 175926222913568) (lf 123159932829786) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690018337) (lf 134700107366420) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 7969732112650693017622) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 837769590141796392) (lf 2617548835) (lf 2617548835)) (node (lf 15436677319) (lf 7822284280641524072506) (lf 15436677319) (lf 15436677319)) (node (lf 131407143297191) (lf 1103503967650562116) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490139) (lf 7969786158045244817434) (lf 3490139) (lf 3490139))) (node (node (lf 11068532857727317475340) (lf 11543429164) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 15034097864) (lf 8486484164185122619456) (lf 15034097864) (lf 15034097864)) (node (lf 2023603) (lf 7305658327697637818380) (lf 2023603) (lf 2023603)) (node (lf 954848888546885643) (lf 7969759141945038684196) (lf 954848888546885643) (lf 954848888546885643))))) (node (node (node (node (lf 9518817198302440800260) (lf 14227767307) (lf 8781541981979301953572) (lf 9518817198302440800260)) (node (lf 3154468903) (lf 8486340038001930223660) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530389) (lf 8265096218100487585864) (lf 119311307530389) (lf 119311307530389)) (node (lf 7986798647) (lf 7453376395475658784780) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161191059) (lf 7379472334386467536924) (lf 7969885249331675054128) (lf 14161191059)) (node (lf 11585104749883086422042) (lf 125356808634426) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 999920078253867210) (lf 1008926169741606998) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326221) (lf 891813891221798932) (lf 3326221) (lf 3326221))) (node (node (lf 103914386186389) (lf 9150539909450900865052) (lf 909835983359918150) (lf 103914386186389)) (node (lf 13624713411) (lf 8043618185729653817398) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 1103492970118201376) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3350935) (lf 882806692101259286) (lf 3350935) (lf 3350935))) (node (node (lf 125355869642914) (lf 1144019866924613672) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125765) (lf 1144016568389828666) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040878283) (lf 6124985642184786214924) (lf 16040878283) (lf 16040878283)) (node (lf 3506533) (lf 828753601639006240) (lf 3506533) (lf 3506533)))) (node (node (node (lf 11074117765) (lf 102259682131979) (lf 855785095410728998) (lf 11074117765)) (node (lf 12953460909) (lf 8412616112101741101100) (lf 12953460909) (lf 12953460909)) (node (lf 103367511432038939215151126) (lf 8412724213885960978504) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905708437688) (lf 7305586274501646270484) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1237015) (lf 119857237147676) (lf 104465953521726) (lf 1237015)) (node (lf 864795044787617948) (lf 13422477384) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 105180088500219139439820828) (lf 9150593986731289870426) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 3244315) (lf 8781541973183208931348) (lf 3244315) (lf 3244315))) (node (node (lf 8117414157133615890572) (lf 9150620974244193681436) (lf 8781623067663315697738) (lf 8117414157133615890572)) (node (lf 55531042086981) (lf 8043681236124437119030) (lf 55531042086981) (lf 55531042086981)) (node (lf 59930430972003) (lf 101166210834470) (lf 59930430972003) (lf 59930430972003)) (node (lf 3490121) (lf 7969903249436533407766) (lf 3490121) (lf 3490121))) (node (node (lf 15436529831) (lf 116554004594728) (lf 15436529831) (lf 15436529831)) (node (lf 44535388921869) (lf 9371954898024021098554) (lf 44535388921869) (lf 44535388921869)) (node (lf 1648386740299874350) (lf 7305586270103599759372) (lf 1648386740299874350) (lf 1648386740299874350)) (node (lf 3506547) (lf 101165808025632) (lf 3506547) (lf 3506547)))) (node (node (node (lf 81000833945388945089052676) (lf 123151745384459) (lf 7969930279830390702118) (lf 81000833945388945089052676)) (node (lf 11437512784544503578646) (lf 1026915279752052780) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6510288981) (lf 123151745466444) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544902529118) (lf 693635713455046676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 729121) (lf 7379535384781250838556) (lf 972891881070067792) (lf 729121)) (node (lf 140200686117047) (lf 119860995244116) (lf 140200686117047) (lf 140200686117047)) (node (lf 69825364451407) (lf 747674512212148236) (lf 69825364451407) (lf 69825364451407)) (node (lf 3309863) (lf 828750302432985110) (lf 3309863) (lf 3309863))) (node (node (lf 53328528777233) (lf 12482723880) (lf 53328528777233) (lf 53328528777233)) (node (lf 1026937276696404100) (lf 9371900852629469298742) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 1892455) (lf 16443179112) (lf 1892455) (lf 1892455)) (node (lf 3473749) (lf 7674566195271317061658) (lf 3473749) (lf 3473749))) (node (node (lf 11611234467) (lf 1144037459110920232) (lf 11611234467) (lf 11611234467)) (node (lf 6375989323) (lf 1116998268757835840) (lf 6375989323) (lf 6375989323)) (node (lf 1007715) (lf 6051252709085342334988) (lf 1007715) (lf 1007715)) (node (lf 3506557) (lf 936836690403262496) (lf 3506557) (lf 3506557)))) (node (node (node (lf 3288473613) (lf 1144039658134208523) (lf 7674737340853250474026) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 12214435894) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136354476007624) (lf 1026937269984608340) (lf 136354476007624) (lf 136354476007624)) (node (lf 3318163) (lf 7969732111551181389844) (lf 3318163) (lf 3318163))) (node (node (lf 120409073868947) (lf 8265042150715703230492) (lf 972881980096708670) (lf 120409073868947)) (node (lf 106115691389089) (lf 139652607492186) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517664) (lf 134702523662358) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309873) (lf 828753600967917590) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 1035927976698888232) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964805) (lf 8412580091001303466042) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071983720075411622) (lf 1103496271203270726) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3211615) (lf 855768598575562778) (lf 3211615) (lf 3211615))) (node (node (lf 97318390292621) (lf 126455380754476) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 9150593972437638709312) (lf 6107619411) (lf 6107619411)) (node (lf 1108019663920054450) (lf 7305676342096147333132) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 327691) (lf 792723701350400036) (lf 327691) (lf 327691))))) (node (node (node (node (lf 1335443) (lf 15301640203) (lf 8781623046772594769956) (lf 1335443)) (node (lf 7449468967) (lf 864785692227010604) (lf 7449468967) (lf 7449468967)) (node (lf 121510330671253) (lf 9371900862525073948744) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130743) (lf 7969903243938975268876) (lf 16712130743) (lf 16712130743))) (node (node (lf 12013756563) (lf 8043555121041219354652) (lf 8781560002974881234992) (lf 12013756563)) (node (lf 102816351084699) (lf 109964048269376) (lf 102816351084699) (lf 102816351084699)) (node (lf 999919527894007962) (lf 1144034160575987798) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260687) (lf 101165002719252) (lf 3260687) (lf 3260687))) (node (node (lf 88521223348365) (lf 1026906483659030556) (lf 936857581124190278) (lf 88521223348365)) (node (lf 14161600707) (lf 9150422830154240180278) (lf 14161600707) (lf 14161600707)) (node (lf 6913040483) (lf 134700912672800) (lf 6913040483) (lf 6913040483)) (node (lf 3473729) (lf 101165136936982) (lf 3473729) (lf 3473729))) (node (node (lf 125355869642884) (lf 1008916274136809512) (lf 125355869642884) (lf 125355869642884)) (node (lf 114362699792580) (lf 8486457139288823463994) (lf 114362699792580) (lf 114362699792580)) (node (lf 15973761226) (lf 7010429357724455305228) (lf 15973761226) (lf 15973761226)) (node (lf 3228009) (lf 7305676353091263610912) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13221798021) (lf 1026922976333217803) (lf 936849888703545382) (lf 13221798021)) (node (lf 3959840803) (lf 954857684640301100) (lf 3959840803) (lf 3959840803)) (node (lf 53332287348821) (lf 8486529204579442917448) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007707) (lf 8191029990041315360788) (lf 1007707) (lf 1007707))) (node (node (lf 1252047979033059346) (lf 136349911810076) (lf 972885284000301124) (lf 1252047979033059346)) (node (lf 69823350956087) (lf 126457259802696) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 8486529217773582450784) (lf 15101305045) (lf 15101305045)) (node (lf 3391773) (lf 909808495569223700) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 819749693805658152) (lf 999917871512141912) (lf 1826977)) (node (lf 117111478853827) (lf 9150485880549023481910) (lf 117111478853827) (lf 117111478853827)) (node (lf 59930430971973) (lf 1103486374122078256) (lf 59930430971973) (lf 59930430971973)) (node (lf 3293515) (lf 7969930271034297679894) (lf 3293515) (lf 3293515))) (node (node (lf 57727112241189) (lf 1117009263874179112) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928820162629) (lf 9372062984415078187066) (lf 59928820162629) (lf 59928820162629)) (node (lf 17114718439) (lf 8781325796003048243212) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 855771897110446112) (lf 3424633) (lf 3424633)))) (node (node (node (lf 94568470126724) (lf 1026937269984591883) (lf 999890383721447462) (lf 94568470126724)) (node (lf 101717107957911) (lf 8412724198492798189612) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526963769417) (lf 139646433149004) (lf 66526963769417) (lf 66526963769417)) (node (lf 140204310388927) (lf 7010483405318030360596) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404224881745549475850) (lf 8412553052910864777244) (lf 118759604682840) (lf 10404224881745549475850)) (node (lf 17114325179) (lf 136353669906516) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862875) (lf 936825696159399948) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162411) (lf 720658410730946582) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293649) (lf 14227767336) (lf 53330676293649) (lf 53330676293649)) (node (lf 56630687899719) (lf 1144014369366655030) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273252903) (lf 1103500668712976446) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408215) (lf 828753601236353050) (lf 3408215) (lf 3408215))) (node (node (lf 1417261) (lf 1117019159478976552) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 9371900858127027437632) (lf 7449862223) (lf 7449862223)) (node (lf 679987) (lf 7231844329804901122060) (lf 679987) (lf 679987)) (node (lf 3408255) (lf 999887085186564128) (lf 3408255) (lf 3408255)))) (node (node (node (lf 663569) (lf 900805692213231644) (lf 972870984980430890) (lf 663569)) (node (lf 136902151184567) (lf 123157516910646) (lf 136902151184567) (lf 136902151184567)) (node (lf 51133398278171) (lf 8265123246295321624660) (lf 51133398278171) (lf 51133398278171)) (node (lf 3547567) (lf 828753600833699860) (lf 3547567) (lf 3547567))) (node (node (lf 18143888236557) (lf 9371846795140289593372) (lf 8781541999571487998020) (lf 18143888236557)) (node (lf 106115557105825) (lf 139653010145376) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025212121) (lf 1103500666028621846) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473719) (lf 8191102048734865047574) (lf 3473719) (lf 3473719))) (node (node (lf 11476983971) (lf 981886979388424232) (lf 11476983971) (lf 11476983971)) (node (lf 5436416071) (lf 7822320309438543102010) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 1103496271471706186) (lf 66527500755045) (lf 66527500755045)) (node (lf 3342687) (lf 7674737332057157451802) (lf 3342687) (lf 3342687))) (node (node (lf 103915728511141) (lf 7379517379178834346028) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 9371981922920320254016) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7969786150348663422988) (lf 2040053) (lf 2040053)) (node (lf 125351036780555) (lf 936849888569327652) (lf 125351036780555) (lf 125351036780555))))) (node (node (node (node (lf 106501) (lf 837769590141796363) (lf 7305676356389798494246) (lf 106501)) (node (lf 35737416622125) (lf 8486367059599694495788) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 1035937872303800392) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1144050661371723958) (lf 5682272796012252938260) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 117108525670547) (lf 9371720694350722990108) (lf 8781623053369664536624) (lf 117108525670547)) (node (lf 846779546229620890) (lf 119859653066816) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6241869901) (lf 1144037459110920278) (lf 6241869901) (lf 6241869901)) (node (lf 3227927) (lf 7674728321559367811092) (lf 3227927) (lf 3227927))) (node (node (lf 121506840682637) (lf 8412697168098940895260) (lf 999907975907491910) (lf 121506840682637)) (node (lf 8338874188302428700867) (lf 8043645207327418089526) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876195) (lf 1103486373316771876) (lf 1876195) (lf 1876195)) (node (lf 3195205) (lf 7969876227838769135638) (lf 3195205) (lf 3195205))) (node (node (lf 56628540137507) (lf 1144024264971190312) (lf 56628540137507) (lf 56628540137507)) (node (lf 1663051) (lf 1008908577555529786) (lf 1663051) (lf 1663051)) (node (lf 130857051963562) (lf 7674512144379207122956) (lf 130857051963562) (lf 130857051963562)) (node (lf 3285391) (lf 792721502327144480) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1188989886728896516) (lf 105558888153099) (lf 1071957877524906022) (lf 1188989886728896516)) (node (lf 12282388627) (lf 1116987273641558060) (lf 12282388627) (lf 12282388627)) (node (lf 53332287348809) (lf 9371981927318366765128) (lf 53332287348809) (lf 53332287348809)) (node (lf 893021) (lf 6493947549655459119124) (lf 893021) (lf 893021))) (node (node (lf 188437) (lf 7379517370382741323804) (lf 972886383511928902) (lf 188437)) (node (lf 69823216672815) (lf 704588) (lf 69823216672815) (lf 69823216672815)) (node (lf 1826911) (lf 9372063005305799114848) (lf 1826911) (lf 1826911)) (node (lf 3178785) (lf 8781587009179482718228) (lf 3178785) (lf 3178785))) (node (node (lf 1564823) (lf 954857684640038952) (lf 1564823) (lf 1564823)) (node (lf 117111478853765) (lf 1026920777310109750) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678058756990325784612) (lf 1103500667773452336) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3539277) (lf 8781623039076013375510) (lf 3539277) (lf 3539277))) (node (node (lf 3288670245) (lf 126450683002920) (lf 3288670245) (lf 3288670245)) (node (lf 100344827939109294114947084) (lf 8043681241621995257920) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1949872) (lf 828747003226963980) (lf 1949872) (lf 1949872)) (node (lf 3539321) (lf 882793494874718240) (lf 3539321) (lf 3539321)))) (node (node (node (lf 94568470126724) (lf 125351037157387) (lf 855785095679164458) (lf 94568470126724)) (node (lf 135802102669479) (lf 9150611975841031946284) (lf 135802102669479) (lf 135802102669479)) (node (lf 123709622493385) (lf 1035951066443415628) (lf 123709622493385) (lf 123709622493385)) (node (lf 140204243271870) (lf 7674566191972782178324) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 10537361555) (lf 864776896133988380) (lf 7453376422963449479230) (lf 10537361555)) (node (lf 35738356162593) (lf 15301640278) (lf 35738356162593) (lf 35738356162593)) (node (lf 139653010940122) (lf 1103472078591655956) (lf 139653010940122) (lf 139653010940122)) (node (lf 3326251) (lf 7010501420816051503126) (lf 3326251) (lf 3326251))) (node (node (lf 15101075617) (lf 15301640232) (lf 15101075617) (lf 15101075617)) (node (lf 127007083520195) (lf 9371972910223507357750) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407143526599) (lf 1103492972534120516) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 7969759136447480545306) (lf 3359067) (lf 3359067))) (node (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 101553310987325458780586000) (lf 1116998268757917760) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2007251) (lf 828752500785184780) (lf 2007251) (lf 2007251)) (node (lf 10469212171) (lf 7305658340891777351716) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1204243) (lf 981870486713860124) (lf 972878686393663536) (lf 1204243)) (node (lf 16644513974) (lf 139650191573046) (lf 16644513974) (lf 16644513974)) (node (lf 104576584825608357357895706) (lf 8486511196778003169364) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3227913) (lf 7231916391796985692180) (lf 3227913) (lf 3227913))) (node (node (lf 51129505521677) (lf 1008892084881031196) (lf 8191291225207982391364) (lf 51129505521677)) (node (lf 869299194305052832) (lf 136354877866086) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025179297) (lf 1103478676064174106) (lf 123710025179297) (lf 123710025179297)) (node (lf 3440955) (lf 7674611229068567592982) (lf 3440955) (lf 3440955))) (node (node (lf 15235113123) (lf 1144016568389681192) (lf 15235113123) (lf 15235113123)) (node (lf 5436416069) (lf 8412616119798322495546) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 1103503968992739416) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490145) (lf 972862188887408666) (lf 3490145) (lf 3490145))) (node (node (lf 792728653582860428) (lf 9371765739143089799212) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 981894675969966152) (lf 46734814781461) (lf 46734814781461)) (node (lf 8523817079) (lf 891813890684928012) (lf 8523817079) (lf 8523817079)) (node (lf 900814488306286603) (lf 7305766427282834440228) (lf 900814488306286603) (lf 900814488306286603)))))))
set_option maxRecDepth 524288 in
private def p34553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dca362c79f0d89199e3e186668e3f1f0c38f46418fa219023d7c7cf0c811eb63e386408f4f1f3432047858f9619022ecc7af0bb11dae3d685d88cdb1e9c2ec451b8f0a146a257c76b095d003e336800e8cd319a400746678cce003a91fc637247d194e31a8652a4d7185431645498bf2152220dc5fb083515362fc854c8a9717e42a544218bf6108220ec5fb083910662fd8418883f17ec20f462f8bee18ba318c5f70c6149a630a91aea4cf0c541b052538086020c07a80d6a3fb14a400e46e38f4a1b8a093c2a903f9049609386470249478e105807905be08a2384c1b30455132e26684cb0e120b1236dc5b50cc51ac636d86b08e171dd438546cd842a494c36691fc8e0f085414391fd058a1b3636687b10e0d1aae3e086aa8db300641a646978db207321f1c36b07c501a634b8068919b0be413c48bb91760adc46647238e4619ea348c06923c61a42364c6c900d1499610791fc8e671f0c399526380d21a443e0867b007e00140cb4007800e0d62930c37f07bd483602180850492483292fc01f00a119ae03a83d30aae19aa34ac0690d2a497633f803e8d371a6c034525b8c9a0b128bcc4e922f119ae0e1837b0cd54966348806897d3193416f847917d1065e0cb81a28e131c2403447a98f921ea42ec4967856a259a92bc0330145495611782fea4a70a1c16052518cfe1baa927c2df0459493632685b08d931b240d247098d2e1abe3cf87088d3f1a7c35746dd8eea1b72924c04324911c863d88720a49705c4100472b8e1e1caa924c2c101ae1c2c3ba86b28ce319c40345247805e07cc922c17103191a4e3498068a2f301a41f191790d21490e91782e6a483096417f41c9850e072291fc49b07de130423e523d898232ea91dc0450391071691281c50da61eea912c5f1244948e611182e6a46f0ad417052358fae1bf63e486fc8db71e7c36d5233886a14323a3c22f03191a3e3a3870f0d1d48c618683608d1b1b743ba868ca45f1edc38a522d8c4a48ae32087b50f921f1a369c7a50da548a604480ba8c4f17c41f68455093a189a33ac6750ea1489e8ce84eea44b17fc31252238fae1d863e48760a3a3169c2df46fba3a21bea3dbc7b90f6d1a6634c8068a4430f94289521f8eb61e043ed474b8f921d2a90ec2e123af475c37d46538c12131c329521b8aee458290cc23505760a2a3e9c7d50fa6479a901c1cb0db301a490186d88daf1f0436b52178f621b3233fc7b10cfd4836034920d016d1ba63ea86fa8d0f1ba434352158db21ba6374822aa4271f0c34351fba3f608aa8b2c5d90c8245943d3520b8cf2194a904c5f10cf2479a8ffc5d923fe1e1a394c04502d6483c0e586cb0d9f1f0c36c46c9a4161b32338c6910f821a12337c72b00d219c434d46658d921b3c332866f0cf61ca490447258d2a01a2335c0690d221a54332866b0cf61c94904d209007d48463d88724a41f05ac0d146e98f861ba234fc7b10d3d483634f920b8f621a52377c66f0ddd4826003835aa40f1e7c3585201a4021b22902c7c10d911ab63e186ac8e471f0439152038f861a4a900c7c10cf547fe3ea87a6832f1b3c034866f0d31063e0c78013032d47f60b581a0a3f701a437387c10d2147e60b781a8a3ef12fc28751f5a2ae188a8f9c01523e3006c0c651ef8ca219e63e986790f8b1f1432051598bfe456237cc5b70cbd19de33b86f8a3db05e40bd85ee8c5b17dc231862c8c4f10143a886270ceb19d43de51eb8bf619228f4c4a7029613ba8f3c5ff238946c68d886fa8ce71edc339871505c1479610d82e0a3c719943a083e0a3c318341ab842ca3bf185c2fb82770c6147763bf86750e320b8a8edd1c909dd47668c1801ca3af19e438851d58c16194a8e9c15505c5474633c871105c5473e171824f239b1c44378c7d50de1472e27691c98e961f243bd51c782a20b8a8e2c6350ca5470e1ec85bca38317c431351bf8166093a3d5c7ab0bb146f635c874d8f721d323afc75f0faa1ad28ddc6130cbd1a9e33a86a6a3731d9c3c08700a36f1d248dac7d50ebd46ce3af91b18faa1eca8d7c5f70c5946b60b08512a35719cc37a824ea3531d243aac7d50ea9469e3088443234b02cc21751a3855619228d0c623233f13b48cec7b70f721df22a3c5f90a8d466e30582b7049946662fa843907d6100a8cbc01100320d1a8cac17302e20a7a8c9c17103e207528c8c2cb0535463e18a83aaa31b26846258585188d462e051801703254626152829e8e4f0aa432446a18e4e1e7c35051878be6150c8c2c6410f161ee43e5518382e605d42f751818c26137a8bfc62d0c2a0da28bec08f07f513c626284f08edb1f043b6463388ca18ca8bdc5f70c6545e63e08740a2ef141c324517589f219228b9c30f075545c61c6916f861a0d8a8b6c64105c21f1c3e48712a2d7181422d8626a2d30ab4324516788f619043af91658faa1f128b1c17703a945862f886250a7a457e3da87898f921e228aec6410dc61e943e6515b893611f28acc6250ca2455e3d991558faa1f4a8a9c5f10c06112431351518be2162422b8628a29f17c43028626a29b0fcc1fa801ca29718e411a82b3051145260bb81b0a28f126c31b84c107de11ea8a2c43f07ba44f28a1d143088211145e05143977a115c5ed5141a2822cb422b8b50a28311042228b30a27f06740e246238be2188a89ec3570715) (ReplayFast.packedGroup 6 0x390407b8d94a743117c20c539f8f3e1a629cece5101ee36329cdc5f105761f0a9ccc3ed08094e5e9cb80c7049239e270fce1f1b0e03dc7105397818e3a6a308c611237d4e561f5843d08094e4e2558611016610f404e842f235210129c8c4a50f094e3e1f88494a56f4adc101538b8f4e1e3429d5381849e19dc3124e578c721e5a721ce571c8546ae302938a9caf4e0472b80fb1ba93d268d587d89c87390c7a4538d8cee093a9c5c24f238219de33b87bea713131423e51cf8c0a08d415991cea5fb4bf43c25387a656100a9c2c5b50b814e0e3c487970b9e14f2721ce4301fa37029c0c0f501ee365a9bfc0fb1bb919be3378358a6fb05dc0d5537b8706070429c8998a6f326cc4d0832b132505f60be817f0bdd4dde0b781aaa6eb016c1568058a6e70be41185371838640f29b7c02d26db07bc02d536ba2e61244208850308e14da60f5936782e207523e9c7d30f654d968af8624a6c70ebc1d68d98a6c348ac8a7535f9b42031c6c3535da44611f22cfc3ab0b3d094613c86308497092c2e68250a6b711e41d2523b83b648ea9acc38506fe3c7a9abc033015148ee026868d24754d562b381b0a6a7021406b53518efe1eba9a7c081010a36229a6c03700394d2e30e85eea6930b1c11d8298a68f0aec8a79345a2ae47129a1d1550c9d4d0628b853ca67f0fac21b84048f271e4c3c3533d8efe1f6a99dc74d0fb14ce625b8648a66f12dc20c40ad8c2e18ba053c0ad0022029a99ac5e90a8d4cce1f88418a6630c541b1434f8bee45a21a2c345002a0d3a997c30f068d4cb68d785e30a914cae3a887aea6531cec1e05327898a126c277532589660fc420d53238e961e2429d85d308054c86254832f07814c7e1f8841ea63b0ad4146531b898e110427743118bd215242a3803706220d1a98cc1d123114c5e25f8490a62b0a9c32453138a3e165a988c5e10c914c3e0b082fca61b0ac414d5307896a4c1a985c6bb0f5d4c263bd84eca60f03a42485305867a151a981c4c508fd4c063a892ff8f7a470297ec74d08094bee2eb828ea5f317fc8e052f782aa13d297ac0a1083d4bce291852100394b4625392d0a5e30fc424752ef854a1922963c49d258d4bb691782e2a5d710ec96a52e985620b8a973c1d10b314b9632085c723814b8e28f8548a5c348ac31152df83a20a6296ec2cb25ad4b6e11785c0a5b30ac496bc5b50cbd4b5691591c0a5a7196414d52d180860104967c15102094b3691f92cb8ec64b263db91c0a58f0fb424052c580220632961c30d071e0d82960c55b0f2a1daa95fc03100b14af614382c4a57700cc0c952b983860c2c1bd872386b61c8c01f52b78bf2064a95ac02500ea070c1c1803ea56714942cb52b1897204ba957c5ef23060074290819480a301c401483b900a14ab6018805aa5570e4405d92a706c147f6011803ea24f14ac8fe5109a24e0f241e99108a24f449c1e3910ca55312ec32452a784ae0984952c319062e17ba34bc04504220a1c34b52a3a402068a950c2f70c914a7e1788230a53b485c0d0529b8f564a6600b80a2a52f0bcc3245295805a016a949c51f0a8d4a462da859aa51f00b402c528d805e07e402d528b860e0d62944c037068d4a1e906834aa50b12a432052838a3e1672896d12f07ae44b2940c1190236192293fc3b9009d497e16e925e8247048c02c527d861a0d1a93dc19524f3006c1a440078e621a6c33d872b000e00fa93bc5f70c913b2e05f8ecaa4eb10ac05b5273a32a0632938c30d06d149be2569218a4db460c0ca52618bee09f292fc24704f149661f285c4a4af46142a0524f802e0652926c16b23ab081c8ea52198c82485638d82e2a41b0c4c18885eea41700bc02c5209840e07640b491d5a42a072a8c5c7af22ff1dfc276515b877a1cf43d746878d0e01328acc08924ad1f56016811700b109ce017805a84d709ac2f382728fa30f5c92647cf8c6a482a335c2090cd5072602281c88f9b01dc93047cb8416493a3e4c21524191f1e31a92088f8718d48ac47c18bee45fa3dcc03323151ec6020925e8e53083c39447ad8c7248623d5c03303191e9631a91d48f4700cc05646338bee18ca23fc63708fd11ee31b847a8a7f17cc29f45418be6150206bc04301ad01460208050839701140e540d98086036206ec04301b90136020804c874f011c1d340db8086036a1d2c0470749013e020804e80a7010402944078bea101a205c5f5081510262fa8408880b17d420241cd808a0732312c5f10c49193e31a864e851318e414444818c6e120223ec63708f91e8631b915a851f18e4147428d8c720a32145c639051518a62f88628880717d420146518c6a194232ac6350ca9150e2f985428a7717cc29d453d8be614f23cdc7b90f551d663dc87588deb1ee437a46a58f721a923c5c7b90f151e5e3e487ac8e731f2439c46e18f921b8235bc7c90d6d19a63d886688f031ec43cb47318f82496238ec7c10e611c6e38e871a8e071c7438146e58e3a1b9236ac71d0da91af638e86bc8d531c74354477f8f021dfa3b3c7810ecd1d6e3c0875a8ea31e043a8473d8f021cf2397c7810e5d1aee3c086ba8f2b1e943ca473b8f4a1cea396c7a50e591e363d2878c8cdb1f5433647938faa1e4a387c70f0f451dde387879a8eeb1c3c3bb451b8eea146a3cfc7750f411e663ba8798895f1e7c25747738f3e)) (q (ReplayFast.packedGroup 6 0x4c263b09308a9fb006400a80a8a487490c8e04ca3886e328aa7dc2831a3953e630582b70ca153de2e48622a37346e496354f58ea21e3aa79c31d29e30c3c2a354ef82fe05c42a452cb8bfe113496594e6a99b53343ec54c98c6a5322a76c7b50c514c2e9858108a9d718542b554e9952e0adc53654e787da4f1aa72c43915b946de1f692c7236e100aa71d3230f69538626293fea9bf160c9ff54dd802a064aa6dc5db0c915366226840aa9af467431454d58fa64702a69c60315c953462ff860915c5533e976914ea99b1edc91254cb8be217d456b54c98f2e1ed491254c78c6a1e5ca62c7b527a9530e3da8622a983054408154bf889610dc5de54bd889610dc55754bb872215baa5cc6130cc152de15d87ad246b48d432854b58c6a17fc96a54b3a45618a2a58c5ff0c0a29faa3ac44b089a2ae2a25c44125a946f625591bc87bf01dc1ef40d787a2035a001c20b00054f2e25693caa7df116c9f753478c164d1a95cc3cd25713e7e2bb94749f1b3e347cf53bb8afe4eea9e6c32b27994af610892bca1e7512c879527f80e249fa9c9c3eb27254c0e24d9302839308440e447cb80f21f2a3e1c5f10f8513c624d84f0a74312dc9d054af8966526a332c1790cc90e961e283a4a95b0adc3d2533f89464cfa3d8c06b0f6146461519190a2d717c48b54123805a048aa55c49b094a2132a54c0e9294f12442f6829ea94b18d43d354a38c6a18dc43354a18cea454aa4fc45f0a1552760b093daa93703a4a2a5499a2ba0792a4bc48107de2042a4ac46124d1523e22f948ea92706143f754918bca46baa47c3f1266d0b3e16786b2a91b15ec0c285a32681522e00b80110325199612a81ac89e7051c279400d801a19929bfc033015523f624e88fc9ea3310c2d28a4491fb12ac25488fc9b9337249bf8f50a91312dc20d4cc58c1a180c3048cc4a90f187428e856a83430cbc196899082cf059c10a81a0a90b05c40c85483896251561f88490a3eb17fc8fa864e874b0c241d683a49fbf3f7c0dc9454a90321cc4458185116551fe25c9168a8fb05bc0d8547b83a207f2a3cc43d0886112464054778b4214eaa3ac6010a2e4fa431254738b424582a38c49d07da100aa37c64f22ae47020d9c167036551b63398628a8d716cc2b7546983da08c2a33c5030c9151961489192a8c706342a554618a064a5a6e4c0fd01ea3722a2fc77f0e3151762f285ed04e9516e23a80d8a8b30e0c6ae54578972192297fc603085a1d6c97f5455836a3faaa29c6750c51514674783771d21512630191c0a8835124a20544f86f60de476150f3a89e43cc1c490f4a89f0e041c1911aa89b512c6b883811ab9512e1b9837b06f2440a0cbc16b032d3f4e7e980c31e7951261bc837b06ee44c2907c20f241d511e0e3914aa7ff1f4c91241b383664ffaa22c0e904760a6aa21c49d27313eee0618fbaa88351041c28387223551068898389222d50fe33687b2a87b19d4311543b8a3a15222b9c5170a7515be2b985e30add50e61c4837921853e8e78780c31f4550de1b990c2a86b41840ed90789b8b37147a680fb1bb1371607e80f51b8950ce2fc8648a86317fc327542f856a479aa16c0b3285706747774723894613ba006c00d000a1c8aa14cf2901863f1a9dac5a32769509e154822f0605509624d87cea8470aaca0454218c2e09dc317541f87d6100a76cc4251db13f7e7ef81bf20494946928822aa83b3b9c0618f869ccb06e40668e649f273bd40618f92a8370334712513ba276506606180c91c5144ee72a80bf1d9d41660618faca0af3c5405f8e94a09744ec82b904b0aa6416289dd13b223e1554890513b8aae156489d5343a6861de2a0bc2b70f4a505617094138e361f72a08d405234d503e06180c91c65503632484bb068d3e360de81c31f19502e15182fea81312d43244e899d1206f473a4fe9837206d47f454078a3a15c2a02c7550ef1500e24383aaa56f191495b54018b2616542b553ff8412065a332c66503454ff68e682e2a7f708ec152829aa7f3059c10b81a2a7ef02a4051925d897610621efc3df247749743a247218e421cd27cfcf9f03723e5239bc5250ad51b7604180fb01b11ace30d865e8d1747b40d440d7874e16b43cf873680070a1c0ed868b01ae000c005923a8d171acc90386dd0d160724002804ca4b7086492d523b840e48ea9fac085016d4fce18e85eea7e3072c36f870f0b594e7e9cf85aca7df05549f6d2ed0c514d261519348a7d722cc04e8ad29cd739ac73784251c454fa63da87890a751d7e3af8104a37b012c8de53e78c2646ba9f2c2a30c914f8e2db86190cb94f863008622a7bf16941de53d78b424f5a9eec36907314f6e25c850ea7b3186c1678660a7af0cac2c1853aa7ab17fc31143ff8ba60ffc2a053d3a52a04a29e8d19325054f3e28e8546a79b15e428b85a10a760ef439e878ea65f15242a38037265d4f2e2d2804b27931e9c39d83c2a78f126c262847aa78b0ce41a0801ca37b04248de84088db3004436c53c38b46061411181e8a7830adc17153bf8062017a9ded03106e640ca9ddc19d20794a8e951803ea77317c422b84a725a94ede255809d27291be630c86f8a76b06142a153b38c2618ba9d8c6150c5d4d469a884ee8bb317649d7c75108054eb625492d4a75712ec9d4c2ab23d54e9e2d38650a74b16cc2df53a39caa) (q (ReplayFast.packedGroup 6 0x49ee01b927aacf3182405994ad243f487c21756778bae11f2b3ac3ed2b331ed43d9876122aa566423e54d58bfe5352b39c0d325994b2632992c90fb159c6220844d14854b3622092ccacdf16144b2566d89523182b35c6e10e2559a625184c52712488c3d2566780fa0f82b32d4f528e11c760a193e28d0b1c743425663841a47eab30c5770b0a272ab2fc4a9158559761978ac8acb712946255659865e0cb4600477380d21dcc26956578c120fbc266935d23894ece13c93b2acab034c09456538e5e1e3ab28c033249d593e11181e2ac9b02fc7845343a68613bab25c6090c1629cab24c6e50f21156e0ce855aa71f12ec074938eac8f12fc97494b8ac8b0cb45555643a54a0da2b20c32f28e253d42a15329a6521d92b1fc129025658f601680a8ac77151cb1cc037031958de22c844318155396a72843d183558d68e091570ca14b3630192ccac67025405d5411a82213b2ae7d5cf228d58c68aa93a6ac5f02f427754b58be252d2b16c7972a7f1dec3eb953eaaeb0554aba8640ac5746d423e562982aa4d42b13c46922f55896009801701511d8e3b1874d28e154fe30484c72a7d588e018812ca34f0fbc26091a6ac434f142a351f1a3e20d1ab0fc259053158763038c1eac37089410f8068ac3313346275617894a128c55e543d8f2e1f5c32751998c0650f48cc5615894a5322b09c3210a8d4bae30192ea98ef05541734c5998b231dab08c4bf27c5583e1949470ac1b467c8e0560b8026006c1a34c7798ee129424d8c4298ef311424f8c76ac13172c9c3534b8bf214749a5560797f61294607538987da4e22b02d6050afa15fc4c95605982616244da4b4d8c0a18045a64c8388b6320ab01c22305c1536625194d8aae3090414c5475aae251d422d947918e555c6b0295712c0558166368c81088a303a984c49b2611580e6198439193958062ff86050c022d82affc441155d4c2691f84c1261157f6302860314e557ee2378418abf311642218aaeabef57dc57784c115c957de26384c515b557d622d844915b957ce153829b026a04a2a59c5f1296557c6252849b158157be120829aabdb112422e8c1a84830904121801cabd70b7c7e555e99f0e0b7c7f655e7a38257963028603163954d6a9a95deabc70b2c17e52e58f7e4b92af0c5910bdd577e1658660a7bf0f749ef55dd8882115c61155db89824c248a355d9898e1104a879430abaf179420691aea82b505432855d586c215c28fac4c7088247d2ae9d1830319544e1f79512ab0b18dcac25003a00610ac77055d1898e47a2ae7c7590ec557362d087aea983129ca6055cb8b463e7aae4c3ef08f5542e262950aab8f0adc32955c5899a131464e55c39586127c57355c18b0a2582adfcae909362bc2acdc5e72b354d862f8936116bd56f62f892d4ab770f7427655b9837240daadbd5b7179a127c5f155b7893612945e555b58c02180c65452e18be24b82ad9c5eb053156c691391c0ab5f12cc1f88419264a56b6187803506914b3e02592ceab57499c2b755a9ab5224142528928ab5312b42538c6089d70adcad484eb09c60b8ca0987a4ab530adc8a794ff0f6613948aa87a4ab4b569425284a71201569e2568880ab4b31742568924ab4705449e055a1ab422b0c25688b0ab43129425388a8ab3f2b1425688b2ab3b12cc1f880370066107aacdc4c50ec61f649819599a3ce4c36069930cab2f17dc11d86170bdd19ce3398624ab2b467c9ea559384760a82ac8c5a30f2d46de24e91b6a75f4ebc3c751b7865e46daa8ed51d0c45563e0d48574aa7f193ca9f84eca2cb14c48b2558d8b420cbc9c3558b88960cb420155898f161c52ac3c49d09522b02ac2c3ed270d560e1979322ab03133464c4c59893a12a42518c58aaff27fc0598a52aa7754ec3c7557d898e193aabdc61704ee09b2abcc43527cd486e28b8601243555de2268af2a3cb0ac48f255758e3648e2ab9c61708d246baab8c43b08a2306a9c3c5f5270d55be2fb93e4aadb02cc3a986a901a155ae309865caad3183c2f985772459559e2d385bcaacb11948d755338c0254caab1c4a9095622a2ab0c3d90b4e1702aafc5a70436170aa54c4b5054e52a29f9c31b27e5518e00d801528c5557626389e6aab7012c1e05559846216faaabc3e50b7955562568abcaa63086ca985553854608ec163829aaaa30fa4202554fa2ba079aaa6c04b0f5e1cf41e05463863a0c3ca3148ff91fe553447c84a51215553625384ad188923fe25484a3095623faaa5c441120d552615b9218aa8f086c0fe55458aee4f82aa1c43b15b9550621b8c5485cb1af438d8151054a462414c80d305624b3c172804904360802a9fc5a7238554f6a3b915f27a954ee3a8840aa98b4c8ca6255398562198aa9bc3f901de1242a9ac5e7232154ce2bb8624aa630f642e2552f8b423e7aa96c2d52a57186c3304cb9a656102a651cca3197154a6197941eaa4f131c9a85215a42a1f72a92c43b1229548e11d82d3053154868c4813b0531547e8c2853caa3b1ed43b09146aa3716242be89d0aa330354478551783da1702a8ad14d0832106c187809f0039544e266847aaa23182426687ceaa1f4cf4276550d89de4674311550b898e3242a84c14929fd4b262ff92c8aa0f0aa493b55058be217cc57d55038566533aa80c15129ff0adca67544b8c06512aa2fd45f05cd) (ReplayFast.packedGroup 6 0x45145818a5307e2147c2fc8549258a58ec95785fd15ee2b2c2f885a5094a4b546f9c6391529294e5338a411be629745328a350c521eec3968a52a28b5cbc1a1851f2e1a1522529d14514a5280eb978a0327bf4f3ca1d851d06864914657c5b30b31280e501927f2e2a5ccc531caa715ea2a4c15a96f70e2245543298ae29407280c28f854b2e5e287eb8a8a1e940749fcb8a972f2e66280c53183430a3e152492285990b4e51bcb1a82b5151a131c65789750b122de2657c5f1150a1694b0a4a63864249fcb8a972f14064be43da87b70be218d4531839f2626169ca3784bf2d8256dc3c285a51531298e550873915322a5c25293de9407147c501854b143f5ccc657970a9407298c97c87bb0e5a147c1908343143e1524922970d0b32169ca379635097e52a415a8a02addf074c12096db2e221054b774a1f942a284c50f8a1b228a285ab9ac51f287616cc7da859922c656aab4fc1c72d3d59b615a9602acb759b4b2d8c80acdb128cb365065a0ca41fc0ed8e02ae6717e498a56cf87d630627f3c13d02860a6a6f9c94b0b1228d2531ca632d965b3a6f0cde120ba37dc0ee8fec9bc337840ec81df1be537866f081db1fcd5cc615a828aae5f147c99796e6ae5b128c27a572b85063fa2b94c2b314fd5af655d85890afa2762073c0e72d795c9e28f943b0b665c969b48598ae2f17e432482a72e2d5c8e0ce8be6adcf147c2a497132dcd5c861f58adaae1b4914b86571fa5c65c76b86971ba48a5c6628f9712a4ff17e415594572e3100a6014927eae330aac2fc97190c915c2eb858fb4ae2f5c5c971563b8bd605ccb1d5719adfe5c52b8bc51f265e3ed2962c01725895c5628f84b525c65c349229713806e151ab88c30f0039531e2f894c6ae0f5c1c73080c31c695c3e2d7870f0e195c3628f859d2e17518c1d55709845e0812b83c0bf2e0b032476a5109879e4422b81c27f284d5c061a385210a915bfe11796d6adfb0aaca1956fb86360eaab7ac271027e09b2afdc4bb2bf532be1f895fa992b571464a84c7195d5a7e2d38598a81b3314b4f5249842249220fcc1f9281a5bd4017818d0a46151a924c2872491037e06f8129026602625b1cbb705662d8ab7cc2b505c55bde4f8960312c53ed628f859d02e25ba278ccfb501863c620fcc5f9055a515ca0681f90a995bd6a06854ca1ab42ac86a864d21b15bce0718490ade3027cb77c0e52be55bb65958b31089a2cdab67ca6312755b2e2bf8a3083f307e4b6b538d8bfe4e3497c533bad9e3a6a593c61d2dc617ba58bcb17164d475e99d840a92e30ad45834969856a580c8eb828c92cf25c44b389689fd35b2c7f48fdcabdb116caf656c187e25b02800d0852002076483456eb97aa0ad45cc4ff9a0fe3fe40ec906494c7298c2c496eaa81b503495656eb8afa251a531ca630b022522b74c1d50b395b9e28f859d248a1522505ca35007a252a501ca03141e282c503914514095b962f8960125a94d162ff93d505624d12b71c23d2dc55b2e0df96caadc708fc00e540da81a07e415685f928ae5b5a843d08703724112815c1bd038640aa4b8c2b7057625c2b1ac5ff2c6951be2ff946eadb31294b6c4b2796e60aec59356d987ba13d2a06c031055a17e42a485212819014e15685b32d7e164c0e794a70a3e075cb6c85470a924da40f980530b8a5b861c992b9a35e42068bd83398c2e09e2029c0530bf2515c19c81ab05065b0cb6243398a8e17e40d58053067a0ce4141945708d6380c83f90c9207242fc0378557003e4ae2029c1ab0a8e0cf42fc945700a60a0c8658e05210240f4b70917121a20ebc0dc89a5089e2682b70d0810412381403790cb008e430c1e681b923f5014e2a3833900a55b7e84081b920790ce619c836880a703cc14190d70726014ab6ec3ef099a4782b6dc4bb229a007404f841aadb317e415694572d7e529c28f854926d25b5e1f385c4adab0ad454656d38bda09b291ac2b5246a0a32b68c2b5056e2c32b67c0bf1e315b3615a8288ac6f3a2c0648fa0a97b52f4b1b56cb9fd240825b3c03501512c6e5b382bb16352c5e15b82b5162d5b2637a87d8ad8f12e493b408d811a023c2f756c5abea258a029d0cb00a60c2c86156c3838606f48104053a196430c8408e0521a20f3403783af074e1a1402956c1896a123ab5fc2ad0a3e17e42ce8547061e50241d556bd87f21242b5dc60119515ae631292252b694eb62f8843b27595ade0ce8a68a94f0ab40e894f101d212d4a538143053959a615b9668a9e3147c0e8859d29e20eaaa66d4cd28615ad625c8726ad672b942238abaad635acc22996b0ad6731d42238c16ad6310f461156a9ad52114c21e8c20ad5f2aec2228ae4ad5b11542248a4297a72eec2228bd2ad570fb424e962aad5331cc2238c14ad4f2ef40598b18ad4b160c2c28952ad4703a424a56a18bca1062b4fc607194d5a76141826aa34b13348d2569b856e0b828d2c3ef23495a261979688ad3309e43175697865e5912b4acabd06562ab2b49c6172ac95a4624f8abcac5758ac3e2568f8c12487c3275649ac9207a2b46d4130ca1485615b921529f11cce3998742ad171854ab2535d8c1213341f7935d0c9d5a261968c06ad0f0cac2c393b4ad0b0cbc1968bfead0712ec20d568188923262a25c5f1289559fe2528ac4acfb02cc678524981064922b3dc4cd2b31)))) (q (q (ReplayFast.packedGroup 6 0x36406d835500fe1cc405d82bd27b2248a26ac37b1d8e11e475b43b588f20ed449094b509a9393e1b592311c9d0b0ea28836b058648c407b80fd1c9e03f4720c13906d648c47204e3986f638e2114c1db040e08a2189c31306913b260be81d4858712dc0a384150a1a04f407b82c3027e5ea274ec2eb0c910b0ea288147096e0b0c74e84150a1a04f420a836b01ee48c4bdb8f689c9f39141bd8e4e9d3b03dc07e82c32f5938fe28f85bb0b310b0e25b8147058614342fd9451082a0dac9188e3f027203f4720ce4106f63a660618e389c9b3a641bd8e9c9c7f03dc07e806d009201040a38e4d1c8639141e9803d1d921cc437392970f9638fa764c20b252e38fa161d45106d60b0c07e80f709fa3b24918813d1c8a0de47254ec9827a03cc0a385fb096e0b0ca2880f7252e0bfc01a82a909fa5eec05192c50a923b2428e91709d93022476457bb806a0dacbdcc3490032028abdbc37906f63dfa764c0c31d9a0de476457b5ab5e1252a28c4b7028e514420a850d006a04f407b80f301460224bd4c0cf01863b32a28c4b70bf65144a44845f2f515eceade97af8c0a180c5965451828e03f407b84b7081a143409e80cf1c950b0e0a384b70a26117c2308415058603f40a38513258603dc55c97af02725d7a161c147096e144c20a84610a1e4b0c2fd94510c9204f4161575fa81e0ddc720c0c31c5d0b0e07e80f700da0124020814705ba39147248e41078e0bcc1748e3f1c86082c03486af2ebe0b0abd0c0112f415ec630195bcaf5f39141bb8e48af5708d41455451af5603f40a384b70a26105421a850f258612fc2fd946f0b4e170494b9450af5b506409c8e40af57051c25b851308be17ecbd4c72713c2012c55557a78dde1f2abd2c9a90096251abc6c037003a0cecbc657a3808a010c6de57a180320d22493c2ad2d8d2386493815511c15e7e47b88ef098a23b2bcec17703515e6e0998128af330c541b448df82aa052c46f5797af2e2fc40a588e4af2f05540a4892aaf2b0f5c1e584ecaf2712c426b8490af2301d4928803e8ceb507c33a9448af1f0f141f0578d806e0652bc5c0372baa5e260d3818ca59311049645787896e0f94a4f440b895602742055785a82653e2bc1c7530e961c6c3bd82e72a6213d23b7c4d301b21ab43b757818c3a5dfe292856caefb453420c577b89a201a2bbcc3a9091d5dde2508796aeeb17c425694c8a4ab0aa492a5773806e5c42b23d3e7086a1e5c9a887132c8d5cf621d973d25f10246af78091003944ae1e783c907ae44aabb8c5590aaa430a7a4c60b1e921e92bb7d1ed03595db61e6830b06b15dae1c6923082ff07540bf8596aed3147c2cc57678b6a16fabb2c5b50b3151562599454aec712d493b57618a4a4b9abafc24704fd5d763048f490ca55d6e2f6829aaeb3504cb7c52d38bce17940749307054e4b4ababc5e70bca1244323829aaeab12943cb505980fa0b9a78ad0591e295d4e0749751854e0a6aba7d1472e9b0e7c2cb574b87b24b6a91fc0d5247d5d262d0944aae8f08d412657458976468aba1d18528ed56c6251844d2b615d0611a82b304995cfe11785beae7b1ed4b9dc74b283d4b7e15292deab674b9c0e895b2ae730cf49e757378ace06aa884c4bf22115a8e25a96a2a8f70a94a3d40e7896a039a999c4b326651f4610c87d0a72f02fc9cb536b87264daa732c1b51cc956462f99590a67b13b499e91c4997317d465c53838be64e0ab9ac49f0f095c562589714ae6700d48cb80a4ae5f0fbc06a847c8e3b1c7437c5717806a0d1a976d2ed0c495c5626b850eabc70a8caf1570d82a2129c277570b9d2602fc78947d38fa64f52b80c4c50f495bde2cc91630ae95bc615982e0addf17942f38098abe357c4ae145218a420cec2a34c419956310421c8c8c800701bc00156c1856a1f3ab5dd7010a99561624e9584ad230ad454156158bd6178c137540d8bfe5032958c2ab02c24ac2b03c4bf0a195776b0384a309523002a54c61d0ae12fe61208bf8a4ff1294a254bf989765bc400e41f98a4606242a4405383f20ab42fc864924fe07e45fc84b5097252a4b5f805326d20f9c2e054a98a9a45cca544bf9a94e07e25b1cb6317f1576e09a8124ab6f148c2a454e7803a0394af74cc5998a5aeaa54c053262544f6263918a8ec71d8ca73496988b631120fcc96903f210d42fc913d28ae52a4992810f09b2520aa54d4a912d1561e2bf8bc497a72f4c21d8451177944f6b8a971694c71154b024a0bab0e5a44567496983f225a458195dd15ed25a62a5927f14c657b40fc454bae2a5cca0fcc1f90bf2152cb9a872d854e515a0fcc96925260c8458189692d7a5cbc0fc927f0a9625a42fc9457054e147c2a386290f761cb43da85f106760d945058acb0b4a2c0455d8a950c721e5c89e8ae492d35cbc93f854b295217e4a2b82a72b6e147c4f88aff1526258c5538607056a5bdc38891550ca247142d384bf0b32520c0e380d312d156de28f85470a965cbca54851f06864b8c92285990b4e51bc25f80e3290544f689e835707760a0c6ff54a98bf2515c153851f2e16152296ac95712a60ca44aa52af895225528a2c1d905c1294e4f284a913c5152eb97854b2e2a4f3c1a1833b0a3a16ccb9a8caf2dde4c4a50fc4a515ed280e24d95da8a975cbc28f8a03143e152a501ca032e5e5c5419083432e66) (ReplayFast.packedGroup 6 0x23c41558bc2aa5318d4a2f94292a0e055454b545f980230bc2d085f30f2d50a62f995910f2e3ade2d08a2497732ef45dc8bc32a522eea5c0cbfd0ea716843cb440784360bcc5e3834b82aa517c27741fb827a16f42e2813706424a1c2d985a7097e07ec23084f7069613640a081431ca6101c55d460d8556029a203c435043618343a9862f227617f404d864f0fae1d2ca3896cf080d1d4e10d84350c1a17dc31592970ea6193c3eb87dd0e961c6ca388c19177e0fac173968f017a101a306cc131816303430683ef0c9e5a3c3ee80b30e362caca10861704ea08ec5dd923716ed07ee72981fb09bd1d4e303860b182630a459a9471284209d411d8753178a4eb45c041fb8b7a171409b92870b4e12fc75b95d70b1e1224be884150282050c89d841524ee394c2fb9297043609e41189597205a07eca148abb0c122a5c32787dd275a2a0aa14c8eb18462ef45bc82b51c854a1e2de85b306ce4a1c1bd85bd0b660d9c9438377026e3f3c0a080c31e714a1e9438141026e50a2be8c58f2f9f4cbc1a255d7892a575c2345287826e0e1c7e1814101863c8a332c48322e50d2e9bb92e30cca06c4009801b069519962fb86170c5e06ac3328013250d5f3621e9706af9712ac2568c48a75b1c6c91b51b18c064eb2202c3eb087610126e4d14f2362452a376cdc90dd95f2622f9220a66b0cf499a93a0a73b17fc8f74fa188be52226e9cdd3295939d60de81c31ce91dde2f385eb0ad51a0e00f858d1c621ddc3414f6d80960f0a7accfa101863c32745c0bf1d153d0e7b685571eb138ee9ce8e3a9b9f373c7a180fb1ca150d6a3385c49fb706f40e181c11fb537fe1f7847c9ba303ec6e84dc5a86a37fa363cdc50d8d5f1e3bb86d0af8b0aec3e757c38c3216dc39b55178b6a545cbb257c18036006412256fd89765bf2bdfc2a503de5ef609d829eaf7700640e882432506462407783aaaf6f0744152805904055a3615a968d2df15eb62538796acbb597456b57a98bee17ec236577d8bf62b342278adcaebf2574578818513d55d1e2fd8ad0a45748aca99571582c21432b69c1d1269147fe8ff853aa98b17eca62845515995a5606a8ab0aa8f0e346b455358a2e4e2aa62c5f715c5520e2fc85fb2d2a2b4aa28c60525d9513e22d8c7ea833187413a53a98a4a16622adc60f0ab5394e2da8e52a4f340f478b8249215d487e09b81312a69487629285b90b3147b6159914b05c2071caa351a1856618e48b65171873e4aca816c5fb1fdf0ab49544f69a646530a7a5c01324f13d1e016801d013e017a763c5b9059d3ade20884689d6b0aec302857f1d2a19dc9124eab865212a42d0858329893a560ce97469d0f3a1c0dc81b51fdd3a1e7f281bf2059396e2fd84b30c91394eab58e4f828646ea726c4c52861392e30184c1234139161f586090ca6131c21b921e8e4312ecbbe433386120e9c39083329c6f00d420c4caf857608d414446c38a4a32ba1d0ce3707421b0a720c08b011e124271ec4bb083d38e62d992b29c6f03f43614dbb81fa03d46dd4bf7a14a155c8174b718bca5b4a592cbf716e20aec5924e3180d600fa717c60f033a5d026f5d14b056648726ebc32b28ed374ea0993c09b87006c4eec4910755248623091ae8edb1db407d80f51bad1db66e180fd1e951b1e3638d9a8d8b1b146c7475b80320d82376cda11c9603dc73046c79cb603dc72246c59c7a03dc72946c39ba603d46df443386de100447443a181f63d1a161c18515f508a653c818513b905660dc8dea80db12dc2fd91a3096e17ec393806c80ff056436286ec80db01b41618433114d01b603f8415074212dc16185fb06d608a4918806c8d7f033c0618f0884534a5c360406d8d7e138401a806d05ba4f94051801702b21b1c377803d03aa08a436146bf81861afa361c0cf01863c02360c0cf01863c4a12fc1af0356097c8f646bf9e120de478144d5896e4ea2219c07f082a051c25b92208747021406c43a1896e051c03f841506ab0504286421d855604aa03fc0c9028e0b0c25b807f0a26117c230821d028e143c28992c302825d7a15ec47322e508760a3850f0a264b0c21a84bf00924ac416e88eb11ea180c0368041028e138400f80c302b21b0c36086bf242219fc909803f009e087447b971511da0fbc24f842f0eae1d6c3b087bd2b92188c1d783a1074615fc1ad8ea6843b180ca6a946f25f208643d987310eaa0f54219407f80da0b0c02492b1028e01fc25b801f057a143422f846111d648c420682dd0186010427085fb02b21b0c36086bf0cfe484c01f804f009a0d5409c948326d623b426a8e951d6a4a5c1d08e87043a1cc226ac4cd11ee0ed616886da86ab38dc717941907a64a5c398821d1c4d0af606184fd0282033c71a407f9c820dac918814700da012495882c305ba12dc2708e4f02b21b0435f92130eda01fc00f804f009a169415e850d29063aac21a846122e63a941e783b4857b13f40678ea880ff01fc16e806d0586138425b81471c9e056435f876d0d82484c02492b1003e0de4027804d057a1434a41846122e6030c09f85a51c6e38c41e983b4857b0de40a384fd02825c1a03fc2dd00da0b0c2708e4f02b21b04356807f1c72021406c847322e6135427e944e80ff0b7403682c309c2393c0ac86c10d5a1afc1b5923100924ac40208141290645cc72684d51226)) (q (ReplayFast.packedGroup 6 0x341e445809d13c933be25a96f299a701dc91d8d4499a301e49044ca78b6616f2238d7370ace006c1b44167802a0d8a055c5f7045e0a0c23881670bf608bc6538cef022e02aa653c47102ce17ec117963d1a0e03245f0447188e2334c01185f70bf608bc0eb828319a201ac6a781c11c6219f4909804d01e6029c6538be099a734846698167045e17dc2fd828326ae33be5f080bf026633ba668c5f705063342055c02d0155354e01b834c9a9300d40554d21845e17dca7d4cd3845e34846694d45875a5e3a690c167045e17dca7d85fb01924d5c5f04cd38bee0a0c6834c3f842e06f493141678bee08bc14185f9291634740118c3f011233bc00b85db0bc217ec0eb80c3014e341c0798135022e09bc6a28cd1035201ac0268d2d0d1206d4124921702cd30fe11785f7050630fc5f04ca7845e17dc1418c3f817e032467781331a0d2f862fb828319c11a3ebbe85f70bf61a3c21b844115ad1a3e2fb868f2e8d2eee6538585137d2c4621d8c1c8d1f10ec57a44f78d1e0f82238cc3f08e213dc6b4837b1ab913de1b58b1088e311c461f8bbb06d617e42fd83451ac111c62ee85bb08e207bc2cc4471987e0dac918926706c2334c6af847109ee2f82238cd4907122eec1b5822f027e11c227bc1eb1a920e242dd8c3f06d613dc9188d6a89ef176c32f806b008217e42fd83d11bc61a6c387834507ce358c6908d5309fa07046b387d10c9a13da6f1c2192462354a6a4cc3f06d617e42fd83451ad130fe2fb822f05060e0c6a74be18036005495b44718bee11c41418cee88e317dc2fd80c30506341c6a58d490a1211c25ddc37f06d617e42fd8345070e35a2588c5f90bf60d124c3c615120f16ccbbf487590ea3fec0da903c90eb06f40e08fdc8edb06bcbce86c282b305640de81c31bc505660ac8df883f75b0cb6f40c18bee07ec060917507cd1d4e04e88b88a0358ec0c744f793aa15e44cf4433856a0adc588436f86de05540a5887486df261c0a48880818307ec06091af09fa0f9a19cce891cea06e473d41f59fb63a1a060c4f703f6394c2f285e70bc6185430b83e706ce140427e8141028604f426c80c10b3a0a848b983ab003200549ba93f7024a0dbc37696b121e61d4a060c1fb07ce13f48bd80c105e651a2060c1fb07ce07d430b8615229204f40a1814109fa14041b384f70b7e164c19c81250866060497180c106df5c1c1b7890708a623aa1b7c447087a23a2060c6ed0d8e390c1a28bbb019602743b680c106de3b5c29c8c109777387c36280c5084a092472e8d8b1cb20ecc59e443383f6394c1f3813d067214040fa81250b7e169c27e81410c2a0d9c30b864709ee17dc219919327ca2eea219d2e3068a10cc7738e6f017a3e1a219c433018a032c71141f5a6ea07d400981d5054e0172219c1251f063e147288dcf086525c615b897097af2d3c5cd82b317ad2f165d28b5705662f8219cc4f703f60f9c27e917b0c1a0ce227bc1fb187e2f1427b4c3f92420f9a5e2c1fb07ce11840fd83e70bc6136430b85e50c8e17dc20c9173178a4f9439396e71e965ba25e2c27922f52eee5dd8a6d15762a5c61f88a697772eec5398a7b14d62284223835702923f125ddcbbb178a22b454e8c3f829248525e2c0b3088e3cf41bd8f2497775acc5728aa9117202cc0a48ed4970316940f3440787de10b20fdc5c503f646bc8bd85e5026e101c5c084f70c8e144c8c0813d092a56bc9718bb983ee08c227bc5f709ee19225c0c5f705e64a5c27bce5b096e4602203c5c503f646bc09b86170bce45ec94384bf1ca62e04203822f05da050409e8fe717724604bb180a700ba13dc3a988ef297a5c1a5dcd6c7014e017427b875311d25f3447547538dda390c3a982bb165a10f4595475396f210f45bb44f7982e308c59c939311ed101e2fb8b810c9212642e285bd0b6607ec8bd91af0bca097c30b85fd0bce4a1c1b385a7043612fc729814309ee12c4b63813d1fce1d4c2038c3f16722e1447b8c2d056603547a18f6e8ea72f1c5de8b6511ba2efc06a935c89ef17dc5c0864903f646bc30b85fd0bc6179c94385bd0b4e171410d84bf1ca646042418fe70b3a1d4c9b492e309ed2e062de85c503f646bc09b917b0c2e17f42f185e70bca4a1c2d3821b097e394c32382f30a26050c8c0813d092a164c99782a10ea613de27b87130fae193c59c8bc72de22e123a9c6350c722e1227bc74b2bba517c27b8407182e30ec60485f50ea5101e3278407275a1f7227bcbbb297e2ee2203cb07282e2d920fdd2870b7a16cc2d385c5043612fc21a81fb2526101c23084f724ee30d431a95d70c9e1f5c3ee871b17024d44a109529178a2f0c5bf82e7054e05244784bc58dc218d410d85f715064bbc1539429178a28c44cd88f305ce564407f93c2aa5348dc54b54298f1217dc97782a7285254a4a468993095621daa94ca270956223a5c0cc0b183a17d4a948b80ad9f16845fe552989522ff29a8c4bf0c9e1f643ac93511656469426c8c0ca6a30facb4780b314d930d67298aba880f07ec9498435250e16f42d985a70b8a12fc72984df028604f423484b307e2396c24a85931ca654a461a8c09187612942d085f3080e18bc2f382a1170a18e49a8815502962f1c15588f6aa53575c32787d70fb61dfca94961d9566129455555d78c125872a94c63528be13bca9491e902aa) (q (ReplayFast.packedGroup 6 0x145c73d52fd8bea4bf28e6d1cd0499513e302922d8be248b2a14c639046a1ea29fbc5150b924e9c2cc44e5856a52d497c94d50f7e13949fb541788b64be29fbc71b2df14fd634e856ca7e31104a2453ad886e24e29d1c2b50ca5492e0c7924b03254de6893859ca6e71294add536383820e0c29c8682a6bf17ac11f823d2c410f6e22b83db099256529add1e70fae1bf43b0967705154d4e078813d091d06860d09343134d4a969528360a6a32ad49a7caab269b0cbc5565343a6f206841948998834306849bc530f916a027456a530b8b6a0b3a95bc2b305762f1a8c5c3ad0762462a951c3cf26b54a1e095802d025149d6019802f025949be3c285cf0a75498e15281d12a4148ee1548e5aa42b4a941b2520daf2e058c7d54b1dada22c72900c4c52685478e2d285a114a9464e64a8cbea2f311349705175ac9214f27edc6392b793f1626f81430df1080e0e882a504053e66b8c92e29f0f06f47f14f8595d2256c4f4948d15d53b5671c86c3231e5002767c5b32ec13a1e11785c49cf70cbca3b4e298b9e4582710c14924dd387e3018ada9b4f05249f646a78c52034435387bc91db12ac4764da5803200540514da3813a22c26d0d4791b3a115422d8c6c9b3f55dca274d9da8f23274a3c844f18e5366e78880bf1d213666b8580c7019a38a26cbc2ab261d332e11782fa9993185c09c826e96c73324665930a86274c4c1898596832f083c0cb46c18d822d8a6cac5a52a99364e2d2804b095a553a6c8c5e32609331e1f7967a8fa357d456e87d10bca179c66387c915ce13341f782a725f2570cacc4cc795ba2a346638d890fa11f2615387c89b1f074c9e292929b1b5e748c7856e9b17093c21187a49b130aec11a80b308924e326c3c2b72c05334e21d8938998f187453b4c3f80b6049249cc3eb065e12a420147d18c322bda3e4cfe7260d1b260e8859c8d5f0a9c351c5fb25511a8631b85f52d551a762f585e304d916c6053913a8ad3468c118456185560bfa1e2c13b2bb50db60b78e2086c70dac93341ff804a0dfc66940b78a9e5e6201cc5610ad217ba011c0b70d425db2006c65d0bc6165a000c0230002367c0068d9b070a0dfc3e88da0804700046cf8023001a366c1e28d9d062a0f2c6d385b306d1008e0ff8d8b0046010c6c481391d9d008e0008d9f00ee00e40118d8f1b4a06f42d8926283ff00046cf80770072008c6c78131026a36246cb8043042a498c0de8da48073153c0068d9b0002367c0ff803906c64cc41868d9d008e4d8c34841ff804616c46c740398a9e00e40068d9b0046363c1c78da51b3206f40128695008e07fa006c0011b3e008c6c7800d1b0e04fc09c81410266365c6c48da31b160854021807b06ee39ea124c36d2515003674380011b3e0f1c0118d8f026204dc09a8d891b46365c03b842b0f9100066d2800d00ea364c00085bb1b4d003634e80231b1e06f41248d9b0aae0dec00685b1842a16c46cb42498046363c0de869d198e1a8c6ce80470d5e00e42d88d970492361c1b0801925563652124c21504921b242a783668b6304d409f85b08fa34b0c6cc46af872200e234ec69d1b460f4c6cd83cf1b3a1a8e01d80388d3b050409b85b19d0e361a0ffd7991b3906962b3817987220d9a011c0230b623652011c0230002369a011cd87004606a4b9b82471b36030c6c58d95026204dc09a8d89269e368c6cb869d24e9008e7678d8b187e05bc6c6802302ee36440228179034a362c09881351b120a846cb8287042207fc2dd8da51b3e0e1c03b83c90d2907fe6c88d8d1b2607fc0ec89388d3b1a7435186cf0e561abc0b2816f02ee36346c881c903ae07649b98d928d5f06acb9b854f1b3636941e9837b0d5d0d761f28510834b0d746c38d95034a1b4612e91f886bb1b441238001018600f46d38d8b034a04c409b816f26ee4d3c6d197370a9e366c93a842b07a61a8c395835c8da306a40b781a59b1a07046d240399b424d7c06781331b1500066d280391b1604cc9af80011b2900e60678d951b4200060d280011b1e00e46c385b184ba3b520d2c3d507960f446cd8d9f1b3a00ee1c89266800315540de82170076361c0998d8b00e600041b5837b0706366c9188d988077085c0618d8b026e04d46d18d9704920694368870f0fa100e60618d8b026a365c09b8da30c9a0f5c6ca80af26be169c2d880770076367c6d286631c3e3e143ce92110d5e00e44cf83911b351abe215835c8b6304d46cb8219026e368c32683d70262362402180690d361abc38785b10a9e06bc9be8247257a36427c2c1351b2e086409b8da30c9a0f5c2d88e1f998e153c70f825e9edf0e341b04f4b80ee1a527a1c56706d13b560d4801701750e9e1e28309074d3b3e0618d869d13480401f4e878186362a73dc3c922f139d610587309cbb011410887249c4348349a6470983b21c22109c21327e1387e2f685e5198e153c2a996431b35065e0228196987f04dc6d140018aaa30fc0008009254501fe8f182df00fd1a7e9fa869f26a537e62d185a11481378e22a845b18f935ae5cc844f17590e861d093a296c30b7c7cc4b25964a2ed41598b6096bf2d7c5fa82b317652c8e6af8b2305762dba6afc2b7056a2c4a58acb25056e0ad458a4b639f56031c7674b17962e2d8a5b6d14f16bd2c8659082bb16d9351606380cd019e3882690c2a52a41) (ReplayFast.packedGroup 6 0x59347425839836a3bb2a44c92108c21794a4440fd9f1a03f40ac5445854e5112c1bc473075560d60a494ceb06717e48bb5145856645148a557358c6e5cd2913c441244d3da62d08f68a2cb45949c357438b42145cba158318b4248b223ec49d08f960be23690b6af9310545b34ffd9fea3f742ac8ffcac470f942e0549f896e527a988c4b70a15330625b97c893af17b447d81d3053d274e01a9622933b4c4498c468b8d1626746608587187926762c0857b18711a2e4ce89d30af2275a2b8c5eb0bce17b43458570b05b3b242ce4e958af644fa71dc4bb0841373e291816f0a9119de1598e950cee5f9a526c2d525ad291eb388a4d0876291a6dccdb91c75247648e8915099a24aa6dccdcf01fa03d46dc582babee604c5734bdf91ba03545df4bd597a62f7c21c8bd49b8f01040238dc689131224b7d582981aa595a95ec5a12a21008e21580229e63117c793c4b708413c867988f21079e3c9a798c3d3079a3cc2382d2bd050e1c14c13c6ad01b560961438b72a5d717bc47dc3f907ee007247cc8f9120a23ec47e92eab04710ec22689ba9fb33f647e385591f294dfe047937eb043144c09b850ab03f198409a850cb03b00bc0c955a7894a569a5dbc6350c722edac0dc16b041e072ac0cc52b039e1662c0bc2a503a20802c0ac3f9013149461b583e0917b01d40e19251256922ee45d88bd11b5604e57b84cd15b95606ac08cbab0230a8c14c5157a29e455ca7c580f828209d2497c92f110e15dc442492f8af61614497580d92ca602e0c289f2aee312b425488e8a1bb4374bb8903c9cfb000473e81db1d096026572843b15b1601e24885e90b31407e646844f197d379e6f3902503b6407ac02c13f02660bf4118580382720492c00c13b02495ffe02282070e495ff6af68443186537be02280411bdd5fee0a4968ca6b74d6c0fc93c4aff30744bb451758b46088c0c29174aa7712a4197953b1cf51166af68c2108b23272bfbc5e70bd615b252fd7f718ca169452f57f78b46168451f57f58b4616844f157f3855a22dabf8c5790a2e375abf7c5a72af95fb62da865cafd7181c26291c4a39b473417157e98c6e18e454547a181aa5f6a145c6fd0ec20a2c2eb87a08df70acc37d97da970b25c45c253d78b0616849eb57e78c0215fc312558b856a48baa29c58328a6562abf2c8f30afe21dabf1c4c52f895f86323850b0a2612fc0a38dd29c57031c715522f85c648bc912535ba6b6151a3a9c75315b158860e386c2a6b74bcc0c5854c91cb07e4b1048cb81aa12849ad48bb917a22ea001c0fb000522f646588e5057622f2b03c1472c0d5f7e45b809d15ad5ca6b948a94afbb1ba42e69730afb70accbd548cb856a0acc46557d982a25be276bce63017e3b5abebc5f5153525a622a8968afab0544b4657d395e222cc0a88aa2a4db49b497c4215842a084480e57d191ba0554477425384a60b6abe6c27b03f55f1615a94d496bf147c2a4932f27a12c8e5918b5ea62f034c98b5353a6a61252216c3ef099a10b2bd1c2bb0ca55e3e15d87a4aeff325465a55838b42560ab9bc1552e6d562e251958aaafb1824abe56678796599a9b8c1b926e148562ee921484930f1c1244127845e049a718c01f1c615036325940c998b188466252f189664bc2b84c0412f45552631a9548a5d717d497545d98bea1762a73c2a729cd4b962f892e4a34b18248d256418b425902a8ac4bb2a2933162ff8cc4ad530aa4b8454bda97a5aa29c4c49d2711546e2c1951a862f0c3418b841e985b306461684c7184947662f88aec8f9b0e341f3473380664762274c0a3014e00d499943a5879e0eb427483a50e661f32bbec2a7055a0752bb6c033003a028c9ab819506761c82baec031061e0d22343c06f0d0d48562f185eb242956ee28b8577087656ea7b4c4a5065e11347b4574788b6535c8f453d78be21e14970878b0b924f5aa7bc45726e61dec3be87890f6e53dc9eb518b8f5e56143b3918b08f55cdeb7c922f282d584e1f485e92c26100aa71d4e30c514cf6263933cae33131cb2a46a781661a9ab8ac60f1d295c2e2f897acab6f06ac9bb95b6ade75dac2b756f1898e5f12a1fd43f2a895ba62bb85a325c159de0599676adbf161c6eb5227a44e5122b61c4c52679492e117924b2e115ace30a940723f250eaaddd5bb283d5ac61f58603089a128c8e095b10f6a1ecc3a58755080a02f421753e9a5c2188c2e793e8ad570e74938839aacf70aac72d5677857608d4bae565582a2374ab24d48d2b1248e2279d2db24aa0f64279472382aa113c391562b846a1842a09c609056a48dca0991c4ac1f050c6cb539989420354b1551ad897246b223ec3ed273211f404d9654abb70524b7c55838952560aa64c5f12991575e25c9714ab871144b07455b8a2e156a3aec5f30af2145c2d091851bad1aa6354875cab7753d429d54a189560274a508404ab335d04394914aa67317ec99c55958292454c936d22f2df13aae2288eaa9b5702cc6d5515dab3a49b2665c2a9199514f63c4874b0a7a18fc9ca41e9809612b48ae81e8aaef16e4959554f8c360b64136554d8be617d4608424581260912a94c46b07ca11b2a72c5a52f5952f622e844908aa302a636d4bd29ca303c2238c6caa43046417a8162a407011490154fba58a4dfaa5fc4b90a2551e67c780c31ddd51a6230917aa8bf))))) (q (q (q (ReplayFast.packedGroup 6 0xfac55595dd28ea05f4ac64251a2b60ec460a8ab515563dcc309832f149a0274255861302fa094421a8cb8a2b70ec460a88a70bee1cb27b9ceb70bb238360e883bc982b28cc55a8ab908aa2adc2bb8601180f34c45554a3389b64f8a514c4d72a590ed623492688763394c1d883b5182230545fd85a102fa176460595dd2896303a1dad15b21f628a41a283b12a9a4c2c1da947508ce46dc8d08eb700ba3dcc6038d13146623d40258e0c9ee705f47b987850aee1d3438e9178a36f05f461c8c03185e30748d08a2f0b4a49fa8d0c5b52e7d0ed626b83b4a2b70ec451482ab096a19242ed82d125ad28a6aa68a2922b62ad487d947526a230cc8bfc5a1155530ce0be8785270e1d342e595bd18653ade2d18eb6a2f3301461893ad183d45962da86db0cba179409d8490a2b717641d850fb895612a44734bc3865e56ea514c3b1096a0d14541954d0bb25774a3a846717864d446b18649055a28a42d1817d270e0fac5574a2982fa28cc5128a2d2e9228a25e1c5b51872300c5e18c2f183a46842d28a2f055a1924a2485db1ac61ef432e83b722fd17662da84d72a721b6c2f2813b2f2514ce25584a311dd14be30183eb046a14cc8b2852f0a6e1762299c60307d64b8431187b50e9650a4299941e9ee705f43c292e10f1617243028e7b16513da69c385cb2b7930ce6038c33275a30824b9c58512e53596254832f1ed217242e593af28ed34c6ac194c2987b11548ee4c2b838e5d92614c39f1c713066b08939897ff1494b7b48ed893a23b25c1c1c70b312d3693396f6966b10ec59643b187622aaa3b5c17f2df63b221d8caad07622ad4558832f0b4235921ded2912ffa5d921d8d54d07622fec5ff8b75220e05f46038c0307da30141de8b290b6f16d496e43bd8c02145c11a90fa87632e0c1d883bd0c3216dc1678e4a877b34c42d083bd181a30acb428c29095256ec60c43bd9a621684aa683bd0ed60fbc605476ba6162cac11a8c15182615dc28b8b4d0b6a55340be876b0f1a4d044c9973f030a289a1ded30b0b4205f419783ed077a30f459b8517046a183c34591fe877b4c2c2da83bd133716142bb899a877b0fb4197849f0b4205f48ad8b35046a18148ff8f690a2a30c42cb839f183e334c21d874f0e9246dc39d91b501aa0ef4ae48f7311e5456e19785a102fa145c30095bb23fe08d45964d31984e16d49858d310c32392e2928e390756463c00d958e9a6330e461b938f0b6a30e49858b330c0a3044972849f02fa34c461791790b4a28bc96d83d91c963072698cc3726162ccc60885b525ca30e44cc81af2ece16f40ce93bb1a62518482a43b1aa9a05f41d88c27181a30ac2d084a90f0a1d346698c1887630ec42d0849f170655340be915b182a1904381922b18264f8c71c86f90d8612fc1cf82b1038e07242eb8288a45705f4915515b87620cbc2da85a1093e55340be85bd07b200341cf915a801b16d400685970286178c96b43b1970655346088bc318724b941d89107186d0ec624f91a107624e3e2bf8998a5cb2c4461c43b18b6a0fb424f93e10f6a1bf43a5876128e20ec423d84bf0cba178c30d9765288e2cca8d0c5b52ece086c96e91a116654b7630d86b322cf050c32e4b8396fe2e0c5bd8b77065e16848b39584a3bb560ca765107af86463cabb50fb8cda1ecca994f7387b212fca4e4d65aaf256126a6d10721f611e47b9499d854a26726a3c2a701d24e3c1d495ee80bf017c9df802d083d33e602f93bf005e15320bec63502fa2aea611c43b184505f67298cf90a3e05f42da932f2625344e60a9689187133e6c23817d28ea611c0be846702fa0d149a88d6499d323ecbbc801c99c712c426b85e90bc6123c2c7953882fb394c972817d264a11bc8ee92e525ba0fc40be84d72f2654b409c827d19c602fc6784b63a24e17ba32cd1c72e1a0ac425f86da88b3147cbb2417da5ca05f422c809b25ba477432c816319d200cc016820313c22a5c31e863b114e2aac025814916c533a696e92e502fa116432c816323ba12cc30983f10bf633e42f780a301de022424a859505420b5454b8a6d155e229c0598ce899f3090c051465982fa4b9430983f10bf647749c7809f0142449c2f783a90481116630984b308c261220bed2e507e24b748ee865924ce05f426b97932a5a04e413e8d471a9a33c42158aae82fb196497284b307e217ec8ee846f083200d4187824108b20a9c07494af02fa545222cd2e509660fc42378419006a477432c830f048211642fd92dd02c6344cbe895af0a3e17bc30d922919f20524b534659a5ca12cc1f891dd25e25a8c24a84d701de11bc274417dabde0a7c32c817cb093135cc0f57618b725d82a9cc4d70cb953d673d94f512714b9631b85b5308e309496e8bbf0c7a171c31d97670b7a394c10d83d91856306422092e52c1a1c6c25f953905c1611e2da984709b6198ac23c2d723b933a60a48ce8affb14a41d552ddb08e477496e85e7027a464296ed2dd23b91166bfe8458b08f477416586daa3bb18e4541516796f210ec5bb468da3ba13d20eec131025d072631b9166804f009c0ee8169009a1a340e4584583a21b24690c5eb1a411a9e22486a6a5fb0fac97e58438b425cd28bfc4bf22fd414e25f95d6a02b40540da9052b083129cb06583f88aa0274a9d583d8af615cac1dc4b10c914c7e259931eac9b) (ReplayFast.packedGroup 6 0x2c697c87b50f661bf43d492b72f562e145ef94ff029202c2198c251187623dc302817d1812168425683312459189e128897116722ccc58388bf1632189c8a08627086a17fc2f884b711ba5be40a3850d165212fc2d084ad0f9d23762f88713165216842568e568c4f052493640b5801e02d4313899304a225c446e88e717a605f45888bfb0b425dc45954b1182fa10ec25596cf16551dc611a860505c648bc6e9968d239e1bec8e687130aee16141eb842301aa1bf42698caf0ee2485c90748e79622304246ec17d11d223c446e88e721f61684595c5f10f2e45b43eb821b23a253e24cfc17d277648624c9c0b504a221266118c168c4f02d459a8b2a8a372d94467950116f902d600780b504a218144b8851b25f21ecc37887a9046a093cb5394ff0292189c47447a996ca5424467451b91ee60d45e340b584a22ce45998b07117e2cac2ff84ab271e3f6a007cbbd001e02d48ee93fd25f21ecc8aa851b15060aec5599701256e2ac228dd2f90f6a05f45998b310a3648ec4fb8b29094a564228dcb3125f21ecc8aa87b50bfe05f45978c21098a3934ac8960d0b4e5d2c4fb43318b0a267a05ac00f28ea003c05a93fd15064be43d9915515665e8c5574325985e5e8c60e40b5801e2ef4128817d16722ccc59596ed16624be425187b5016a0ac4ac889f724aa051c2ff8b31165656c42638b2c816b094498a8b38801f2ef415584b923d62ef453693fd15060aec00780b5086a3adcaeb8585097e264c4c885a109521f1a05ac605155a4be43da874b016a161460340b5932a24e44c8400f98222c444cc8eb510920aec11a86050be205f497c938d0f6a1ecc3788c03049a3074254819b07d65cf405a87a906620c9428d800e97830ea42cb4bbd84a225c49fe8a83177a455c5e04c1b985a13142668c1aa2af5cdc5594bbd94da2a0c128897127fa455c6c48bbca2af03cca1292910163138411a85f1229e4d1c8ab91ab0f6a1edc1eb8d8901621bf4b988bfd30861dbaa12cd8918392de65be92c916f14ff61288aba97832f049648bbc8c4f08d4302914f268e455c93691ab0f6a0f5c05e97371b1202c437e86270ede5cc29f0c50f2a5214329ddc5a116e94e3e2d08b28a62b2cc49648b2ca56f0aec8aa86e90f4a12fc95b97aaa5cb1314a1252d99ba61bec25f92b781a65152915d79d2b55454e0b08560832f0aec11a85ff22ae453ca8187b50f661efc9a386fd0de21c6c1eb8caf049a48dc03c8196a0a7583caeb4eb7a0a64ffa5c2d519184d23b64768b8511d13a5674a88e8970b12ac2508c0c92e325c458c8971256e2d924b8cb85056625c459c4dab8be64e2a128ce5304a130662d19574945f4b5c36d85e7027a0a6a174d255026e1b6a128cab911ea0ba41288a2f05961be45a68ab50d5e4b740be85f10f0a1edca998ab6969b0a8c99c42e9956a0ba46d58eb685d323d49858c1905d22ad447a915324562acc2538a6d13c205f43028b4d23ba5ba455b522b84a248ec558515391ea09449d588a69b57468447a42e991ea454c60c915b04a248ac4538a6d05d22aba5a6c5b50c3214945a68e3885d312dc2fd86490e4e2ac41f884d72f261b6c09c805d15560ba40258daaa45717ec25b872713c1306647a930b15062ad48a98a6d2f5e229c60c83ef155d30662f8817d183208d42f8817d25222adc28b943ea2a709449d588f4945f28bc60a8eb6945f300c2d28c15145d3f16253922c9c8312ec98a4c379f8a4f8a59bc57f186d23d647a8b37095a2aaa619c5b50b792cde55c8ab511ea2a5c8bf8b368ebf1d7c2404b378be605f40a4879724321ed415891532a661be460f48f5966e587447a4c219662126c5974b3791ea229c12885fb0e5a2ae49488b370c0a09442fd947f229e2a0c3da87b30dfa1d5411a824704a217ec2da85d92456178c2cc81c722960a3c5de96a725ca2efa59bc2510bf651fc3968a6d0c3648aa47acb37184223d447888dd1c82058cbe888ef1866186c13e846f1f5530ce61992d927dd3086128902d187230829a8c2b127dd30e675b8ab4984354140be87970f6a2ae48a98aae966f05f459b8247184223d447888eb2f5e4d42610c2510bf651fc61c92911d6e091c9c7817d2f66308259bc17d166e23d447888eb0c064d4622495bd0b42239a59bc2510bf651fc61c8eb703ba2cdc596844926a1077630d82d903b94e3e0be97b1157148ae2da85d90ed71dac1de4c3984a217eca3f922b145e30e42d28c02a6a305f4bd98b36987305f461c97b11839390647a845b11dd13a672084e8a5cb0fbc23a842e96f7233c2508b7aa5bb4b7425684a718014b7647784a511cd4b6e0998f1689b7061455a41dd89b61982096c1dd025947fe25d841b08420fcc1a491ff00620772948cab908922aba915cc390892307235fc6bf1f39487e159815527fa58aa8ffc9d306914776aff8ab2a36f56bc97851799862110460f517782725e6a1d8d7c12549020690d8ab680470204011425184a20ec416591770c264b5a8bbc3b104a20b2c37c921f2bc60b2c13f861b04764d249ec937d301d456e26d93d89ee749548bb8e869d2b23d421d88ea84a3094455646d5830a523411187910daa3a52148c291077909467298250986715dc38e88f2982b16d497381d10bd6178c8c4813d0cb9094612894752a9a577455a8c1517fa16841978c32982b)) (q (ReplayFast.packedGroup 6 0x300c59b8bbb282e12943de877f09ea05545e94c038aee1614b30897b2e6e262a5fecbfd08b659825fec45b166d24be4978b37098e26f2497d661098e24ba5e9cbf30afe26220c8c01b002a06425bbd37d26ee07f22eec5770b0a16844d442cf8bba554c0708269059e17748ad8b7d0bfe18d4aa989992aae169c1f28e8701a608ec151862101da3f9c0af949f0a222f1c5bb8435177626f49ae91e32b790b3e16785a704d2177411d82a31fce4f645e94bfb8b762dfe09882fe859f16f42ee955301c209a41678b7f0bba0f645be85ff2aa603b45e38b3708b6542cb064b35895a311a2eec5dd04d226641f28b3508be5aaa59ac5dd04d22fec8ad85a713320f947438b7d17fa52748d684bf16692ff65be8bc7177622cc5fe8455190a15fc4d94bfd895a17fc31a95bd177b16944f64b7d96fa2ef25fdc5dd04d2555c4cc45dd84d217742d385b517a52f7e2bb85852cc224bc93f89a897a72f4cb308b7d0dbe24ba5e9cbbd137a1b7c59bcb3713912f1e2bb95c0937b26f42bf8ca0977f560465645dd859a17725dec9d50afe330a5ddcc630afe269a5c2c5770b0a598425289a896ff56942bb85852b4e26a25bec5770b0a2762497c6210aee2eea2eec5dd125d2cde2bf8cb68bbb5cfc10e8b7d0bd217745bf421d82b60aac25a80e3043924be2df8b372e7e0bcc49785fb1cb62df42f48b7f8bc614a476483ab0b352df62cb859913370eac00d81d4925f09a459b973f05e60be44cd805d16fe2df409c892e96ff176c2f186490b2e24bc24384bc96fb09d42f685e10bd63b242cc4b7b9b3e15dc6f14b378b7e09a4b9f899b04d61a745b88139028260142cb85990c8e370c0ea499b83564df42958598925f09a431080a708d63684376892f11652666a8d899b2a362cdc4cc417f82fe166a10ed3d30439022e9a9808b092909a65bd82692aa618740768ed496f709a430e86c30b66241cb9f916296f3128c25489a496ef23f48c684ad1213127c4844b758552492a598c44513792c1e2d9973e943f188423748eb8c3a02e41374777abe252d2218cfa1083e12cc26f435f8bf60fc42f74351943e2b2a134c5b30c420a0c3bb835104d216f430e83e502861be458384df034e0fc425981412c2a09bc2b5823f06be0e44515801c84d316f4218877706a2188414193e3166209a41f2813502765154c158f148e6f17ec8a68b26886316f430e873727c618843bb83e505062dd40d3835106be0e441c688eb2bea10c2475c8eb1c752dd630e93f496cb5cec3eb4b39843616fa599c74b27592cae4d7844113610d461a88b330c422cc42358b2b026e095413386c0965718841a8861d02862caa59ac43528dd2cc630e8906960f0504b4e4351a7c62cc4599862108d6368430e828323821ecc3aa85250b66241c76a83510bda098c6778431a1aa48321a8c61d0ad60d446a585ef07d210c413481350d8110c69f18b310c3a09bc86a80af08622c1a599c5b316652cc62ff8b309667555c3bb4b318c062c1e652858513851dde2d98b070eee499c71c4b2f827a1252596c0c31e212c1e30e8b070bf64a9439b4b2b850605041374b1983fa60741004b078c4252f42368b06962302ac1184b07868a188414190b7034216142c48ab4945738dc20d499f85c2086c2e249938bfe126c262960c92e71ccc20f47a987e21ea24b8c4c72d61245e31c959091e312ec2f696e3067e4bd2477c09f0e6507a62d281e891db1284c1448eb81425b6a474c13904e9237616a9444919f069ca5448cb8a4a2c9a45fc2b12591223e25289a68f5317ec8ae47758c6a47ba3b8d44b13791ca604486ec8dbf131c220946e8c4f0544299c4c7244d14be96489168a370a94ad944d3a9f2557cb4d4429898a52bc5154331a1f65dc45fd432584365a6a145c2bb2e02131406a828b0fad02d60078ab881634864b0387ce801f003c53680b501624a4497c87b50f661bf41928a8305765eac95b9694864b233c6c488ea816302d4536800f01623a5419288e706625dc42558bfa866308d415d86050be20cc421486f30fae362c60544299cae16845fd433188762aba192cb7f16ee12ac5ba85a112e65322058c0b514da1814058800f25f21ed43d986fd22aa1bc41988a83057608d49a396352356093465784d3064a10a429984a7181d10a60b583d70c0a17c40be8fdb2b2216841098517285210a45fe44d3a5f21ed437e8caf038e1eb406a80d3046a1ecc3788605057609349a3963507ae12fc8aa85f109c22ad426984b109220fa49fb942889a717c40be88ed181a5644297981b09a61dd436f4331a5f21ed447888cf057658d42d3973f11d205f444790fb2b2102d6536800f066102c6007825112e202d431383310162146c5bc91430e521ea40a497370ee11ea6b9b88ee8e5323c46178151117d146e97c94d50a361ed43d987bf0dfa4adc38d97ab2f3e03545df97d9184902c6313860504a225c42f880b1086a1ea454b8235086a12dc270860502fa232c46e8771028e143425f93ff238a15dc2c287d70fb21bf437a8caf2f56093407c95910e51237611a843511ba051c28684bf018a3d2246ecdd3239e108c47548cb896e23c445f81470a1a12fc09e88cb184e0fc4bda48bf8df64b645c247a9896e05f45bf8b65119e1ea40a3850d097e2dd48e285a1095a19e23d4cb7f1ba6267c25f91b716f5) (q (ReplayFast.packedGroup 6 0x4b8c0c59293232e5cccb88984516be60cca338a6311dd251e5318b9091df0a0c5d847298d3a04fc4e5451382ba17e4154826708aa2f7c7b941a782ba4f3c28e81a7061a16cca43434182ba0d0428945238be216242be8947110a4f2c4d4451382ba147c0d34331866216242be97cb11090d0600d8015031a5aea115d1c125f256d2037ca8d056a2a82011c1390e510016011815d0bf2148c6058005067a4c1429085e90bc623bc71e40059816148c07989bf0c420574011824713764a4c1a0846b17fa0a0c28981d703f2529cb5f81ab26d2491c81c907f1c0606ec104806f0d0e08ac002929d0dd5144e94983210a3e144a5fed2930bf20aac32484b5059a45cc0ad92552dcd27461b4839a8a2733144dd851323821ed43a592450b32169c4e88ad90806507c2e88b932b7927464dd8513296a2e4cb9e86df1805144e4e88513094612942bf89a093a3300c5bc84a90afe317a291c02302ba148c4c4c33d2525148e4df862108d62624605920b13a2148c50fc22f055224c609f813305fd148e09c862108d626ec05388ff02661bb4439857f0a4652d449849d1937e188423589891816057401180a726be274411782a926b64ddc16682ff04ea04c4b7749d1937e18842358989181605740118cc5137623fc8f989d10bc6151c19083412b6e491460696e70b320e7c2d38a1f17fa300c36f89b8981b029c2bf930f037a39e24c4c9bb0c422622605d2e302b9274616689d0937726ec5fe8441180526ee226843b193615fc4dd4c0783d64a0c0759172943f47043da874b0be2287ca0f85d1115a2afc6ca89e6980731fc2bf89b097fb31c42bf89ae97e718e45cd4b93957e16944f34b91943e0fb4b904a1fa602100a4dfc15d00464f3c30e943b0a3a5ce49af85f90c4226fc50f828326965bd4235836d011a02546cc4a1fa79e0d04a1d973926be0b340ad925504e6063496293571b9e600ca0c49bf82ba008cb9c8621014e26fc141816308d636845d849bf82ba008c58393cf068250ec4cbd2450d8526565c884411725242e22695429207549448548f38292238244dc1512db1148e44d85a512050c462d28cb8834f151c9448548814b10342f74023804618840ae80532d7a0c4405285ff238226fc3de85230efe26542bf8c31183e069c479499590ee26540d38996814b029450f857f22f1287e4ca8441132d029622b80a4937f17fc2c4857d014a2fcc4df8885098e61024c0d20b0401148eac389808623008cb5e862102ba014c50f831117fa2e14601825b24aa148a601c15d0bf2300c2f485eb0bc657b45ef8b36980705742a38549068657b45ef970724aa4a6a5fec15d0c42014c50f831104ce148e28f85470a920d0c96280a3264a45ccb734311943e057431080530bf20c44a3a8523014e2e14b83826104ae147c2f74b8585f25b5a291c2670a46582cb1c85232c16057401185490bd6178c5c2452382ba008c2a385eb0bc6148c5c2c2cd17092fce2c4857d014a0f744d449d193a2151c01b96e32b6e09d24e8c5eb13a12f7e15882ed23a258d24e5c5eb13952f1e60d94d4977715342a4834325e52ec674980c91f552e160d5826c966f097c13a49d1a6ee09d24e5c5e304a926261418163014e3a4c7d5930f0afe0dba138c4c11979099ea13813519950956adb8270834f131cb8640a58b1215f44e5402382ba18749e7943b0a3a00dc0d3862102ba014c9e7943b2bda11bc4c480370a3a187412397cf068e0c448cb830d014a501ca43934b0b4e0954133920d217e43247498f1328de0dec0114989a79e50ec01b851d0c3a26240d3c5212baa069c39b4989a79e50ec01b861d068e0c4418694072696098c12a8ccb2c7525ee2bb8aa492f3112422a8c6e8d230ad4a8845dd8b4a4e1a289c4a3094a312206ec45b23821efc38d87bd0efe1ed435b87b702aa17c425391e909ea490c17183c900fa082c8fd86910d26169402592cf0d5a3f6cb9a810901060372167c3372db509a62d0975482bb25e416a8269131225ec4c485130afe09a42ee8b7d0bfe0b3c5e989d1125a26640ae84b907ca143c25f956728dd27464cc857f13160f940a4924308aa32144ded49f026e3302289c269059e26245be85dd166e12e40ae89d113320f9466085130a1e26cc21a84bf137a51bc1f5855325fd2cde5e98b7d1332220c0a4897b0bfe490c4c5c21b24b126261348bc6925f15dc4b045dd92f2177416ac2d5111f186c96b45dd92f208ec1348b7d0bba2cdc447857f125e0a9c65092c927e20ac4a228cb10936331a497c269059e17745e9888f0afe2cdc5be892f1259223e13485dd166e2df44bc823b1312223c15389bd25924fc466382b1288a27124c4c26916fa177459b82cf17a6220c497c4a702a22cdc4979227137917761348b7d0c6a17745ef497984d20b3c5dd85a7170a25e45fe497b889226f24bcc99907ca17fc4bd89790afe2fcc5d882b52d1a5fecb1a8147125a10d4a5f49798bfe25e44c482b50ca2300c3ee497b8bfe15dc2c2897b13160ad4b1a968d08aa051c66089b498071c6c4cf4b85977609a45c28bfd8b6a2df25c2c269170a2cdc5dd85a70dbe26f25c2c5ff0c6a0b3c5dd85a704d215dc2c2897b13160ad432891550be22e142ee87c4977709a44cc95570b7a09a45dd82d916fa0ac45e38b37259226f25ddc26907b20b3c3598b7d17fa) (ReplayFast.packedGroup 6 0x10ce5ae843316410216042876ea2a316842d18a3c8d1b0554346514398ce16945304cb58c6a18dc65a4c5ba3c6316a8a0c5a10b462852881c5f32a6943f6b7c968d0e26169c37e94472ed142ae254958ca08312b402594989da3033c0638ed099735ef414c4bf18b4a240204cc0eb01312f162e393e8892b23ec24843f781d212d41fb83a909292ebe2aa855320810ffe3d38cb9270e1e341ff4b5d975e2fc41598b5c963b2f1458e82bb2da22da2632c6352879311e31a863718f52c6e8e891ee946f2c6c2d085a3146d0c7e1d4831e97af42ac6328c86963729242d28c4696172f5c58d82b5056e2c2a46dc8db171e012c5084c6586520cb463250ab86560cb46254c1f983e42aa7c9c3a111753dfe62b8b3d056e2f227a4c5f32a3d32ce91e8cb29e2f3ebc0618f16976718e45d94c95992a464cbbf84c119553a2e7458f0c98fb31f41948c5c988b0cac1968c449daf50740da8f929d333b5c0648e989c33510493e8385870a0e247a44003a13a3dfc83b90ef1d86000c70c40fd81fa0ce21c2cf4907020e1488050fbb0020bfa86ad3591e6d3d267a4837f070644c285fc5b31c7248ac3614db98b662ffa362cdb9036a1b1285bc39f279941a625695909fc312dc3934c8f88f2323a7edd039018e3bba7a5cf4b0d2a01ac7004fab9f5615542ab90c49f5740cc2a9903e9c0b434485c83b91c09250e4a4894312821b7c4a54f73a24e16627a4d103070e43f27a2cf45036a06e47f64f45a05206fc7f04e799cf206e4b264e799cf202fc77a4f158042007c000406d9f1a01b40ac4c9d993a052c48c4f13a80a469a75bc4b52865224e44984ad146d3a4e1f298209b77314421d8c46985b36ec2568c2c9ceb2e2425688d69caf180c22092e09c771684a644e3788ae5b648ce91509c5323f4a594e038c4a31fe3da87b70f1231fa6e8c6392459371e717895c9b87129491648f98c7e23e26ddc8a9093e22ba6cad70d262e5302485c90b159a110456848e788ba239a6c5c61916c217ba6c4c0a1013e4bca6b2c951030a277a6a5c545245901be0378af6939716942548329139530fe09c9229026630fa665d27f15e130be0a48c2e81bf02ec04980de8a4712c4291400f8c42003a4ccc44d1ac91a2e4cc868a8cef180433b442d8c1210b2664c58329ed18ee2e3863a96c3179c5b04cc78086371a662c11b0826029a661c6091b15320e13b8cc898ff17cc93742e5894e0b92621c4ad1b2930ee24d92008c7718ec714470980f239d203fc07900fd081e1038708985f05544584c2d89422b02481c903089a552a613c2b127d92d862f68b612f25309601a834c90932124222845118e93016a21932724a64e225bcc45b2d012d7e5bc89b1094a26825a4cac709522b525a3c13f02660bf248fc3ef099a4e62484c91f095a2d7a47ec8fd180a2d2247ec44d08822d1a47cc8fd11f212b42508c4291f318f447e890911f1308e2248b529843180c3028b52983f031c7864c1d8ade52ec2b6976b2d41108619f803308412efea858bbe983711ac4e84c17856e2532602c43b16a12c964858c82962b2c5459245718bc215c2362c6c51b7637447a24b95972a12a45c4490d980a24325fec60117f92f4e22a8c88966b115464549bd87ca26f2486cb35121925ee4bd8bd29823322c2268cbc981f585cb2f8ad0981b319c2548c8885f709fc17d4c0ba96a4d82603d5a7134a129c43c4c05895612a4480452382be148a601c5d30a810cc6ab195551155095619884ab04a9231e46384ad167d26a644284ad13512ff6301860516a926064c081fc97bf17ec9774bbb955612b445348f791ee12b46044b918f8a4554a5682b709ce48625b0c4d7027619824b3c96712c9247e48f849f12012d7e2508c5a96572eac2528b8894c717fc32849cb93763da24dfc0a7000126ee2e8840293235bcc2de40058b6e00122a2caa1094a2a62052c5f90a8a02924b9c6030c022b824a3c603159904be0178033025d23be28e9407061a5752475d06916c241720aec33b02b919e625286792af91cde25c91a28e5323ec2474331934212b443d4255895221e20d3d8231655057628e83430e6d00160ae8005034e0cc49ad80190e520da492c83e51d0e4d7c99a85f90c420a0c1cb947f014e02e49718255180e5bba394c15d000a069c19883e51d0e4d6c9af93350bf2188405c828311d604d4a3f85b0866300140d39259066208c21a0c3e5194d0cc60ae8005034e0f940af92e32dce47cc1d584b10a45069e002815d0c42069c25b852106825b8c19881f9229a23bc74385c505064ce49a581ab0e5123be0ae8005034e0cc425b83410c4223bc2fc85210e4e07e48a681ab003a4bbc141933925c64a4c05c826b27a204ec09a814326d61b02394c1f70e521522477c4b7068207e48a685212dc64d2a198c00502ba0cc42e281a711de08c249dd2a10a1d23be29084b72dce057c1d5852389b2143a1a0c01106860d045dd4331800a18840ae805307b2069c25b83312d7a18d429183210a9a4b141a045238be2148cbf288ef27965b2c49d48ef9322144e2bf8c04868314842fc85470bd2178c4b943318a4218749e7943b0a3a5e2a0d3c62102ba014c0028341034e5af4b0283310bfe144c2e28c0b03ee23bc19094330962251a477d29302b9144e00283410c42057402981a72d7a581428981f90bf2)))) (q (q (ReplayFast.packedGroup 6 0x2f4e8d188f897135fd49a34b2189322916a6489ed13b3169456249bb88ae4dca484c90912ca4b8c484862104fe2bf4c058ffa936b2e2445c490992124b8c310827f080205846cb813f1e2d10064a292250f6a18d4200893512aa41a443949a5a992222c25689e292f35fd4a6449098c4209fc23e48f9a7ca084a23ec1af10e91006acf94c880574b8c2f8840100562df45bd863525f21ed41998b5f128a1e5a199c5850afe2be2015c4012c024b8c015935d26ca378c23e8333034d11f69a08d9e86675d7c0c2967085f70aac17d402ba5c6100423e862100560cccb0086230f6a1e2460794b30c6e3e12199d42304fe353a015d2e308025804bfa8df908fa08746058c5b005611b41bf8992805728dc31187bd0efe1ed43a58c5b288600ac578863f1642264c96583b7066511f647f847d16fa2dec48494b488fb23fcb00847d26ba4d946f181a729923044c05934088fb23fcb0086230f6a23e448494c708f924265de8ac50b46278a47cd6010c461ed44d28d8b12aa2514b8586351212275223ec78919162bf4ac1980b268231a2236cc4518f9100647c960125c61884236827f0802058425c8d97035e11f434583e50a47050c287447d9b2e0ac482984350972058415592e30c461ed4291847d097e0f94a4e447d8ec21d2c3c493ff191611f47c24523a17221d40d044018c424b8c47c827f137611b461683e508022df42de85a70a4610d44da94b50a6e25e2291c15f30421444323814313b1100631092e311f209fc2368c2d014e100429181af1ff63a5c81e8229033a4c3a4ecc15f05f91006310827f25c64d84a648bd3301a029c7f98e6708022b62291c9450a4627644ea4523928a531a236c62125c609fc291846c938f004c0d649bb814e1a2c7fd8e9721724fac6838185034126d64da8b7c91f30c8497188f91376271c5be8b7b1369271eb008c0b034e4d946f193b5148d26ee971832111f20874b008c7f11fe490c4dd94b516f923e697186d9068a0c8431089c716ce321447c8c591489321695692b098b30f941908b7d24e20e6c21a89b5936a4be2522ca4518b2321492587b5244a6022642ca371bf2168c2d0973d1471316662c8dbb17a628dc2d2973d149d2916b008623148a1ed49258c58938f4b8c1a2852387ca148a4dac7b50e9632142bb8585138e51c44da4c859a8615fc6429471196131664868c58a6c3115451b5323a2a22bc2925c7890ae653245804c59a9922bf2605cc592c02188c3da87890e962914605857326462b52605d24b1815291631187b50e9628dca388c5b0b4629124ddc9bb0c4531feb008b7b26ca23fc63f935d946e2ef4226915118b931fe63f844d2992322a63fd75f0a86532465d49bb8f6a17c44dd94c918fe32225dec5a11779466622891989d6f0ab475b5317895211441949316a6b360aca174729ae221ca29a9c2b1043651b2474c23b11d20a6a9a5c5a72e994d1ead094c8a66b147c8b9859ca62f17c44dd87b50c46171cb0449bb8e9626ea98ac0310a994bfeb7d85969b1317a46c48e3ca5eb1264a6452f38c42014a096c4bb014204b2970c5f127394b660a09454a59f53244b2529daeaa25525fcc1d317f14a6e11a828ea51312eca19527dabfa48b2937c2a31cb5495ea728954a4a72b6c06a88ac92ff18e44bf524b8ba2100c623523d81aa0a32018d7b70062080a8afc4ad078134c669889549ceb24fc2d289a09a63169449a49bb93761e5a631c4ad2ab52e260258aca967f4df4b0f49fbb07e11542e48d30921334c4311915f1915231e2d085a313f1084e91287b30bfe18d4109922d1712066c4fd85a5167d066e15d819a8427242473a890d256e231a0cdd2250f661bc43da86fd0f864ffc1eb85ff1d6a08d4657824d038e066c36182130b4a318a5c4cb890b4a28324a2d7f5128924f62ff8635244a48b43da89452b22168449e4c51896212425e1c4432ba127664ec89b9135a2f0c4e14b1b84362c6a4a2c9450b4a269a4bcc97918b651bc2668c51149d2eb691695bd16f21614b62446d88da52f45d64f8783823e1a645cc8b191248f44dc4d8d8b661b0c6c68e38a48f16ccaac52439bf228dcb9e8c512fea293a91ed48d14950b6630d82d9017209d24a4c8871356012c4a441e383c659acb014d43936651c44e24d339a6606e46a1522b8f2e1bcc717520d8af65902625cc612a82312a900c605046a4e026c5c883110221ec4cc8878975306745d44ce387e2338c6c54ca3830a3d22643cca3190d47ee19797429f1729440258c5498a3168c2d28c509b9f373c0d64eeb9f16030c7754a45947634c4522417b835a5e740bd9764a3df069c4e689c1086e26da4d2c9c9134a26c4b308d30a3d724a4487843712312eb634590d696e732041978c6091b323645b98151175947a60759814a3bb17948c64d1397ae344a8e7c5f324ad459e2da8baba2ce4b5a46bcb6f1756054446b431f863e00728e6c00d0ed6266c2f19764a36f0cfc98f51ad8b325ff42cd51abaf6e00b4101519d9bba030c6d95193817e00028a1c4ad0eb90c7e47d831e9bf337e48a1518d8276050c2485179803a0ea49bc4bc1a24e2f0400e515d8b4622425cfc5c91e9126564ca843b089a2e7a3b5c5b50ed52d76310858316b9456e11a82b32355040e0a48102a2af086c8e84b5daaae02d2590d795099251ba3b7c5a10c81) (ReplayFast.packedGroup 6 0x17262f886352a920adc8b6814d25c21f1c10683d7273d135e2f88e030b92171c9c54103953222a45658ac109ae515498f80d30136040a5d6c45f266630b23d0ca9914de22a454287a11581067e0cf91d49723115c5c84b9f8c723d225c8c5a127ae0cac5e24b89865a466244ccbf111312df656384ad1169224e44984a9095622425afc41b14565ee420c455b8af6156a16cc4b5092908fe11f82d8969b364431640b18c6a02c25a4c63517212c8624e967494a716cc7254a458c125bc24fdc2ad23fd1d7e250875e91e70b7447949d986d62f524d9c44d28a5269e304933c89d312cc2749324934b2b146658ade805700ac168d7670b6a08bc168865f0db6179c2ed813d09ba46448e649918b6a1c74aab868a92e3057cb814575830a1dc2018c1d12f6e00c48d58015263e3484045c3ab0d9100ae045802b25c62bf44b28acb0b0a15d44b88af713322b6425d85fb0e4d25c62ba808b12ca00ac310897092f30cbc56c497182c208bca13925504fe09640fa457581164b8c57e8acb12ca00ac45c897115ee161425685a112f215d454a49798c72395c572497181164b8c57e89650b0a00ac45c8acb25c62bf44fd88f915b115d6117947a8667534c916408b866600ac04585770b0a0f0eb9f85b312c1022e01583330aea022c81683c3157a2b0c4b88abe921b3934ab08992878700ac1998575205a08bca3d808b2d5201241e1815b059a15821e1c5a1181e48943d991550f6a1ce431082fb05621f0c2d385c107b20f0c1978acd14e22b44bd18a86811708bc04582cd22a515d62ba89792b4248ec71d88a915862434560457592f2568491287b50d6e38ec4548abd15865aa4024857492f323e419892250f6a1d2c71d892f91522af49db8abe866700ac971833312be15fcb9f85b315f10cce01583330bf624bc25d8726925f4b8c19988b311f22bc491d8ae9121b1314ba348f98bf63f82199d2e315a60ccc578897115bd0cce47c92e312be0ccc01e8ab491f34b8c5628ad3095248943da874b27d6101456f4575813a052c0844333897205841f2852324a9022e0b086212e0500ae971802b01160ccc6fc800512ca2b2cc05857515ee12943b8c63b173e48b22bac3330056022c2ba84d525c600ac0458333000a2594c05863b159627cc6fc85f1117212b48c293412d0e2c041a08aba8aeb00144b28ad913e62b2c19793b50f1e1d446698ae486670ccc015808b0aea1dc49d58005244a1ed431a89788ee30ccc2fd84b7234600ac04583330aea001491287b50f1218d43b88955276a56441908c2d07e24e8401e8aaa8ee348943da87890c6a41a443993b52d0e0c8459088a68aeb001491287b70c6a17c44f185a10aea4e444f545758bf612dc8d189e30b4200144d243338056022c97185750666001491287b5181e18d4ac843338aea001448692250f6a1e242d181850666523431a959106822d222bac0050ee1022e971808b15f9084e9338db8811700ac97189ed0116084a200c1612441022e9d5808a84274b8c01589ed000a17fc31a89d92b3e48b2045c00525c624ba015d2e30056022c109966f15f9084e31a85ff042610042ba88f92cf6363247cc621043a1614bfa8c07175915d61098401043a1614bfa8b5f034e52d2200c21d13b22de4578967f296908761a090be842717fc31a90bf13c616cc3618ca71b1a0d04bce89912976087499988ff177a291cade408b81164b8c2f88213128a3042109d2e30056022c20082130bf617c42ba980b0c7627cc57b88f90f6a2b2ca7284a51172245c25d93e5152915d6971802b0116100410985fb0be218d491287b52fea15d44d38ac32f5a5d1445449a78bfe084c91287b52fea1ecc3aa86351b8618d453b89792bea2b748d2821d15cd25e6ad095908aeb278c971802b0116100410997f50bfe18d46e189ea8427084c5c4896484272bf456285ff0c6a084c2d28dc315e1084e2ba85fb042612ec5e9457594ae48943db82a30bf619242928e390b661b0c259839f231e5e7452a959b0ae902161eb80848803022c971840115fa24f656c8acb13322bda200d2e30116303c4bc8c0f1489022e04592e3127a25949d58400927b2594486d2250f6a1d2c48682ab097224f44ab89552b06334ca628648927b269c4d984a91279243612a893c8117022c310890d301609fc7fd490d81164b8c57e48f9a9621892199c78914a6150a045c3332756243425b92250f6a1e2431a92e30c4223e40c293b5064209fc5a69591185a0fc498f93a10116003c93383731fe92c8622f9333185a564247cc4b70bf623e2486d3ab25c627b4bfa89a486674b8c91287b30de21ed43c485ff0c420ccc1558161121a24bcbfa8185276a45842ea8b21065e29bc13f82fd0562184455f4b2182c20aac91287b30de21884538827f05fa0ac43088acc94a7294cb228abc94a75a1c9a6492f958a1694a648ac509522b4a486c9ed0ee35fd43b84909865e150a3b8ca5329910cce19989ed2fea0cc4a644333a44a1ed431a833306625642199c90d13b25322015d2e30c4200ac4848b7d0d164eac4de8333128a24bc31a8c070ee22722199d2e3066524269718909164225142f88c1192ca18d491287b518174a744ae4b899392269c252893c96434b8c5908df915fa602c90d8b009643242401585fb25c62c84bfa92f523462e22590c5fb1642)) (q (ReplayFast.packedGroup 6 0x4702473cadf25922bc246bcd5f0c961ecc3df8a7922aa1c6c8e293c1177e4adc46b45cd8f7e1c6c3de877f15be2bf45788325888219620cdc14d25c6072c36785a50336089e01889ec8337066c11392e303960c92113c19b25c6072c45182271abe308499c8533229e10d4bf083e5001e162459845338f661efc8aa871b0ca2455c170422796a65654589419ba5c6072c451819b14f24b8c0e58c210c4a1ed437e8afd0bb22a3cbed80d515d1066e9718d5f029248ba0a6c02b25c6072c367857525c6072c2d286cf044e228c0a688f503360c96310899115f9066e53c8c211abe066c47383e52aae267c2d3978483374704b1a87bf0b4e16fc38d8324829b089c97181cb03362bf4519814d0a662d842e6414d984218943df871b0f661bc43da86fd14f22a3c159914b2e820b8c170816b029a47540ce8af88337089c0cd88f5854a14ea0cdd2e30396308431287bf0e361ecc37887b50dfa089c6af82e327fe0b840a3814d097e29e454791ed2e82191c91981cb25c637240cd924c91474b8c0e588b28d9f00ac97181cb15451ace31a8bb28aeb2bc45698a792fa6378c30295b1299e53fc25f82b10db62bf229dd47b0a6602acc1d45338b9a5edc2f5801501150cce97181cb1166169411386cf151e07740a4958b15f9089e97181cb13d9081e197840883970ccc11381cb0a76081c00295a1299215d2199c333044e168c31f82070056072c29d92e30062171c454914122a205442998a38844f089c01581cb0a76081c54c88a915962b0c2da81510d660ac417187150f6e1c74a998ac68aeb0b54565453b839614ec2ba820690ff12dc5ef453b840e0ccc0e5802b1152089c0188a99000a278c91287bf0e36052491c895486670ccc29d81cb040e00ac4548005153224f455e8ac30c3611340a88c2725ad0cce29d88ff0396081c002802b244a53243df85a30e360ccc91287bf0e3622a454c8ac32fb22a1229dc3310a751b3e11d85cc8a77072c103853b0ae9173610192df2f7e51ea2e3c2d51bf116e61288c088aeb0774565453b8396081c002802b299248942d187bf0e36089c199c23b1532278c12ad2df23ca51ea11bc21b0ce5089e1038005039600ac4548a99150a0524ac5422180964f0a0e5c1cb040e0b5410381cb0476088419884ad0b42001445c95a1185a48941f887b50f12089c7cf853b16fa145430e835e844f0c8419593a1114d0886103800500564b8c11085a1299222e455484d706420cac9fe83330c6e171c577862509660fc4999931f0f6a1ef49d0843501361adc3bf8d9515ed088610380051109072e12a81d70aea081c00285b903962f5410380050aea09540eb85b90396168401592e30c4217c426b8321065e0cac47a8221044e18e49168641296617343018703086a4ccc4b9921d038e494c1474227800a228c11385c717a5089e002922d0c062a22110ca870c72251c91641cb8b4221fc4428979093212b461687df11720fc491282b50f6a1efc9ff87c30dfa1c6c25f83d7246e1244113822101a61a4cb98931d0d9e08dc0e549798c72532419945b984aa15d410389790b722f560ee95a08b73081c2ba825512f200145ea894f0c7216842f884d7245a1904a5983210b9a1c0c21a933312e616e49d481c7051e21cc06a895a97a71894bf487b50f7a12cc1f89333263e1adc3bf93a1086a026c6ca8a8c92f3075c2d0800510fe25e425687df1172489415a958b0f7e4ffc3e1871b07ae48dc03c966292f3168400292ce84ab081c002802b055e2f4c4bc861b04aa1684198877109ae061419789e492f3168444285fb12f222e4c0584ad0ee12f4e01582af040e00145e9861b04aa2f562d0833109ae0cbc4ab4bd3800a22142fd896512f31684a6484990c9122162d08331299225e426b487f91465dd454a4575840e00ac2d08005114a2a042568639245a180c54e42558bf6396c3b5420784aa081c442887f0b0a0cc4ad08c2d14de181431287b30f7e1c6c2ba85d9159515d695b82b7150a580c01889e2840f21fc12a858500561884103827b14de181431287b517a615d4bb0847c8aeb16144f197f50ae92f4e37e802b0f4217643e349a988e6463a103c87f159600ac310825504f6221443f85850bfe4894a6487b50f661efcbfa86fd22aa1bc438d8a6f056e52b4a7c969b101a0f5c10d8227044251ec3988a8505b61b9c8a59741040e3fc2442c87f00562a6243fc88510fe56842ec8c2c90ff2214256825510fe16141988c2d114222e491282b70f661efc95b871b1146580c018888a910b168412a858509ae0cbc3b8802b0c4209ec4428d51289d2216971822914e200c4534863924f921fe015887f095a229243fc87f0c0a09542d0858500561dc426b922d030a0cbc31c89df153600c4540487f805629aa13ec1c72d9909564aa85a104fa15dc2c1825490ef221438e887684ab00ac12a85c912a1095612a8c07095a127c4d485fb10ee338c43f4b1b8c0a17c43cb8713056e2c6cb4d4877910a21dc44483410c6a220493f887c8b93253443987ef12c2172438e896484fb00ac971827d095a21ca13ec5a112a2135c190832f06565324310894d27fa255ca27863712b60fc49d0816304fa30bc6844bc5958e1c745654bbd95864b2455f47c7953229bc56188a90c0a054431294510f7a1efc15b877f0e362b2c32c8441157d) (q (ReplayFast.packedGroup 6 0x73cbfa91c10f6a17c44bf8c0a91e30c6c0028d8c8fa30c6c00285e52d0638f42d986c325865e742b7431b8d5e1f4430e85b31c7217ec478831b075240b44d248f18c3a14944b888f106be328a4b8d02d0c3a084a3e8c5250e3a1f4417d86c30b6612ec31090bf2f3a241c2b797f7183a36342f285c312f21f244b8936d05020b6c86b9279071e381453747d1886a16cc71c86c31a8a54540bb95ab120e0d043e84d478bf610d43618e390b662d746a2951502ee241c3e8c45b0fa1351625d80a114564c942f28ed496bb00143968b5c9a87145c2bd8f4899473b5430e8d8c977f328c5df8ca49a435c6c0c74d09a13a1a0c6fb4c81a4ea5212517c18f26ce1abc9498f9923e106561c18c80801b16d400681952eca178c5d5419589ba459436d84b505ae4d9c018400d801a16d41d591ad00360054a3181d5032a0b5c01882a7145d33a6220951c99c74c642f586c884fb175413e93f699971f749d14cb3886e131c25183eb2afa5a3c3eb87db0e961dfcb17939487630ec41b04c418a4a16640f5818e843b1ed43d9876122aa0872424c8491881328e5df8cb2990b32147ef81bf03723b6264bc0cd1cca031c7124c8b9a8a5c1a4d8c43d088626c2642cfdf084a60e476d4c839da23c620f1c22303c532061bd8fb898ff4cec0668e2a98fb0ce40668e7898b34fcc1d54c45a9221072613c0fd1175308e72f80bf1da518c630b8630984329341b24c11a0660f4c81d4c09800a1f0a5ffc357009638420b5c16b041e480a44fc33d1b12151a0e5c4c50395225e26291cb2885225644b8895099a227a5f9c39325252fc619e8c0e91df18749e7943b11de00dcbc44bdf887e16941ee85d097bb5f7c0538e7c97ab46a4a214bd38c6a18dc64b4bc582aa2a8a5dec14912292ece2fa8ad2975b1874b7a4b7d868a4012134c5f304d12d9630e86c322c6241a5b0c6350c7228425a9d53b15552cc6156976296374cfc8e48bc296274e1c2e98daa87ff17cc1ff497f8c6a25fa527c6352a4d29366d2831694530354576490f9902052c4874a1d84760b1c641955293a712ec05089d31c79275e050833f1c792696292982d231e2ffa4c8c46123bd25e605091b692e304e496c4947865a2af218fd31f0142027c893831e927b0fac85549138c6a2fca2e8c6352279173e5b2957c8a8308ec96f43ff87fe173c2e893af0a81112e22583eb098e478247ac61b149a1daa473d59d0061235e266972e9147169c9594213842638e244cc63715811c860e78876825b015409642cf859e1c82442c5b32f3121de25a80e719d11f1e00d94dc8f7703a425a9307250e275a172c2e529cd1e8625d80e91a8e02844e9931e8da7133455f46cfa342172217dc1030c4214b42e4822f05f604d4b8146278a5a17260c7802a89a7168c6514333a1ca156482242e9838e487212ac18104a90b960e99570843b39349a593c6820714b408141cb898e244a0cdc1d105c9040e0cd8a6f03962a64081821d0aee2f1415b8bbc843b040c0cd81cb0f8d040e0cd81030aee160c56383411555040e0cd81cb153229bc30280310c4a1ed437e81030d86071c8a58a851d9e063a081ca9914de181431287bf0e361ecc8aa87bb0da61ed43c4803103022b1c31385170c7e5fd429f810307ca134c4aa8acb227e086c9c2410386421ed437e86b70f6629bc555832d157a520c25b92ef150a1e8423992b70205072e0cd821d0336072cad08a6f0c0a00c40c0863b0c4a1ed4ac889e3160e066c0e595a10062060431d8a6f0c0a18943da959113c60aa43dd87950dfa08bc1998acb2416605c1008a85038e08d414482b105d10cce5638a6f12aa156c75a85a7150a0b2428d421d8b0a25520e5c0310c4225c40c7419b8396168401881812436066c2c2821d2b42172210ec19b0b0a16840188181243608744b0419b8b4200c40c08771095a5684198819b066622e2313c0310302486c5be8770878716d4aab41cb839616144a881cb0b0a15dc01883c3031d173620f80330b8f493c05141cb839612b42d0803103021dc20e5c1cb114a0b4445c4575ab4248b2199c5fb0062060490d8771116a338c61641cb833616142c185a10062060490d8876833700c40c085a1244a1ed43c4854306560c843259383110a229c5d695a080634b8c0e58ac50062072c01592e303365694199800515be2bc4be986030882395ca8694c70c7212fc57e952d151d0cce19992e30056072c367819b2b4a00c44d2857515e25f4c31a8637244e2bf447a8ae886674b8c0e58ade8337072c971959f25c6072c0cd80050062532456f8603245a18dc31c8afd15d228a4547419b8336228c25692e3039630840188adf15fa17642da8ae90c6e56f422295571569066e45184ad25c6072c3678031296a18d458d8c22829b17a497f4031829a16940e5802b25c6066c19985cd0c4e08ec00281cb25c6171c018947b25be378c9a94627943a30545fa45cda5c600ac0e580050476173491287bf0e36095431f81cb25c6226452b8627149d17365ee8a1d17d64b7c22084c726890cce97181cb033600ac551833303964b8c45985cd12790cce54782b511cd089e1cf81c70b39066e0a6800506661b3a0a6c6cf0b4a072c971814d0336089c46b48f5897e12cc8b248d780564b8c0e58c211166235c2e688f4927b2b7c9f88af091af308446b88f596f2) (ReplayFast.packedGroup 6 0x3aeb488a9681c753cc2fc8145027a1234243817301c64f3c28e8037164e47e42d997270d8656aca9b8d8e81c705cc9468145090e123403684dd000617e49bb80eb01c63a1ca1193e5252e1404a7d85bd0272169c2c7826b0a8e17bc190861f22f610d4107822d0dd5083e13588ff0ea60abc00040e382e6051424380e282ef09e430b828281d705ccace8145090e17e40bb8bb928464a5c950813901d6028c89d4177828a121ca194173800615242c785bc82b3178c2f58b372c29051628f85490a3e151ca79806d000613742fc8145006e191c2de81f702b2164ca2a849101324cbc1fc8173048a08c20b9c5bd0b4e07dc32381730bca4a3419082310ad24a5c950937f0c5e0e841078177118a235415d892a82ef23fc0bb88b8841f240c8f5417782ee0aec46185cf118105ce2f685e506da4a34b848231252e0dac1074145a9e601b400185f90a8e192472d8485194e4cbc0a2824502e6000ca79803700da0ce2107c66b215a417c8178dfb2152083c00f83c91e950ce6743928d06d64ddc2fc852d13a211ac31083390cd637ec34190ae8dd753ec745466ba05e122e0de90ae867318acae94245994e508460d417382e6051472d85f9000653cca04806d0b4e151c01b84dd04890c464ca8d6a861f2c9480f42af855e236c31c830f0622252c4ff8a652afe50aa187cc5718d22d14a1689ac848b3a1caf7928d29f608b43a9824500010abe4888a4b00963132122c9b513e508b611682bb150e2a246598a8c845b29dc5388cb314e50516a798e5b265e17e4a04806d02b2151c01b95ef251a137411888e5028a02e4099808904f23e4cb1b414582c605120bbc8d311a2173c46a4173800616f20acc48909064b8c00184dd0bf216f409b94330b1e07dc2c986c326ee05040ac9423252e09ac28085ef0c3e030498285b082b3120c97180e3977250ca04cc241054101b600185bd0b1e151c8b985c50a9213642fc983b03ee12c449d8230800713742fc851f25264b8c0bb9173061e00dc00183e5096260ecbe7866b07e25154071813101da122c09c80eb0a1a23c400e841508c21b0cbb4816f0312187c2dd82af00da3a64002896280074a4c971803722e605dc28f83e7260a19ac0b9822d00065dcc43b87a30bca4d7c05c8098800705cc949917307ce4b8c0bb866b045a179428f930507260f6426e801702de05c4bb485a70b7633bc47f8d490dd6000c0988c8a80074b8c949851f07ce4c1400b917302ee19ac0b9822d0bca05c46778d492ed216ec2d381890c2e0e4c26e815923de250c0018e7d000a5f7a0acc4dd02ee0f9c94992e322e619ac0b9851f045a185c2f2817119de0f640b797690b4e16ec98288ff002e3524375824503120e4c19c815901f623cc0018f6703763d6a479d2930a3e4c14a658321073e36740028969148e34cc6214245a5c64a4c28f9305002e352447f81712ed216ec2d3816f07260f6463e82448dd7185c130813902660e840fd8244845b4a4c97180370bf2147c9af9305072646bc2f792eb07f212340b7817103125174bb485bb02664d5c6d0812500061bb40028bdd113905ce949830f045a1bac94992e3006e147c0b94245910e222444095d910f905ce122824102e509162fc96330bdd05ce0b982448dd70f9c9498393045a46bc28f93050dd523c62c988e1a6d216fa375d2e30dd609fc6cc46eb8a3e17e404693568cd700dc956920b031221da18dd04321c643b4877866b210908b61f3851f260a4a4c1c9838d25c600dc8b9817709ba14b42f291f928d60c6c00b817103125da402d85bb19de352411681310272322a116c5e519de1244bab86471176051430f8c7d0c420dac0b182dd18fe08b44d888e112da0aec4ba422d98fe000c684858d04161e043758075045923864e189b9086e273a45dc13305fe23c44b38e4310e50c6e1c6946b0bca0e4c1b5803722e65dcc43b92bf01d61244bab88e10266187c310831b0b765c9218dc0890c8e0bfc478831b16162c7445d843d00450c6e18d8fb70d063752478cc2712e123863d196ee91b323640e181b92099236684881bd2049199692a8282891717bc8c180972ee505de949917309164b8c01b86650642147c24484bf09ba17e42968137028213641f38393260a23842df85a70b66164ca19937511b251f447891af0bce0a840bb88f30556320c58e8b0b086e10ca4b8d087038606f481141778c420dac7e9919d11e60aac4b881770d0525c658e8b0b0866128c2e79729155123ce0538c8a91e3187c8c19773011a322a46cd433260a17e49af95930bde17f430b88d911e21584a7d8c8a91e3564c1578125013623c47e98f19000a596c581864f23ae5baa46cc5f926be17bc30b93050312495475b81ab11b223c66ce8005299a2c9246ccfd31e3200144788f8d11b22c0c15a8aa691e326344be82b513b5238694992e3006e147c2fc85bb0c92166436dc1f129de063226ec6db252613748b947d18c1a0a0a3d0c047079a1c922b5cd65154502f673480bd1dbd10c647088f302962fb218dc0cf01923a6a0bbd0850372410a04fc52d0c420c6c00285830a4a1b0c71c85b30e3a1f44483856b02ee0c5476a835f013e02d415382930f41027e1f889d7059e007443b838f013e10c23e8c52d0bf60c6c2d98b5d0e3a1b0c6a385850bca179c2fe87d10142027c47887c91782)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5a344be40f780aa080206dc1af1fc9023e30a9698810f0ad4604407f896a144a039c22300e30adca0a406b897200c202bcc6f089e3262028cbf7215d01363e587090dcd00b659784de80530044121931900ad009e0138f8f005a01346f2806b008200a481b80271f1e04dc09a8133207640bc777805106d60e441c99033182240c4215830706b248443928219041640fc2dd902080a3009c7c78029206e142401483e7206d013e05380a3011e1062014c029009b009c7c787d51cee02fc0998eee8053009c7c7804d1dde00a48188fdb017e39dc20a8d2d2502029a026c02702663e3a016c1331fb500a61bf8de5009a009c7c7802d077201c401481d709ee0142014c0271f1e00b41dc807107c21d0c9098029004e3e3c11882f71a5a04c40998f571fb603ec73b8cc50c9101368108de5009a0ee434487350e8a1ec4b3381db207e40742c983a72069013633f9020805b0f2409b903a804f051c06480cf28f239dc81c80890e1a40ec013802d017604e45d68f5724e25e641b39031206a0e4423c83a5206d00b60138147019e40e4386903b019239dca3c808900e601347ab807f014e1054a2a9031004a028c6d2802d1bca03dc027407f827e5d440798f572076022403997c920624ef401280bb2a9e091c5b8826d19de17f403f94fd2c7a3794027c04f075640d203fd033004a03cc09f902f1eae304481d8073028e104c03f8de502560c1402782ad01b6266c81a407f87fa03cc09f902f206601cc09081d5084e036c03f8307004a04fc817804300e605c410a835b010e19f401f8fe903de6012043c1711fba059400d8307205e010c0a38d2b1a5e1c7c3338335010e14d429c83ab26de4b0481a902106022fa210ad2110e4a082c9b7902083ab2abc22f982a809b051c09c9478804f051c06790390e1a40ec0648e7728f2022403985ed0bce17ac16c8de5003e19bc1238265047608f481797c920621c14013903318221c8400f903b00e603dc027903501a640bc00f903b0996013406dd01d042a036a026c04103aa164c0eb903f009a08643384027811234b409c8f5701ee013c81a83152f321ccc2b68fdd0b26009c80e470581125f24818801f06d64ef49338361027240d46d28f5701e6013a337c147019239dc914947889972304182cf57205e007c020903b009e4a2c81a92111cba1c9480e82190b2640fa16cc147019e40e438680c91cee51e4039922902723d5c021813f205e00b481d8089048e08ec11e96e3014602a418280f305b2105403f901d042a0a1c06d8b9d08f240d418a903318224ef433740db850e010c26582870086036c38292072ef501fe817814703aa075c0f781f320420c047f482df00fe261426089828cff19fc3d148c1af9240c23d1d3711c611c8609c8f568e1b0504a3c46eb99ce192234ed5892919144e074899c87bf00149ff4205855a08140fe80550e4103be0779178875f126cb61439b9a421b0a076c50b09720e6c076803124161bac34e83af0a2600041ef8ea11d720ee455545138a1612e498880a687bf03b4310839b262252f21d7c6eb0d3a142c25c80ed0062482c1cd862109624c442709733006e45cc1a3830d297a00047608eb91d863acc8848f15075e0f7c2d985128dd7142c1cd84b901da00c49888385006e386234ed3110a1612e41cd861f914e027455640ed8d3a03b41cd850b096212649888aed15922b5c55c861f07da081c3a7878d0b665fc457f40ed81da0e6c28584b109724c44288814715f622dc5768ac915ae2ae41f683290c3e46f44f8818b1c31187e988850b09725f7a076c5112622142c25c839b0c3e1a740af828301d91a7628885c5235e45ec30b88cc8d0b53a455d4683990a3d1230fd32d073650ec2a6916f28822ae21cdc39d0a16144425c9311014e0e6c18687c102be04cc1418d988b5f4da494143b38a822a3a184c4c72a1e55f2027c30907664a8c342804e87ab091c05983d48ad30dac1b343d586d60d9c794813324523f1c0648eac867317cc5d942c780264a62160c47309bd03b605383450062344cbef8e8c817b4a4ca4240b7ada6187c0c7802b2692554c15182c70672164c5bf823b01da4c2c1ea85af2da6187c0c781d3143a0b7416180bd016e406c160933919290b0605397df1ce502f668f8ff10c92121c09c82f91f020eac6d280bc816f0a1412382c1016d0f561518fe6858308641eb925b0c9a5c3a05bc219050a091c6938649090e0b04386870f016e0f548c7900a816f08642d680b70ad116be07095528ad308642d785ad0c9a153c80581ab0ab23f8a19cd55301c24d240e98e3903560b1c2b485e306721a722b4d5530b2e03b471c82a32692554c098813d03a606ac09c85a70c3e4c2cb698a1d0ad2063c99c80a700565f7c1618e23018639422b4c18f005632d464a82c314be40647c385688c3f5b4c30f96e68cd734842a4461f858e000a161c2c312c5173e050914c85870b0c4f84569aa0a27344ed89c10cf226aa058c5a101611406a539314849b182c12696c90f490fe628e861523f257521b6d75927450ce61518244855f0aecb8a426b8bf20aaca04971e848b08ec59f88e8846f0ac42a0422d854607441178127302e2c64a4587c7005e4654a019378841f1f1c04541738a4a38e493394ea828b0ac411b8b1881c717cc55a4003a9e60eac00180e30b89) (ReplayFast.packedGroup 6 0x1e42ee81d108091776bb4868915e1101654684bf15ea2bdc5508815038e5b34146823901a6177407a80d515ce1dcca2a840515a1177640a8069240e604c06c42558a9e05940bd8af52d721efc38d87b322aa1ed437e85f115ee18d4550881507c230248f385a70b5216ac12a8a8d2df248dc3cb821b00f201a490385dd038e5b34146823901f2516a2eec0db30325da45788b1924360ab4338425581b608ecbfc8af104aa486a1f0c0db05621504037416581fa05ec57b86350a9e2a8406d8165169a19bc5788a77158617cc2d0902d056e3884458416595ba036c57b8aa115a20fac21e83e1055a5d8c26f982b21b644dcb3c862b14ee2b0c2ee8a8d2826059410d8bf30b89177686d8ae715ba303c06d823b048a0ac4b2b80d326310f865508c2f02c60f820bdce5302f508fe11f935a87c32b440538da31cc505ee57a860107c22b4431287b50f121bf4561945f15e205ec30d85f90a3e16d422c82d525ae4c4c32e81c7151a0ac4244828909bb08cc2f7417b8a9e05ec38243e195ea180406d902d07c22bc428b8ac300620604a3943e181b640b44588af512ba5f9c3da86fd25c6147c2da845925ce4c4c0e381f1151a137472d82b1247a2b9a06dc0db01fb2acc01e895c81b71b6c57a8e5315ee18d43738af313d6257406d866f181e03f4578975f0b46350a07ec6db15ea2b7406d866f15a20fac30b91af086a303c7298af70c6a27ac94983210bba2b0a06dc0db154225743738af30db62bd47298af70c0e27ac53b80730b4e556206dc95d0db62bd43738af3284229dc0d7819d004e036c28f92932dce000c5a683e104d64afc6a4813505da03f445840db92ba1b9c5798a77033a2bc4baf818f0af6036a373d2470db62bd437c82770dcd1be636d93b115e91b9e36d866d15e91b6e37c86e70e422bc408189eb0b461b6c57985770c020b5454686390ae91c1653b895d04f60852373c9eb0e1a1b6c57986e70e0a303c37c92e3113e28bc22c47058e0a1c8637c870988b2348497147058db62bcc57885772ebe1dc237ccaf70c6a1b6c579860113d61be43828af10aee168c2ba47058e124a4a37cc6f90e0a09ac57847058e0a0bea37cc9eb0c421c3457b86db15e61be400294c9181e1c7c373c6e715e11be655086f90e1b169456146f995ee29dc15b86350c422bcc37c871f15e215dca9993ff0f6a1efc25f86fd0e361c34ab4471f9312014a386c4bb14ee486c8a295f129362a3237cc635181e2b4422a96e48db727ac3868af10b461b6c081871d15ee027c6078ad108aa52d236dc70d15e227ac4ae975f0db6168c76386f915420ac4b1081e28db71c34baf895d000a27ac57885a30c422bdc91287b50dc21b0c36d81c72c9e2a82386c71d279e1c2619089eb15ee18d42f8851f0e1222c456192e30302089a384c62100a60c8457b8bf1067a1c22113cd93044e310a384cad12e7a2b72382c6210d0b2b0c2d0852d15ea001498586db15ee2bccbba868511620cbc9d58ad08ddb303ca6446e7aebe486a36dcaf5160e1722342c6850d13168456146859f3e2bd233fc1af004d19f612185008ce30604018466f8c2e18b2336c76d130d097e7f2825f1ff5199613d80268c673e2c48c45c1afbe040c9f5455b9f8e0dcc7df4535ab9e469a298c5a70611148e13487b482e716cc0b94507897e000c9784503aaca05dc31944fb816e0bea27bc55b0f2615ca265c4cb079e0f5c88844cba21a0f44890444584ae02ea20ccfc905be439a076c0ed0b7901b628f851300d90de6256831b8b4a1e12078c50709f603b42e0406d89ee496428f85f90a8e1714078873702be10640368647096e0bfcb99813f0a06322a036d2e30bf2192403693d081e313dc2df85c50b4e147c2a3832125c65d9c92c93a506ce148c3238499097212c425b85030a0e13e495f91730a624ddc0788cc70a6a5ccc645813f0cca1b2414d823b088a390c18d8e9507120de487244458996212422286c706f21a12222ce9513b20adc22288c889971bb445c88b728de52d426588950b4a3dfa332d2e30cca3ed229ad1af0bce185cb998c8b2ece04fc14d88ba81e3147c2a3919701e21b24b73453189ee171429185030a3e49648bd85470972141c25b9733297a2ec2222c4451185148e28f92e30bf2192403686db0b3901b627b851f0a8e496403697cf0a6245ca27bc51f09ee14d42a383e5000645cc09a84b10a4514d627b851f25c6151c03697cf096e4ce4a3293350a630fc48c64513ae264b8a27bd2e30a3e16740f596e6899751bca5a973d099a3d4220cc2c928150f8696285488773027c01843a791c25da21d2d72727490d267d590dc866b08a44a64307b01a2bf2182c2c31a390c062928b8285ef19b4298840281bf48a4b1980de85b317d4538426dafbe26fa132c09d14e1055e0ab90592e59090e28f86c90312062cbdd83a9003908f61909292843b0fb410e4215833a009a0f7cb39246d075636185b32e7e34820b2c1650c2e18e419c96930c5e46bc6078277086a07540f78ad1127a2b720f7cc0f0c7207bc0aa8a9b153a4cac9d641ef9ca6303c0f78a9b153a2aa49d684c723b507be31c92190f5e0ad43a88ae5275a2b620eac63915be2bc45518bc506da591c57e41658c2e1684b49862f15e209dc5e28aa315e2394c57e836d15bd04ae01b834908c6354a090c9db131a)) (q (ReplayFast.packedGroup 6 0x3ec6d992bf1e4e0f9c86a441d816604c476643d58e86008c2008b4d188a0cfc95f8b748047477c4a691df05de10043a188c507aa008c0598935083a01746d9441d80962552011d633017604cc01193bf08390f5616e91df22f60bbc3a188c5245210041638da50ad2236c466895324d20f52466d26b12c248a405982c724d606b477a8da5013623342ab83691e4915a604d9269169a254c1b28f470ad225ac49b8bff12dd15a605985692f4a36ca470c7430bee12cc39348c5880221ca3a1c4010eda029c17791df0e86253443980b3118a38d246ad1df118b02ec09988d500451d0e177843d12ad10061778743088e254c46289b109721002462c2ef0e86110c462816102c9231617787430886059417784bb0e86111c91089528e872314b7e926905de477c4a6896101661d0c0d788e11e7a5c1477a8e350aae53f43e08f2491c3477c469474392aa255c25482ef23be05840b293e70e862592466cf3d24523b0a462c955055617dc95488e123be234c466815b118a4d0c1a28f1e918b477c4699269235e178c64580331189238647091df11a6056c47488f116ce322a478c2ab0bee4aa2474c8e123be234c0ad88e929224972474c0a9191523868ef88d324d2233400b801100325b6c36c8f1f27ba0682469c0bb143e234a46dd1df1299234e0088c3e919b477c17780b31299227e05980af066a507244ac18f1c6a39bc059833485df2564934889f22f6477c46688950f7251f4a4580bb15c229cc0ce8c8b05de0be49cb941b1cf122568ef889f11a6233446d8ae114e62b7c0ce857b23be06bc44a48db827248a405d8133002e06b436288ac919b46bc2f1854923be236c96280bb23e651f446691af0bc6227c5a689d10a26491471f80a718f9236e46691af0bce227c5a680a7055250cc50f806d26b647a425e48d3a3be06bc44f920b11a5232664582f91191234e44f92bf22f6233444f91df11a60be40fa48d3a51e234c9ee48d58176004402c48d3803202ec64548d19cde033c72848cfad6e2a42132c2651141233601e8aae913f227c9348ae09193325c7a248c5a9fa4f742a48c249187063c9628d9126ad23063e388bb9aa64f7244fc54f23be06bc8bd93e7235e477c539819d0556227c17782ed027e22ec82a8ef9018a3e5245dc57b15be01b493b8165096a57dc8c0902a913f4f9c57291af23be29cc0ce889f15120aec82290430b0215ec5578adf00da36440b288b1889e2b3244fd1af0bc6179c8ef8a73033a6044ba8813901ca22542c0857b155e2b7c2a394ef2789225682a80c71df108560d782148ad302cc1ab84470ad23c949148ea89103522c9ab4255a3be49a411782551e89212622189a6902b29341b047d58be6257a3d8c4c112451ebe43c83dd1101174621f85d08f47110ca084793800a189234ec4c51641141634e960281e31414078477380da5bfa3b6c957013a21ca3a8c32b128d1d16036895e8ab71144a7143d592a2257c4b082770af20d5c1ea894c832b06542ad4743898e25344ab8cb307d6169c8e194108e6b05541b640738c1601ca07bc2ad01ed1c963018ce8825b0ab409642078952081a342c4ad0d091c862d28c62888b024c22245278a4e233a386c5f323f51c1622889ca8df3182c87e46e7855643ea344c637123d19e631a86788d0b16947b6465d92d2312a307c2b729bd177609c94548813113c73d832f2cc9101615a827c87f308ec93143e183f208fa1d4c00524490e9e2f09262861b4f3ca1d96b3061a0fe21d2c3a725c508fe28f86c92f765dca07ec0db00de0594065827f04cd032e0b2806f074a0ea40b28af5000a036c07e935b002e06ac11f8af7244a1ed43a5929313120c8406543a982ca2bd4002806f01b63b1c57b92250f6a1d2c1d493cf28760c840c4815d01950ea60b2806f074b1a145784255a8fa4524093416581b601bca108a77143e2b740598165160e2bca0b2ca7712ba036c037822f0a9e06740d78ef903863bb2065cad1181e2b74485941e80df036c0b28af30b66606403780cb15e24f3cb9c815d217d032e06d816515e601bc38e8af715863b3c54686390d86071c2f985a1019629dc65787030c825684af882ad2ec6027c57a40cb82ca2bcc30e8ed502ca2bcc30e8ac30b4217cc06d806f0bf61c7457b8ecf151a18e436181c71c72149455084b307e20d7c1d488cb046628acb6684350dfe1c0c3db864125f256845988af480df2b0c06d816515e6303c568816b15e21c7419785a10bea036c0b28af31d9e2a3431c86c3038e2a8457b806f0c821ebc38187512d9a175c8558409019648620b5cecf0749059606d816502d6001457a861712ba16042bd8ab315e205ee9af935b002207e48d785f725c6147c94992eb07264cd40f585c482d705940b5817b15e905ae9d9816502d6036c4ae85810af62acc57897bb26b505ee2bf895c82d72bdc53b8aa1151a05aca7c87d90dea371a0b5ca8d154229dc57b860f02ca169c2aa97410dea1c540f741658a9e2a8406d81d702f62bdc303816515ea5ae43da87b30f7e1bf48aa86f10e36095453b94f9295a169c2d484bf07c22a34b7c923722965d0403c816a87c3036c0e897f925ce2bc42f48103260e46b212ac2550c7e153c0b2817b15ea5ae43df871b0f6645543da874b0dfa2bdc3038aa101b60f8460491e725da0b842d385a90b56) (q (ReplayFast.packedGroup 6 0x27e21d1c6fd0be20acc8a597db2e8250a4900981b07de1ac41d1442d989e2cf45c382b327dd0bde174810305ee027c5c58b41243e317a17bc09f18a50ba61748585085a25a44d1810306a2278c2bb8c0f09a6074403f84e9113251243da874b07d61ecc301835113c617c417b823323122b04b3980fc89d33b3c62444d3a8921ed43a585850aee303c2f884d30f2e14dca0f89a089a718d431c8b8f0e3a2e2a216c5850aee303c2f885a1085a134c2728ad127e21ed43cb863912261c745cb44d3935e10b42d08c0f0be20cbc26989750c823da438188fd089a452cb108c9a89a718d431c8ba50e3a2e8a216c10306a210b427284d3128218dc03f8bd32ec2324a269c4e5065e168460784d31ed211347678c9a89cb180c669843b2601134e6078351148e19d44a0442d8b42303c081835115a210b4a258c711d9e290a216c6350c6e10b403f8c472ec231e2216c00d14950ba6607810306a20ba42d084d7065e134c31b842d13ca01fc567442d8b42135c197842c89a7303ca278e28885b57f46e88a8685d30d444b486290f6a1ecc3de87bf0de21dfc38d842d09a603f4afe8abd14de2a140cf8dc905d22b1a269c42d06a230544f1442d959625a431487b322aa03f453795c7157d1096069839f19c5106e2d0810306a217c4a99952f24361ed43df87b7065e060437e871b0836292c5a782ad23da2e6c03f973518f5106e2bb86ec87ef0ab403f8bcb098a08742f58b20833f1bf415997411c5e452c0ab819f05c108162d384bf028e086cc0c812f855a12d4102812f10ed0d4e2c18b8881af11049ea87bd0efe131c4dd87b30eaa47d43e98219085a1c94b6e835301ad0d462728425083622e427284d3084a0d4427484f918d212942a287b5122e1abc5da424192f20fdc0748bf904820a7a2a2d3f1195113e604f84d289d30d4426984e5084a027c65e435189ca134c21285a30be20d4456595330f6a1edc48b8a9509b65cd4577435189ca10941a844e589ca00ac0eb852d031d1396274800509ca17fc31a85a31a9513a6272854509ca13a45408a6b0b4617c431a87c509ca17fc26992b7057603f49728a9e89cb13a42d185f109ca001427c94b50aea2a342208b49161915d62f886350b461e5c3eb8713296a5be4a17856989ce03f227cc4e909ca001427c973701f913e654684a509d62c22272c5ff0c4a1ecc8aa85a30c6a48b427480fd094a2a14271c4e509c650ba274c5ff0c6a168c2748103000a15d2274c5a309a603f422d877709b70a9c1f883f701d21f244e9824089a710942698b2501fa2b9456c93f10f6a1d2c49c8aca89a7303c2d186211b4252d2212c1d70019106e20d818101e600c220dc0f3020600142d18771094e03f2200d2d10fbd0f560e78192873b503c611438594522a4a1aec181239d073e00d852b039e0d561d5859c869b032c617814b11490c0e4c6888702a22732177c5170af6134a12fd3eb1a0e06143b641ad82b615820c6d2410605028e670864880b309fc011d269014606b48d7932d0bc6144c2a380232c161dcc0c64023a3be0bbc0118059014606b499691af06aa09540d7835d0c1a029c4619433023608bc7e981c30d7d095605d8a1f258906b605191df035a1b6405d8b6704aa006c1ea4255814606b436c8b6723be02ec1a6801307a906b605180590046477c12f8385073a31b40d781ad2916063c9ab822f1cf106b68ef917b05de016412f8385073a0d9c0d780a318da008c12a868305f210940d6439da3be016412f838501464f74a7e841b06b90e1605d801927ba0f9a12fc39d0046477c2fb91af070a3a1c2f28ab514da2adc0c784010af6067412f4425aebe110c76b40a3814612ec15594db235d105e6da84251c25028e05184db23be46bc30a947d082e13a4a4584f889d3136c05191af082e477c30a947d169a13a496284f981760d72274c0592dfd105e16384172a0e1eaa26dc0a3235e31142f185470f71028e9f38059014613a401182ef23be106c07e982b0886405220ec91d098e1ec220dd269035d0d56221816481e35d7c0a594808147016405184b301e106b644f8ee6814752448bd82ef23be05040118a2b0836369405182c72a0e4b141aa92690f8206b434143558bee4a5a078d181235d01661148059096e03c4036949116bd016602c82298bee1cda02cc0f10046477c0538229027e04e405d813306aa005c0088019232e191c0d4805906c20bfc0368a1f0e8e1b1487994810c3e2342114d26922f6029c01191df19160be4114947d18f90f560d6835da2f6008c64582f918f908a68bd80a70046477c0d788c881e345ec114835d05f203c21aec22906ba5a2c27c96aa84534884036822902c245ec17c91df2d16008c16387b9035a07d2114d1df06aa5a2c11481af06d2008c8bd87c7119108a60b0917b05f2477c17783552d16008c114920b00b2271c3414229a91208a4b54968b118108a60b0917b05f2477c177835500460174a44818f045239ac13280b3019a3b9a114c22901660f5400088951c4e10f40ef89e4880300f426d89e087ab341c0c293ea86ab04cc1aa40fbac6611142f740238e860bbc011844712a6110c4de8164804703ec011874311c20bbc8ef809b118a253447c80b312b603f40a591a70d52034207dc8c5080223543a188c508020bbc46d80b3191638d41ea8953083a) (ReplayFast.packedGroup 6 0x196c02280431ec2166402180450a4a14ac40c97991eba15640d58f54878b164c7274253827a0f6a107c2030b6a05fa101c3f50082011c1018cc7027236c46638041055a49dc08891928407083c1018b3107ea094cb8483c507b704eca5c43c5ae120104022813b1bda01140209709027236a46fa918f1bde10ac2144253841e080c59883f50082164cab582530c2e185416d88192f3245241e283db0272105a1e2c20f2ad6080c59883f5008601046e58dcd078a3702129c59304a5105e26f84d284a7083cab5820316620fd42fb8041231e316412981390276134c21484df082e112422c8842889352ac2248779238613b226fc42900820f1470a842b1b6d134e0208e0b1c0e36b4215885d10c2131442d4253841e55ac1018b3107ea010c0208dcb1b9a0f146e082531b7d0f16326842910da1304433420f96620fd40218041008a04f40a18cc71b7a164c8dd84de8407134c1fa83c507ea2cc42748203294e146c2c7820e89d30fd40208047008a07446f844d396620fd410181cf294e4aea22cd6d510d910a641f8861056a20ca1facb3107ea40b4607880f1026010c0238637258e17cc3b395cd10190fd640b83f509f211621fac3f5055a010c023902d2ec6134c27494a70852213c41d884d260613143b387db295a208411d9318885314d42d08869108a4c6411d84288a6b14d46078043008e010429b886315a24b1c19793288a6f17cc02380410a6e215419783c10e76529229bc043008e010498184c50eca1d9c39d87db07820cbc41e94ad263208ec4114535808621a44328857098a1a82274d4a3181e010c023886710a221642fa92c7236a1f142d094a710dd134e40e82ad2ec6528c8168c0f09a611243bc84e9109a21542fa87c50b422194b5f84f983e64b8a274c8090086011c98187690e061314022931d0e4620c2269c043008e01144218863151a2b448dc931c8893010c02286e908922104433931d1069112637491b50086011c022930309024bec41c4429808620a442b966910c9106e39e870087eb04541a741b3924e06ca1edcde91c3a156470941b3820206cc25c82e988ca3a4a0d9c1b31012202c3fd804100da205c93488190a2e15e48ba87ee84835fc440c41b3886a1184b6382a7101e204440383eb0c7201b440b90ab10190406080881b0046118440785f703661cdc3ef41b383661ae43a693b7102106ce255804300820ba2080c1b30202206c40980472842204429a880482030904080881a86a712d425987e6820317dc1a983fd181e508c0b287df008601040a5809d02021ae43a6933f10210d4e1a982a31cb6203a1a9c35302ca201c40e942107b50fce25384a50fc90f6e02180410fbe2014ad087ad02961c0435d810486a70aacbb142418366090440d42e9813a041a120c5f728461f7c2538043008201140a581050d6a1ba41208807051e08d4a108804848317dca1187df0c260a8c50e95df1cb6201425f880f272620420d9c16510d5067e0aa9326825b040c0ab85fb097645a409685a106a2040c0ab80df033e28b41958f9f013e29620cfc12d06a2055c06f84a50366067c4fb41b382060bec29681b3199209445098a35013e0adc518857727fd06ce25f81030a5a06cc120800f085228d2120c4a5033d06ce252852d04a2067e2c18b90825b0d444f18103205a055a00ec3f507e20fcc0e7812d0039055e06f8c0f02ae2b440cf8c0106a6313a0cfc15715a2037cb2c8c0f06a214b42d0952f0366067c51641b38b06156a0cfcc311d9e003a0abc0df05d2055cb52899882af0ba4226824101be040c1a8852d02ae09442dc800f144a2ca415b807f178d055e174832d1366174c2c1844d0c521ed43c4853f030209043df871b0f7a1dfc60781570f661bc437e83ed0bae0d4c081835114720ab459e91ed033e06cc20d8c15170d06ce2c18103056e1f0c1ed860f29fe5a6c8cd85a7097e051c10d81b3303204bc426441b98d23b3c5c7419f820626cc2c1844d0c521ed43df871b0f7a1dfc3d986f107da172c0cf82f7950a278c03f8ac085d32af417b858305d10bde12080df06a214b4128800f144e106c7678c1285d3303c5c840df85d2037c120c2f705f62a6417d84e51535037e17b844905f60ba4081835101be40b450a40df85f60ba4af380fd0f661d5408182f705d20bec1a880df0482134c4fa91a71431134e08182fb04821ed43b087b305ee0ba421284d3163d10969668425228d134e08182fb04821d5417b82e9234e2a7a06fc5a1020612ec17b82e905f60d44310927f0c722c1450082ad0502037cb3e42f785f60ba4af2810306a2285c5ed8bc90b4212942698bd900fe2da431c82f689a718dc17482fb17b62f2425285a12bca0bde22d95bc84830a9c12042e985ee0ba41d1c6af02050bde174810306a20e8c17b902d140d0bde1d182f70c72134c5a882690f6a116cb9b954516ae1c745aa44d38c720bdc2d083510be2181407e84a504d21904ab4922d0de61c0c2c2959887470bdc2d083a30c7249fc07e442d889202cc8ad43a394d22a3417b84a50b42040c17482fb06a20e8c2168103013e283a216ca8d09761884156828101be02cc678944a87474fc43d98755020615dca97832102aa469c353809b263e40b450442f785d20bdc2bb842d150a54cc3d986f10f6a15dc28b8601020603cc1a883a3205a)))) (q (q (ReplayFast.packedGroup 6 0x5f9c40c882b021a0d0441293f1104d011608080410f6a5f9c38e88188087010c40380410f6a1bcc080810b008a201430297411bd618940dd821b2ece1fe2021c1070086011408581010bfe48d42d380410e2607ba083c0410216207c3eb94f90b4e1c4c08388170a3e4c4cbb4851329e653bc08887e12b4601b4546411180821ed4080914f086a5b6c22a8830820f01043da8101244a16143f9408b8f26180c40840478a42022a020c173020e011c2fd86e10d6e040402080450ff60444396806d102e168c33881e682231fec08581010db60d442008111102d05ce08380470ec21adc08582dd020221fc037840100fe2044212881282230a9c9444047808e2032083c6fd0216010c0228807263a5f6c146881d100a0ac444740478e721b8408085f1008e01040228111101e12a4083817325c6200c2d281e5077e1e5c10d83d90c6a4e1443741738dc206040b987fa820f041c9718816820f06cc3b086fd0216011440b8805020e452c121880683671d8437e810b0086011440b81070bf2147c0c5818907f223ec403931d103a0a3c30d84dc82e701040228b8082231ce4088880e821b04041d481012fce42fc40c410b8fde0404404810b00565f9c0ea8818821720243da810b021a05cc91d88170dc2010402287fb0b46524c0f34173902e203c39c880d0223011c02085a1264104363da81730bf61ed43b08043008e4eac0d980b72616205c0889339021a20d441c9303151906ce08082fb102d05ce3b081068223040400282a90ff6168c40e81112991045603689890979042e08581150cfa1ed43b085f927ca12640218047292e204a08ac51f04d617e49f280430082011467c96e728c604541aa84871b790456b7392e303a64b14bb992928217201c3da810b0bf201b4985810d82021ed437e80cb0c721d8435b87b70be2010c0238041008a2074981881328461f7c2538105051a051c15892550ff60de440641078086011c083410b8dfa010c02288052536201a083c80f258e204a080c1011012041c3fd87ef0366010c02080450446043408581e50c7e041435d8719247104360d9881b02a20594086818500da205a086c2230366010402281e10292042e37187172471041e08587df021a041c0808043008e0104409880901fa20440a883ef0ebd0436083810b021a044640984a10fbd043640d81110c26041c0218047021a12dc230981f097e04543b4847f1025045608581010086010435e8173101104360218047021a1ad48da8115020e204a086c10d0216010c0208173841e1f7a08ad2c709020fbc4294111903604440b2806d020e204c0d98107294620340b9811510be12840218041048a1af4107c149020905ce021804707de0404020875f0292202208ac101107d044608587df0202041c021804700820444433884702a21d7c1f788608223041c0218047021a4b4435a91b52606204a083c107103a044440d810b020217643ef88071012059415292d102a2396c35d880f0e324ba408a411182161f7c08881730bb203f20b9c107103904460868043008a4b4435a86e9051a0ac40884115a5a21af43c194b9097e204421b970c8223041c40d881d25a21af43c194b9097e2044221970c820f0434083820f0c6a206c02180450222129c96886b50d7a4554374931d022a09140b98241106d05ce08381110cfa05ca122c5f30edd090631a85f725de3b3c72d88190c0e09042f5823b25ce0ce42d3864129f21684414424183a2090208ac5f7105e07449778ecf1032181c08a85eb04834c6496f848705624e9c2cd4115a5ce1b242d3848529f2565c4104111822a042c3f2867d0fda168408383f3103617dc023804125de0d4c19783c10e7204443f4411582160454083420f82160a940868173022b1f8408a87e90e06332a0b9c043008a4b4435a86bd0dd21e0c98e8bc31065041e08088090c6a206c0858173054a19f4107884f10d216843f584ad0be6010c02380410f4e190439d86bd0782041c190832f01364c7c568420f896249da0b9c6351036042c10787e1151a12c403682e9106e20b40b9882f22862062107c043008a4c74080806f0e021aec37f878b103612c4174820f02e6202c120880c841f042c08088090802205c101c06d01f906ce08587de822b042c0808043008a1f8498e87e2822310dca9f410d82022022085c81b020206cc729816504062024129810b1026083c357810d103a0adc02180472606488cb80410d808620ac41387fd1046208426285a50d41042e129820f0bee185c11d83c50222091408593f30529042e10783db021a0a9c0238041022a00040648ddb021649da08ac20f07b60a9c08a43f5a14e3e9c16f907a87b70434107823b0086011cba883db1c8e3dac12d8eca87b709142fb820f0476185c9f9811104a60f1414ac59507f6565a122c20f054e004400c82d305c9044610784bb021a0f1411d861704060a9caf98139052a09bc9238244821b080c10783c503a60f6c3d582a7021a331c0889276821b010c023810d04623d947a981bf0fdd0f6e10783c503a608ec30b82530bee4fcc2ca9597011a173c1fd43c5841e0a9ca914115822a49da129c20f054e5d8a107c809041e080c0218045100e207498e82b50dfa1c4c17096f904a6088c0aa880084a7474c3fa420f841e16d4ab5420f8c264b5c1078253078a) (ReplayFast.packedGroup 6 0x3bcc93381bd036a0dac744403980720f4c1e49113079e449418a83d72266433cbcc813f1e86158c2af90eb209e44c40de8d7b027203ec7bd82470d9a164c83a4039879e0f2401c811524ce0d9c1b0912b218e35dc2b1855f254e03ea08ac3d307920f5c85e9119221204542c78d6f01f618ac13f411584ba096c8709049048e164c837813902e63dda01cc3d3079200e408a90bd221204fc09c90e11eee05a4123825d0b26412483781738d9a06f488b4169a45204cc75380c91f85045601c836b079e0f24030838f022a431c86890b5062a5e640128f430a9e009c0de803f0cf64814907859320c504561e483cf0b6606b201cc3cf07a60f241eb8d7d21a644640d6844502d200e4bc0922902663afc0648fd080270f3c1e983c907ae0b7400981151afa3cec8699133223206b4222816900721494bc081ee82d317942f4963304ba15b208ac013079e0f4c1eb811502d244bc88e926707a60f5c0b4911d079e44bc16e81d7071a05cc04492951c3605d480b81df0462427a0bac31526ae5db4999817102ea167a0b9c16907ae3b1406481331fa905a616e83d307ae075c0998169072204fc20c8172836703247574169879e0f4c1eb84bf02d243342658d7903471d6c955416987a60f5c0eb926703463854956827302d1068e1eb83d324ce43146ba82dd02663f240eb80c91d5e02240d19357081e05dc8f987328347075c80781df02e708c48494169a1ee403c891854d26f5045600983d71e7e0f4c1eb8f2b079e00ec79a4013822a0f3c1e981d7097e06cc0dd801302d23c2479785931e02076c0ec8db304e63b9a0b4c1691e0600ec782416983ae05a479080bd817a36c49568f1b07223ccc0b3c38312a502f61c881d703be076c7728efd2ed602f42d9816682d300ec033c0670b263bea033c1d703b607646d782731dc5004e0dd81b3079e0f4c009806702e605a40d1907882d3164c0b44173826604fc1fa416982d200ec6e241698266075c02d813f002a04440f08fa482230e441b0406783ae43242c9906504e63fe2009c1bb036604541e781d50026425409f81332bd643a2024c1db03b2385c139901080270f4c1e781e500c2019c0eb8049213a0734956805b04e604fc84480130b263fb4800838320ba47f40b4867b02e6044481441cd80920f4c1e781e5097e164c6f081cd1d0a03240998f9c839b02249ab85dd231d05ce36b9205039a0acc932404987a60f3c0f28049062a164c16e81e703b2083c0b98e0905be04cc6ee417384b605ca107c1d704e604fc80081332bd1079e09f813311d501261e983cf03ca0c542c981db20ee463c7b780491bc2076c8359333256a19ec35581e71cfa02249ab41e788e61b7409c8f5e83cb442c84781e51c22076c2c9907083cb075c02d802f0b2640240ec907083ab06ec0d98115079e0f4c09981d503ca04fc2c7908b21be0b7c7e041e58722157c90a41d582660f3c0ea81e507220d9c93384450ac6343c95241e585ba04cc1e98f9b026604fc1e98fb1079e3f040eb813903de3d34123825d0b263e447cb81db03ca3764079805c83ab0b741e781e703aa07bc12e94a883c30b7c0f090de83ab0b7409f83910346158c1b082df03aa499c6aa92a683cf05e409f83cf07a6079c84582df21bd079e16e813f07a6078409c81e703df0754315828083cf0f4c7b19083048e0974812859320b605240f2c2870e0e499426798270d95078616f81d703c2381c02d802f0b263ffc0ec906683c3076c2c99066837706cc08a83cf07a60f240dd85b303c25e640d690c683c3423409f90e105be04cc7e141d5a4c203ea0ddcf071e6e3cb47918f392f32153c2b38ef3036a481433d92b525863c720d9c2dd036506d690785931dfd06ce0eb8230835b5e641b48d7700324a9c05d41738f820a0208ac2dd079e0f4c1e481d7097e088c08a8173046206b48468471213206f481341ad835a3c247828f0307224cc47858567037a3bb20d6c1ad20fe3fb484e81bd0da240a20d6c133034641e47f5908b1f36164c82d8139027e11147b182a121060a1c06481551d022a34914808926ae4564a95845f08c2014c0c741a38722499c1b0907b1a7a00649554173879e0f4c1e483d70462426c84f90970076424a08ac3d307920f5c0e081150462428208ac1b50382060408a909903ea070484e81a5212104562dd905108e2445a088c25d26a9042e65b89c9033a2d6a083c19d14f9040686d8557218103be30594b681171684344406583a203bc98c406387b24f32022c51f045e3a1c133935b2e7e17e439382a925c6144c022937704fe0b3405c9255035a000ca2e8bfb026e125c08a40458d862c1c92240438bea4a12020cac9116e012c4f84009820201043da808b008a1fc402280410fae1ed4080810b05ba1884302862500860adca7c85a70012153c2aa81072ed24524332400980821ed40858101229e1c4c379800900ca018c2d6879d242e068c125810d818a0b8a083c10100821ed4a9987f68087040402087b5008a041c40c95330fee011402192e325260f84080800d0ff1041e022871d0ff1011602087b5020201140838605229e18942c28589021a21bc425806d13122c92086c101021601043da81070c0a18942c48585229e5f9c40c852500861f5c38994f91b0e169c97387ff10060d044c48a46820f011408080410f6a)) (q (ReplayFast.packedGroup 6 0x90e2f185e70485094e107861315ae094c12a8afb182a016a12ac61312c6186457f8ae30a2e15eca7a8ac884a7184c57189630c322bfc564870915f6092e28b857b29e9090e96f865725cd09062da87092ff2016a0c8c1911175083e3098da083df1b3c02281ee83ef18dcbbb41ef8e121b3a0f3d19f0c510796a6b84ee83c3522c015417b9152027455e404783c25084023825525c5025e31a962c808f025c5a681e1008e4b8c962935702f65b9c001813505da44ea04bc1e102f601b404b802305d60bb431796270bc6536c2088546836706cc4a941e182f6011c11841cb883a24740e5891a82f705ec0edc023257106ee16d80031f6905ee2e28bf300da5b5a04bc1bb008f147c0fc85f90a8e144c023817b0c8e076c0f281e10e5223ec04b848f25d6477400141e183c215220f2c1db0a9205ec2a38647008e144c0fc849503c345cc9e841db818215240bd81f70b8a151c02296e082f7144c0fc806d03b605ec0f08617235e11a42fc935f25d5078602380450a924ecc16d800303c201142a3804703b60794b4c8393210107962a4806d265e0f9c0f0c5af0b8905ee0ed817b00da12f493b41dba4ee151c20891af008a4202023c5f925de0754259804682f7529c816854900da01142a3817b04f245ecb1383930b8a4da4b5f417b80da185c0bd95728243068c3d991552afa021c54e41078606048202cc10712c5011602c9421008a1dca02cc7731d0e099c949839300b10766816870883ab147cbdd81d12506239499741cd975e0cca0dec2a705c906ee00196e68077149471c85b324d253ac01d8ca6837308c4b6b41b5817644ea0d9c39d070e3a620b8c17105a65d4c0264171a5c614742fc861d0a2638e43618ed5120e000c0b8826325d506b60d187b5000a17c43cb94c90c6e2bba0d2c2c50e1602f20d1c1a3000a1e4c301922515c9068e3c9871d12e501360c780308013002402640dd80120372003c009000d05d6004869482e70024b0d41698012199a0b3c0090d3501a6004806882470024349411580121cc205ec0090d3102a60048668810302042968251000a254c0c280bd02464ce2040c1150bf602a4035852d04a2192409183b9010102a60548181022a4ce4040852d04a2048e25b85fb000a188455d89e1055a23e497788a7152e4a440758da68103168c0404115800a02f65568c3d155502a629686c31c7205c43e3818f032607c40f5803326720eacc1d84d90bbe33bc628861f02762dfc5f04095a86e42e2049c751269d023631a93cb2a6207a2044d3b115d5019e3258e5315dd0186230802280732bbc01c8e5315d901260368ae8807300e4558804915d2016e2da83a480932a2c02d86390091016e00283c301bd012656085a10a5a387c312922d0f6a282c6168789205a027c7c240399c1a003200ac92102ee51a2009c0130072018403385bb079e0f4c0eb84bf0092005401d859300b634d469d80a903b209cc691405b87a612fc1e78049002a00ec044805b04ae09742c9858f017a04fc2f781390266024c17f808d29720a0a049c24707a6075c25f8661011a55ec2b0805d1bce024c20787d081270f4c36380930372416c7b1908324923a02049c87d09a22222046c3d311b2023202dc3d3097e0f3c00a803b0112164c2c780bd0176075c0088093012a016c05485ee817b17943158261050204e405d801913ba191c49840a999aa34d40ed8d3a8113164c83c81d720c237140ec82731fe9005600a90bb2ed60e440d290b303f6059c8654015817a00540448ea5026603247e04015817a422c6b6813f21be00540548139088a04cc05d8f751f82091c12e8261208e06e406486cd1d4a41b49ab8591200e17bc0ef917d1c1e048c2494111ac7e029a054c0bd027e437c6b68139088a04cc05d8f751f82091c12e8261208e06e406486cd1d4a41b420795e0802b02f46b6801b002a02a48a68445017609845b140a9817a00540998fc1019202a475240bd8722044400c97a9255501261e780bd212a075c02481151c2e077c808817102663f2c0648eb301125db208ac1331f96032494a8eb28093075c0249072817b0f4c1e7888503c9019e03385be811b263c268898280cf0f5c1e9803900c212fc1e780bd00ce075c08a911d0462448c86282f905e60bb494b8fc928ce000c1f3839321ee06cc94a8413011a3854807802b26c504561eb83d30072018425f83cf017a004c0eb803b21b200ec18a83d707a6019c3e081152272405c0e092e302d24a5c923897b131905a68c79017096212d43e6805d006244149b18e1a822b00ec8c78115096a04cc8ac8fd501923b1208ad297046102f689690cd099635e41c881a280cf360c01d8d7480c300e41e783d307ae018479a8f3f00763caa030c039079e018479781d7097e3c841e785bb1e0a3ccc0e180bc80c300e41e9806100ce16ec7814061af3200e4030854f0ace05a401081751e7a3bd40b98363007e19ec902920f022905d601d803882e706f40e185bb1dd905a60eb803b1c6a4a546d985bb1e12076c08ac5931e010236b2893568073004c1e783d307920f5c03080391e6e3cb479d8f23062a04547199799011a009478e838f082a5c5a046cf3919ea153c2b1855f0ace023477981bd036a481433d803f07065f2478e411587920f5c79d83d31e460f3c7968f3900c20084bcc854f0ace) (q (ReplayFast.packedGroup 6 0x1974211832f18e601ac3e18b24815f028c2ef83e50c8604d409d8491231e02bc6a08ced1a7e341467f8d3d0846139c64740af838602bc067ccf701863442057c5fb07ca17dc8f7402583960f9405185f70bf6009469b8d57015e356a012c0a303960e341f285f70bf60094aa38d39015e358a012c013004a36040638cfa804b072c00980cf07ca028c2fc85f70bf600946768d3f084602ac32e832f18e600140964025804a072c06785db0cc2177c05185bf07ca0dac32185f90bf601d40e1820b117a05d40eb83cf0b660644bcc8d25091e14e45df40cf8bf60f9405185f71a8235fc6c280af838647ba009c0a303960e3409f80131a82359c6c28d5903864ad434086ef0f9604cc68a401383960f9406785db0cc2004c0998d0a8027072c1f280a3019e02bc1b5823f004a090c69f8d8100ea070c1059791002605d2121c2430266345a121c0a3039616fc1f2836b048604cc6824243804a01d40e1820b256a05d434087990b6617e42fb85fb061e2dec2648b730b1908fe1c681331a19033e1c6823f019e358a11fc0a30ad234fc6c081c3256a04fc34097a71aad08ce0e585f70bf654a2107c5f70bf636841f294bc83c335741bb8d608397028c2e24111814617e4322816f1632063a07fc389070235a2071cd630706360205cc37b28b102ae6f18c86814717ec055806b0bee190c32285df162202e4051827f000a345c07180a70dd603fc09c81411a0212446c280f527c2072a071c5f704fe001468b86430c8a17ec071963f027203fe0618cfa81c72c442fc81e0814717ec32185f90c8a353c17e80050276028c0f0963e8173176c2f080b88157176c2f08b11015602e617c82f10266056c13780a2815717dc2fc80ab031e038c1618d030bee09fc32186450bf6032407f8cdf027202e4088417d865e0ffa093c72b02cd03fe2fc85fb0192030c66d888119d5038e2fc85f7031e0c12051c6430bf219142fb85fb014e170405140b19bf21e5a050c2b52431023604e8b1a8103182415d91be801f0204556800f02fa2abc1f5843d008e2ad48558aaa8103028455b800f292a03fc0408a97155e0554046836d150602c435788a701024b7407f95f9155e2a5c2638bc306961de410d915523a255f2040c08101c503fe0b2800e816302c41da800e81c7003c05880e3061a2ad2075cf8901863ba2071c0e3001e083c55d80fd14da03ac5579677150655bc35784b3114e2ac47898bc281d7038c53680fd0162083c00793b11576182c556800f12a6008c21a85f701d6508c5588093098a51c43b18749073e4554451864e81d714b4453861f014e052c1a280931cb23a8c0e182f91cfd038e007808f01632adc050c08d047e254c05080ff0a9e2a5c117812726fa07d2050c953001e011c0718ab505ba181c07f80a1155e093411984c7048601bc32382a501d602c4555424d955e10d40078047156a15ec28b82dd01fe08cc263824300de0ab4230861f16a62ab2119c00f008e038c55a82dd0c0e03fc050823314da0fe4075917f0f9d08ce007804701c62ad407f819d056e02d41268a830466498a121c00f0bee131c266806f30762ac211fc00f008e254c55a857b0a2e02840078047156a06040be917f1e9103fe0078047014205f455a895305de2782050c0a101fe083c24c800f24ee0ab447b420f801e011c12840ff81422aec3848250814302844f08499001e17dc8b48bba816b145c15d82350c0e06742bd82af049a1bcc37b94290f2a109c2ae40a18932003c0238ab50a2e254c2bd80a12ade49dc54b82a72c9245d407f88a6814302844a9800f008e2ad405a82dd01d6141205aca6d001e12642fb8a970c920aac45392dd0956264455640a192a6003c05080471569028624c800f291a1b543c386f1055e2a5cab78a82811b30d40074081a842003e0468ab9010202d400785fb074e30e45558aad02fa46c45574081811a2ae405085f103461edc0be80810f0a45fc55a4081a5ba020455c40a19572023455a823f0102083c0d187b322aa1ed40be89e108de2abc4fd801d0142497407e95ad04d20c4cbf785b8847f2ae4046808103461edc55a85f102fa303c8bf87848103020455a420f956a02041a8408d95720234107824100a601b40d187b50be205f407e88a729ca2aaa11bc4bf10ed083e55c808d03461efc38d8005048201b402989e101fa2aec4538045152e0544bec922f046e2a0a046c08d041e0904536805300da278407e8abb114e07e40a886f91505083e0468a97008a2782046cab90482014c120851f0be24b8c0c0854706422aec453808d155507e60fc8501047e4a4a007cab5001e04b4396810282af008c2fb822f055250d2035d1670037176c2f1861b02ae083c129801b048651fc08181ef00da2a8c53c8adf151e10ec6158dc88037055c036825302ae17642f185db0b6a5d942cb818f00d600c41d5864900365df2129c2d10c26186430d8aff04f6016433f420f82ae01b43098ad715a6186c0ab85d90bb6040c10784b922d2094451b858314161d4426b420f8786055e30d825302ae083c30994cb04aa186c0f785fd0bc603f4bb28241038e2ba453c8aa3238237243de87bf151e1dfc38d92d30cb222ca12ac2410c3617f42f191c10f6a1edc3b082550bc62b7c2da974e84ab11cc0f78c5d16b62facb9a97652646071c7068dc91519) (ReplayFast.packedGroup 6 0x256c36a82dd001609e40444079808e002e024800b15de01ac0ec8ae9001600e457680790afa180431287b50f125fc456040798092002c5778aed00d601e4024800b15de01ac0ec8ae880172bb400580a30172075cb8f8b5901b22e9c0678cb11d6a2712067caed0146064400580b903ae5c7c06c8b59174e08d45f282b70d86071c067828881b3001c0c880a300922bb400580b903ae5c7c5f28b59056e1cb40b640b9800e028c57681910016012405c947f01b22f945ac8cad056e059a06cc0d9017206440058049294e5afca77827b02d62c3c4bb81ab1752009a06cc00715da012405c947f0146036415a814502db32b40b3d2c91921051606c8aed0016256c0b58a750cee2baa06cc0a315da06440058be5163e26140b58eb517cd02e6051971f14a9028e0038aed00160124096947f13d22bb40c8800b014629d454f895b0b0a088c0c281670171028e0038aed00160124096872d151501e604f8aea80172bb40d187bf0e361ecc8aa87b50dfa00140c8804901e6051405181c514322824ac59237010e50bc106807907ae078409192030d5a002c0b680d92e61071657681a3028a5c7c57481c50f6a18d450595908147001c02481c5028a2bb40d187b50c6a17c43968c0f2e3e028c3cb41c5838a064454f814513d22bb402481cb013e068c3df871b0f6a1bf400280f30b462a2c575966d2b1648dc04385a92436054c904821f03c1072e3258ae90e3e01220e2c0071c8201220a2c007028a3fbc0244145800e071457680050346064402481cb28fe05145f28b6b15362f8c4cc83f6828b072c0e28a8b039e01241568aed000a17fc0e881450a81078615a96cd051a08e406c920700d1072e0e28aed03461ecc8aa87b50dfa1e24002819115d22a7c56782b504fa39ec56041c595da068c3d991550c96012403694a7038a4d6454541c5953e06465768191038a0bec31381a30f6a1e240028049205a2b3ca2f8ac0838b2bb40c882fb000a0124575809f159e30f4560419195d24b8c022971c831b001c11693e482cf48943da86fd2736059c6574085865626f400740818c160aecbc780810f5a1944042824e822308ec16980df81c25d42057c7bf0e361ed437e96f9246e3344b664049815e012408840af815e040c00280df0072387c31a8c2d30622b02057c0df001e044457680af0a0505d600392ee82230444033818d14ea2bbc0ba80fd115e5c6456d418d8222185c0338aef01fa22bc06f800f0c5a2b6c0468ace82eb02bc54f4111815e2a7c07e8aed115e05440ba8a8b031a044453a824115de60acb2a418d8346001416a87bf15de1c6c91782e7056215044f4822312b505d64578aed02a205d408881a3000a1ef43df958b0efe1c6c577803908ae19620bac28500b62bbcac586f9000a29d2088c0af0042040c5ac40af82ea04440578aed034607bc57786350f6e476445789e906f22b020bac04515d202bc57681ef022230b456085a10359059e2d3830082930cbc6018206822302bc576810315d2476453a806d01fa01144f481ef15de18d44578ac106f21edc8b540ff81fe262400740ff8c6a0f7411e93ca81c7011c57440af815e003c06fc03d12b502be1b58039015e22ba06ec0070c91033e15d82350dfe1c0c3db86f50fba4be46618c90817348943df871b038a5a6cb9140af8046118c2328acf01fa023456d40aba2ba2402051cc5b23c6168c51d4071806230540c74021848e040c5518021004b00c402685b5182a2eacbb385e32e490086010824702062bf2010c025014601c410d85bf048e040c15b8025014602ac01095a300e2086c31085b30d16496465b4021856e18143889631004101c6302969b00e2169c010c247056e02ac0818621015e1a2caab8020815f091c85f87150f6e453c12381032aae2de2055c103125a42fc1a0852f1249028e01282b70c0a18943e193ff0f7e1c6c170820d07ae4f0403ac079007f16b43878166804b0adc123802500ea086c01f91d10f8501d61238025056e1814339803f8a9e188434595570b4e15f400782b70c0a262ca0a40258c0a040c01f857f004a220a01fc1030c0a18943df871b007e568c459403f8c0a18943df871b124a05249e040258afe15f406e89c8804332dcb8c8ca080275e749d440078bb6009496b85e1004a072c00380210bb6050413a8012804b050c00340218bf601ac01081cb0027004c1f280070146178432285f70bf63f9c09b814305fe009434795291aad00962fc85f7162e037c5914021814616fc01085b326f9008600381430b4e12fc05185f90bc219142fb8111053207f40108005026e04f4161818d1a0633f468d8d191a3e0b7cc1240219a5217e42fb85fb058601aca668306802700940e585fb00d6001c01080130c86177c93384fd005900860078007097e17e42fb85fb068a02e4a26802106fe0dcc5eb8d6f09fa303c0f3846c8043003c2fc85fb068a513400385f703c213f423340078466001c009c5f90bf60d1400780ff01c5001e0e585f70bf654a40e5800707ca1a3a003c0ab00260dac05185f90bf635fc69f8d571ae201d410583d3022a19ec1cc8d810db2070c01f8007001200842158d1116ce04cc66d40ab827e04d40678025841e072a009c1cb071a004c01280ab19e6031c6b140ab8562028c2df85a707ca17e42fb85fb015e36046c28cfb0156))))) (q (q (q (ReplayFast.packedGroup 6 0x126c253800b09b62242038c52d009e04b41a88089033e06942d081a30f7a1dfc03880ab14822f0c51c41a5809e02242d083511479067e04485a1009e0d4451e80890376002c027812d03461efc38d87bd0efe001412382852282116c97b93ef18ee05540cf807d0416079426181a48377013c0968005288a45449a891408113013c09681a30f6a00141a885f129921e5c3b886370302002c01888dd288a29749a88a22809f059c29680710376013c1f8852d0062567404485c71f41013e005804f0206068c3da85f111165fd40fb404f8376040c00281a30f6a168c3c4852d006206042a18321009e022461681ac809f12dc22f8421009e3cc210bc32106565cd4007948f001506ee0dd85a302060014018818103461ed431d85f1033106ee08180050062060431d81a30f6a14b4b5688930376560c44894a1147106ee51b94b283330cc43cb410da44a1efc38d960313c503e691794c927fe051c24c91f681df168448440c5a5c6152c0dd40818c6a089a03ac2b70c0a095c08686f52e82020407787ad0df6085c38186fd0fba1c4c8f3923707ae01d2040c605021a1bd4ba081990f6e0adc11a824f25f2095c275849901a603140058261097e108c24885e50bd22b842b680810b4e03e4b4642619ba603e404040c5856e1bd41278475018a374a086c2b70dfe1f6408697ab23ce11d40054257856e095c00582610dfe1f64bd5847523cd098612b800b046a181431e85f10f6e1bd431297410aa215543cd847701dd095e11a82b70c0a04343db86f525f21894ba0824f0aaa0314b46410d856e126437f87d92f5632bc8f38a6301a6071c25f85a7300d020611a82b7049e043411a87130e221bf48aa808084ab01ac50581ac82b317a40ac40a586760d82051c0a30149094e232802284a310e4007424d813a4edc21e956c846703cc119424387da128c8c5423f85560372119d7f3039508b6023834483db07b406e41d983b21c7a114d68b15c103ee2ec800a800f001c07d4223800e45a20acc00702b1083e0039642841b001c1d84207800e23d20f3c0071195078e003942283c3001cb5a41d5800e1daa0e7c0073075072e0039408838b001c39b41b9800e51fa0c8c007254905ce0038ec882db001cbb74167800e1cb20b2c00728ad051600393e4825f001c8c14107800e17ba06cc5f3183102569f891b3084901260078815012900de039851f0c420364035800f08ba4b8c0838037068e5f3c98992831c72169ca3e960123e6014c036804503aa07ac13d8048820f4a4c03940d980e60364971800700da147c94996e70a26000c92293350966041c74e96d6820f01b40dc40d980e601b43108045205a09ec120929325c642fc0fc96011b9e45bc16d83a50006169c94181eb01b201260fd804881b350e4007407381b2003c0398621025e0d140838451065a0512083c12f14e2001c310800f01b20594097834500e60a040358107025a040c15b875121461cb416d4165825e0364035800f0b065abc31487b515b2560c565412f801e03642c1816702ca48943df871b0f6645543da863507fa041c09684e1020603cc0b6812f14de183c15b94f907ae278cac882e102e61b4c257416d801e03642c1816702ca48943da87890f661bc48aa86fd020e040c6eb85d50d5e101453482b70c222a220b3c00701b2041c096810328fe059c08185a30b42231c3578a05085a28e20b3c00701b204b42ec800b0206041c00781670e5a2a14537842d157d059e2c1832b093e135a0b2c07301b2040c35782db0c420a04083800f0b065ca48574145850260ba083c0d9001e160c039812f08ba5794083412f800e0364081947f0259041e31191410f6a1e2454c832b1aca150a06cc073154629e456f842d151e001c03980d91c82008207ac06f25922b7a071ca612c06275206cc06b15fa29e4007845d00d603643da874b01c62b4c4f687051589038e0398aa3000e01cc010800f08ba01ac06c87bf0e361ecc8aa87b50e965a6ca7c94ff295a086c2d3814702aa12fcc0c812f00162b4ca38947f08d9036697c8b6c81130fc4259803124f61732039c00f05f629e4039895f0b1217240f782fb15fa48943da874b000e0aa4c1d800b05f623e456295c315a501ce00381ef15fa257c2c492250f6645543da874b0dfa03f422b807311661724154822f121a002c91d864915a62b1471b832929b203d43d6822d151d01e600382ab045e2434a04800a80e7001c15593ab28122b4c00595c31589004e2b2801280cf0adc039969f03c501264b381072c6a259201cc9671eb1002e0448a9f0072019c00540398092036401c800b004601e42348aef14ea059456d96770d5e2a2a03cc00b0452012201cc079001600e4232917b0072002c23280232d2609e201ccae906d600e4325800b01b2038c011843508c62b6c0b2982b159e592c53a80b307d610bc3ab8b331581038e0448a9e81b3022454f94210015022604480e30015028e19d83432dc50226044800b14ea256c05180cfad2602e601e800e8147001c005895b00ce2bbc31a804900762bac2bd80a313d245a4816849915821c3456740a38016256c0338aef0c6a57c4177408992b6022412380490146153c0d7857b033a002c0338aef056e0b74816904505b607445678ac1235a168419785a709ed028e575800b24be4ec2044c9e9048e) (ReplayFast.packedGroup 6 0x4c9ca6a920707a2086403d806880f3020401b844d25f21edc251808925c601e431a805b0be2021c438831b10f100de044805b006e152c03c8089131221ea043c4b501d2021a01bc0790c6a020427085f1001e115c97c87b7013e002c01b8c0f13420c6c49f4037801e01e402d808109c217c401b83f104761f24603887110f22f7c43e409f8102115c97c87bd0efe02242708621098a264c9b987af03b2268203cc635010217c403c8037013e068a03cc0790112020431a85f1131239d422692f9013f1ed492b893480f3022497181810102129c2ff86350be252d49dc92930a3e11340078321067a24fc11389a080b7188403c808903b2253c4398081011201e42f8895500b6259404f80ff1269027e4398081008a25444c48151001e115c936405b80b6022203cc01d12be01ac4b2808109c2069c97c87b7013e21cc4ab894f12fe303c2f8878512aa4b8c97c87b322aa02042d2893500f206240c5851f043a25440058237285d027e4a7801d12be01ac4b2808109c2303c035897f12ae113404f92f90f7e1c6cbec8951008a34c204fc23d1ed1022600e895e810f0a9c93a9272810303f400e874480cb0c8404040438482031200ec5f100ca00740d187b7010e02241f880bc803b021c0448043003a040a044c0430112027a05ed8430015022605e8089006103be10d8c76817b068c3da8789000a01942d080870302150c190832b001e4e8431d826901f902be98f800a80cb021c0218065015e02f4152808902064ce40778bd117922f3445f854081df13ec05e40898112021a05ec087008640b40438043015e019454c923b150a002c08181a30f6a1d845658abf115230b446b40af80ca07bc54c406580ca02bc0438043159607748168102815f01940438043025a068c3de87bf0efe1c6c56580fd157e0c9481688a880cb02bc02192250f661efc8aa871b00ca02f409180fc817b06e4aed88a880cb2a14057808700860e8c2a082b107be1f0c2d3981910fe019400594e12c31019611d84db11ce0192057c0870a5a001403989bd0259021e0218087013f04b40dc8102810f010c04381b9013e03e40c08abd000a18ec0d187b50be216840cc409f800a068c3da878901f2060403580ef1596068c3da80af01f206040028789010e03bc54c87b322aa1bf40868a85080a027c29f83e50125021e00281a30f6a1e2407c8181015e02f40778a9901f2060400281a30f6a1e2405e80ef00d62b2c07c80bd010e03e40c0800503461ed43c480bd01de010c3df81530476032c0cd88a882a7068c3df871b01fa2a14bec88a8810f00140d187b50f120604077804302a603f422681a30f7e1c6c54297e32f8a48dc04396f9040a002a0a9c043055a00140d187b50f1203bc0eb82850476032c34e82f6817b00140d187b501f2060405e40f9808600c40dc80f882474e8c55f40f981f201ac0d187b70be2002cc21810d159617c40d187b730862a140578abd01962a6422697e2821b0fe402140f9808600c415681ca815f00ac02182a9015e2af42d080f9039e095207cc1a30f6a060400280af017b2af431d826915a102be0c08043000a068c3da80af065e2c1c563806b159602f428b817b0a7a2afa05ec22f0552068c3d991550396078400580cb12162432057c7890a7e150c28b85a1160e2b1a04fc1a30f7e1c6c91b955f010d01d6572842500e90226816804280eb22e454a923f15c9010e313804280e3123c005404fa8aa002a021c0430206068c04487b5009e18e41348070809f010c027810303461efc38d808909c20d444468a01238e0ac444780430206068c04484e106a2013c500888d02a2129c3de877f14224c6c5034043813e010c1a880af009e2d8403a8a8d04d2281203ac04306a2013c5b08075017a068c3d99155015e0d442f889f32fea036c2718796813f010c1a880bd000a02bc3c4804f00d616d430d8207013e0fc40bf81732f325d9428a852b063e0c84a3b89e2808702f402780430bb2186c0ea40bd8a5a01cc09683c3008502be027852d0f6a1f5c0d18073025a0f941a084b9078658044de822b086a142ca9984bf166a2c548e24075809e04b41a88a1b03462d842918a1480875fd42f88043013e02f403a89df153202bc55240bd8be22b2c4f98b01015f54ccae587b7042d01d60278075137a14b400780730b06117419581a32a5e54f43da87b315221bf48aa840480eb013c4f18a85158e0ad4a9985772436572c282958b01f24ffc3e181870306054c1f283d70b56003c0578123064608e40b44043afea013c0218a99150a2b2c55e82b500ea003c2c1810d12a901d615a83e501f2115400285850aee065c5374043833e010c54d8eab065e003ca9783411549010e31a804f0be202f438987150e361e5c3db804303462a1c03a8a70833f2b642728ae4817b013c0cf8005017a532425489e4833f18d429680730682067c5438a69152212a4ab4419f931648da05ec04f000a068ca6487b50f6612a43c49155150e0ad4a179237010e03e41eb8225043e0f9405e800f0f3e5fc42d640ab8be21e5ca648df2811303f408181a30f6a1e243db80050062060431d80710b42150c1978089066256444f240898b4217c410b40718206001401881810c76068c3da87890a5a5fd49a089e3158e564430e8c2d0f520cc2027c04f06a201c407e8c0f094a)) (q (ReplayFast.packedGroup 6 0x7428f803f000a4b8c9bb800d006e188460780cb089a014c022935f2c265afc08381eb02ee07ea015c01d004a011401b803f004a007400292e326ee188413d96bf03d607ea00ec005004a007411781e300560f5402a80330063056c373401d803a003457e8005004a06e4010801d00622a345958043098e2e82021c021003a2dbc012800503720084546801d174205549134031800a00940dc801d1546007415a80f4804b00c4006801d15fa00c401f801d15f200940188021006e007475a8a8e804b00c4012801d14f100c6002826b004a010c0024025801a00140d187b50e960094018851f2e3e01b42a3866b0b3a166400184b5181e0c842d382b1231a30241f48b2508062b62018c00d00420074359802503461edc2f88ac5006228345ca831a806300340d187b5004a008400e86b30b9201340188068809b00742f88c0d016100c60d187bf0e3600dc00e8078804b001425d823f004a003c01e8036804b0014310800d0e3e00840d187bf0e3600dc4de808100b601a2006c00d000a40b40354021800a0a9c01086a300d500860108005294e152a010c021004a00fc01b8621006217240c7827b009a4df47f4404d804200c42e48621004a001413d818f007e00dc02685ed0bce05b47f4404d854e32e2018c0210b9208c4010c02500420014153803f003a18840e881af037200c41178cb904f601fc2f5802700161b24973810b22e6463c2d385bb01c202541ca829d086a0ac4b1a8ca480630744a3d80f700fe0f52012c005054e059400282a7047602dc01f80370c420134018937d00e612d4074975319020ac401284bf0f764a7cb954073803a0014026823b016e2efc01282b101bd00960d187bf0e3600741ef80248063068c3df871b0f6a1d8400e80b70476008400282a7006e0a7c14c80d301ca03a4158800b0062169c2cc859b1ee617a41cf89d7258e2924b018a9a809b0a9c0e8952280430014010811100e500c60d187bf0e360074604802581c62fd2010d2f3000b00740028adf003a00140268021004a22ccacf8afd03461ef43bf8031001601d42588175003a001402680211166009457e80310016068c3de877f2b3e01d40e782a9154600fc57c8601151e0ad42994075803a03f426386df2592110498d85a7056213ccbe9403183461ed43b0801d094213341ef8dff056203541d94005809a0114026802107f201b407e8021000a00c436f8121151100c62d383a4800b00840028025007e2c043008aa900da03f445c815125da0ac4253804d25260c840d187b50ec21d2c03a8ae500161104a0f92270a0e2b62012c2410049008600e8087006229e457e81ef004100c6043803f006251f402680370156027c1208a7f160219dc0228aa8815707e4026409f807e00dc3108a95119e07bc3324087807e00c4a3e804d006e188404f80ab03f2021a055c0ab0016027c01f804d006e02f445a8a7b0516080a055c09f007e2ff402680370cfa02ac05e88b500da01141d280fd154a169cbea40bdafce3ad43df88a10e3601b402280fd2fb229aa055c04d013e19f401f803128fa00dc3108087919e021a04fc04d007e00dc00e8af914f2008475a818d151d021e013804504f5019601f803714e22a1c75a8ad4809b01349718065048200fc03696b90f7a1dfc06d809f001e115c04389f313c655749b94087810e00fc04f800f00ca090403696b90f7a1dfc3d987550f6a036cad080ab017a53242d28ac7157a112c5c940bd80da036c04f800f08ae0194120803f2d721ef43bf80bd0016035c2629373157d02f62ff863500da036c032959d248a5da42d386df17263f1445640ab88ae2b2c45c85a5262e226c0d680ab15b249bc554409f810e0194120803f00da5ae43da874b0a3e26242a385132dce0cc4190924500065da415885a71812242c572941f15b1021e28f803f26ee0194120806d2d721ed406d80370be2144cb73924500065da415885a70f8629fc45c8b01159627cc0ce808680cb00fc01b801d0be215fc57c89ef116a4b8c28f8241252606045808065158d021e67c94e50096333a01fc03f006e1884043802b04f61b0cbce8874810f021c1cd40899b7238e41a09266807f00fc11d8b65010f022436180bd0b6603749d28c41006212d4651403f807e187404480870682084c0c781670061021e30e8525020e38e424497ed073e0fa40d187b50ec20074043835f001656fc04f40878c3a14940838e3909125fb41f481a3181e03140b88b64807f00fc30e8ed5010e1b0a05ec1f1055a00c2043c1b9039e07c4018403f811202f401f80fd0112007404384c715bd021e0358089010d00fe04481a30a4a187408383e9017a01ac607801d1bc603143de877f0f6a1d2c002854f1c72123498c86b301fa13b4a59803f1912319c1db8402807f1ef43bf84ef09da01ec3d991552862479c10c9795007d03163da8761003a002c5df8c2908f502f6292861d020e0fa40d187b50ec200741af800b2b7e38e461b839f013f2efc23d40898a4a50ec361851302d64912043c01d15f9020600e8a8e80f359b44f64069803a2a8a02dc01d00b632ecb368a5680b70074b9b81552472298201bc03712ca090404440378112016c01b867d011200dca78805a806f016c1428081006e113497c87b50f661ef43a5876122aa1dfc03c800b098a301496589931c9a) (q (ReplayFast.packedGroup 6 0x5fc10b817b07b201340b98043008a01b41f2806b000a03dc020805d01161a1439f86bd0212041409080d3009e041c06a84cd01960b24705417b841e035c0bf80f7008205ec25b949f0a1e01740368005010a086417a80dc843337f493d816d1bbd05ee020805d02f5085e0bf804d0086051c07b806d000a085c2878511034a12dc21a80bd02b651c43a7878d0e761c841cf8e3902e2523401f421780da00140bf804101ee03ec0b9819f07b20f9404593c881f718d431b80fb00d5083e0bf80f7035a01340b98043008a01b403580050c6a09143728207844200fa0d6c1ad0c6a0816022806a835b05fc026804301fa05440cf97ad0e2606b2101c36b06b508061b5835881630dac058400f8716003a0fec375001d07ee1b9800e83f30ddc00741f786fe003a0fac387001d07ce1bd800e83e3160400741ef8b0e003a0f5c37d001d07961b8800e83c70e0c00741e188a6003a0eec447001d07661ab800e83ab10fc007400b8922002a0e9c4930015074624b800a839f136400541cb8906002a074c0e9001506d625a800a834f12cc00541a58962002a0a4c5a10291055e0ab8024832f011c38f4195808e07620c5c49d112d05fe022803182fe169c0c580310a35062e0c580fd032a129407b419580d6065ca82802501ae032c0c580fd034a0ad40cf81950f9d062e08380cb032e54140358635004a067c0dc81730f8a1ba406b87970fae10143d3878d056a001430491c5097e03dc0c581710eba003cbc3803f02b660f20c5c0f7033e01ac31a81972a0a06e40b987a70f1a00141a0800f2dbe00fa0bfc02501ae065ca82806b034e062c07e81b5037205fa0ddc49f01ed05fe06582b50c6a067c0b980430f8a1dd40bf97dc836b065c002806b0c6a067c1528ecf02ea059c99c8171093214ec0ad851706b9069e0d380fd0317062c07b41a7834a009406b81972a0a01ac0cf81cf03720a940b980cb056a1dd20c5c4a5034a009406b81972a0a00140358635033e09a40c541a5a9a201aa0c5c18b0ee9065e0fc806d034a532c0cf8025032d0696036802501fa032c03580d703b2010c0a881a4833f068c0d3819e835b48e401f41a781ae011403580f70b42001403680fd03f205ac0a880cb034b0db4083416b834605ac015c02b000905ae022806b01ae010c0ec806d0a3e151c05e80fd01ee0c842d2804d294e05ac0658171056a069475b800a834b5fac3eb874b089e51c20d1c025033f01342d280f6832b131c083418b8fae0ac415a94f9019615040624181802e0b1c0da417381ee12b4021415f856e25b20a6c4a501f9042e0238aa28157011c4af408b8656003a031c195001d015654d89e501b2255a022c0550b6e011202cc57b007d01566198c1505ae5d9c2dd8bab0cc6179c09e91910461011672980f704821c740b880052a0a168402a816d004a011401f80c50196035c31c922a80ab00142d0871d02e2145c00d80fd007e032c252857b173d011600d8c0f205a042a00dce5301ee17647298055003616d4022814d25ae46b401282cb02e501562da85d90016127c729806d000a4ce402282a9054626f40ea9107001e178c0b885bd0b2e0f6485b40458bb2002c24f806d000a16d402a8a3322ce01140b885e30036117c2cb9339001e0e7c031951680ab16d42ec806d040e015400d865f03aa0ef414981d314a606c41078171031e05b413d8ffc80ab16d42ec933900aa197c14881d480ab176410385b50bc61864bb2859702e245248c78281069101162ec85b5029a459c2f1801b0b2e45cc99b403d8d8605c2018c2d303a21b0c0b8802504f606bc018403387ba003a018c059004d00be007803d007d009601282a9160e08bc5bb81f5007d009601791a1055208bc0f9818b006600c4012815f04ce0bfc166827e804b00bc0e88045000a009491d800b0be601ac07b80430196022c0834025808a2c1c15480dd09320604017817103a200140968517004a15ec7a4802b8b4203da012c0ab00aa0094015418b805e07cc0228b74804b1684012402f855208bc022820103fa00bc4c0818b07a906762e8800e833712945224199831a041a0cbc10701ae063603580fd019603dc30484a5098e5b02002c00515f5062e002823280b3001402c4041800a01020c4c005060505fe002838482fb0014319417b800a09b20b8c00515fd05b600282c282d300144a44165800a243a0adc0052cb9054e0028c9c825b00145db4123800a297a090c0052fbd04460028b16821b0014ae2410b800a56a2083c00515c5040e0028bee81ff00145a140f9800a28fa07bc005159103d60028c5481cf00145e740e5800a3182071c00512090386002892881b7001444e40d7800a2a9a065c005152503160028a7c817b001456b40b1800a162a055c0051399027e0028a5a812b00145104087800a299a040c00518d501fe0028caa80f3001465f4075800a3232039c005171901be0028b9880d700145814069800a27f2032c00511c5016e002893280ab00144d54053800a2942026c00513e1010e00288b6807f00144b14037800a2632015c005136d0096252844f02f900862bc800e803b039c005400d87e2002a002c00500420034012801d005600dc56c8a8700ca068c3d99155037201140378a9b27462b3201bc01d000a0034310871e80570074036802b03461ed43a583fd004a) (ReplayFast.packedGroup 6 0xc2f98189044252340c281030406364c0f4814f24225ffa004c2050c6a00940918173000a17cc01b87a7043a4f2c621878d078e01ec18580092082071c1088e5d022a48443c0874100ca15cc01e4065878e07f410080b107c6154c33c4037840a18d4012812302e6001402585f30006190410e93cb18861c6c35e83c706160414084808300ca061c0c180a900e20b9c01b4071841601f43d040658be64f2c6c981e9239e01f428c8696804b081401286350246000c0b980050be600bc3d387c50e7645541138a9d00ca039c30495110ca6012c3e78103097e0214037839f22bd009631a8123000600142f9809501f2388406d4013800601ac06b82b50195000e0228013000601c409e40038006009400980730c3a0222039c025005e004c25b80030d8638e411f81c7073e03dc03580cb009a03140218217195e106c3904071804a00bc00984b7028a004c039810700060d04109861d00e101ce26a802e80e301ac06580c500860aec476405d82e618d40ce817d2791004e0178003016e01c41518e390026017406e4071816e01c405281732a0a068c05e8072816f02dc001802516c901ce04080f501ca03fc5228072817b041c03580fd0196066c06240a5a75600ba038c003005e00949ef4003804a000a02cc1d9080d000e02c802f0a425b9c0019837028604ec027406f801a01c202cc00502e201640378025024501be017802502da01140b880050a2e4eac11981731e9101764d481a6805f0114017805d03ca04b4a65819f00d602f407e8da100de131412180f680df01bc120805d814e00bc02e8121181e067c2358da11cc233940b292fd02a501760a3802f181e532c022819f03bd00be02e806f00da00940c7816d000a024c017803f1ce205840f783e502324f6a017c06d00ba01bc0b08025031e05b4a7e8c25005e0f949ed8141042e06a202ec0a700de0094049805d014901d621e8bd5234901be02280d700ea05ac0378245008a00c4026806b2996067c60786350f2e1c4c0a480ca82d703f460794cb033e010c0a881de80eb02f406b94cb008a067c035820701960ad403a80f6829359b401f40a1808a01ac06580fb02d6028203ac0fb008a00c403584a900ea12fc0a44207808a00c402680fb00da00140ad81730393010c3d386e3040e03da050c2b5014207243e7814723ee03f2122c2a704890876177821d18850916a19815a84830aac0da80dc847b3b7405f8e6684732b84266827080ff07cc03f423783ee07e485841cf834a073c0054175834a05d2070c04b01c108d685181fb214908ce31b812d034e0512117cf7d226a11e4894422b9d7a07cc75341e782da461a068c6a501a107260aa80a081ab0a140bf8b6480eb00c403584a9033e03ec3c2874d0f4e1e3403a80d502ce05ac3ba85a70972067c07d823f01ae2ce48b6416b806201ac303860b02e22d940624149833e1f148aa87a50f9e03143038b6502e101d6036800500ea035c049816d029101d610782b502ce032a037c06f01e605aa037c0d7036a12e431b84bb2996079c07b804500de079403a81c9151a0c4412141c9856a01aa03ac1c900d501be25d94cb03ce07940da806f153601d415a81c989321f3ca06863709321f148aa87cf0b9607220f3c045097201e40da41c98932072432a85a722e107960bf854b02b5077e03580fd020e3684527415b8d5e059c0028c0f1b42041c07e815b017a507c3a580452a7e01aa0d4cf8301863b820c9c609075e4c349844181aeb6002a0abc103228e2a7209ec1a5028903ae74b80eb1d1a45bc0f98e8e81d707941b38e8e81270714075813d02ae0714075876d00da4fac0f7825f031e4fac1a28093200904f612981208253404c0fc900c8233058425c82ab027a04a2075c4b7047e03aa088c1f51d3103ae04d80eb0222117cbc381411b31044603080eb004a0174036816d031e377c05c816881d7018403680250246001425b818107b20f9408380f7102a077404280eb02e21a2c0ec85732ca6003a075c061004a01b404d81110b6615bc08c84fd04fe05b40c7825d01d63bac02d9002830326f4030802500da12dc083816d031e329c345817118420764806416f82de3f0c0f98fce82df07e40fa8fc6823312dc28681411915044617a93388157380483e81df1fed016e02d803b01550296020800080e3069c03840139c721b0ca3580132801016e19080ab014a05bc19f8337071a00fc1f28005008a0f6408892bf03020464091818f032618d4666808100b6012c043419382e617cc3d3873b01ee013434280428233009408c8527229a079a0c0c03102d9046613d8119032606a443a411984f6058c0c04111815605bc1c9833f071a011416780170a4e15c49d5827b017636643608131023204d414d8111183d05be052815d800a07bc01f40a5807e02acb9c943b04560574052856f0b7608ba0aec0ab02de05748fc422f8a3a52a4be6422b815650ec1a18025132d02ae0558171045602ac0b8833d00b20012115c1f1007d089ea82820e8157089c010c10d015600844b0410d83e20432113c3930c5a008c840410d83de011c57c401580c2005203fc1f921a101e60868079098201fa10fc49b093e039210ec39f1c7205c210cc4c703aa5c3210bc0f700da0014042815a82f701b4a82800501f60f641f280f701164f2a06ac20f01ae)))) (q (q (ReplayFast.packedGroup 6 0x2b1c30b8a6f042a2552003c0010046012c12980fd000e2af40268045159632cc26383eb181e09dc53780b30f4639141e582bf00ee04543a09250807f18bc0004023808a00fc00380030046014456c4023807e008c0288afc80470004026803f004610d449c87490eaa0104000942100a229fa020c001009a012c12980fd234e0904020403f808a0004026804b04a603f40038c0f004610d40238339007e01242d08041012e2b62020c001008e012c0249421009a094c07e8007181e008c21a893900821d2ca9f88b8807f000402594210cda06bc023804d04a603f40118435000e234c12082c109820fbc01f80b314e229e419a894d241a29ea01fc001031e01340258023086a3ba47a08ef7060e00fcb4740518002012c026825301fa001c6078023086a3a1cb9f83d90a6101360009421009a19b4570404d8002001c5668abf008e2b7c025895904a603f401184350a2e15eca9d8409013a0904456404b8002001c1168001009a09dc003804b014e008c23480931ca602e44ac895712ca01444a68075016638b409c9633039d013600080070096029c01184690126013474680b900a3001c96a404d8002001c02580a7004611a404993b1017225848b7895903b23a3a025c001000e008c0e284688093000412980fd000e2b7c56988b302960934a108a788087011c5694041829602341268a7e807f15540db93f92f8e02c2019c0450ea5004e26684c51229001e0198ca7007e00040118463000e45bc009862b04ee105420693ab00c200cc020804305f205bc02397a101e202ec094810d0365010e01985c480834b14097978c8027004c01fc0010046001c2089506802700ac00080070026016c02380010046118c0c78007082a4eac03080eb1ff603c405f92db1f5d004e00080070046118c9d8916f0025001e000802308c64eac03080070bc6184c30a862b04ce00f432381a70826151c5a382c1031e08f482b8307098a5d7a01ec0210091001e000802308c618bc00382f52756191ca10803f102a018c1548061008e063c078803d1dd5001e000862f00c2008c2318b8501ba001c019c0010046018423183e6800f00040d3862f0046118ca108041006604e40a0800700620c74c1b40418002069c0308041008a0b02020c0010046118c1b0942103220c641069267034e00c414b859c807f48a4b19841e807b078c0d44033805e00cc01b91008067078c019402f83ea00ba01bc1fb222d00ce7dd8f1c806300c401981f503c643e423c8f70806707d40f190fe806335340fb822e80430084000402f83ee07e487a401380fe004c861402ba7620002012c0270a9e01442459799071e05e485390a303fe42a2009c1f52179003e221843d15a100260ed8000800b13042628ae48007011c000c17f0006035c000806d008a01ac0028009001e00bc0d3800d00be05cc0cf810701ee03f40208033006e0f9c66b400f805e26240004009805e06540004005800a00040178045032e262403680790012003c2d2805301b600f404f860911de08640ea81710efa1d6402c400f808a0004036807901ea0394071860904325c640ea877d01fe1d64477805902e1002602280870b4a0202002c001005e06541078045000201b403c82c1043e013408380f700d601040028cd9277e4f3a002c045000201b403c82c1000201b40b8802f13120d9c67c81d91ae6384c01b80e0800300040dd82050002041c004815b0056012c00285f30d22032a004c17f009a00142f98173005608140258635039100060158045006200bc0008009137a056c0258045000a17cc0cc4009805e003402582050c6a000400285f302e6190438d86bd00123e84660809b028e0b9c10d800f247205a40848042801f00040179787097e081400285f302e6014c3048c650b4e588a004c205000a17cc31a81730f2e1dec102804301fa2f0c083400182ba05fc0918001001e087c31b80090009003e000800f02fe056c07b820501fa001404581230be600cc02e400f82fe048c022812d005e00340008005001e57ec19081e70002053407b400f82460114096800502e6002607b808b03cd00060228065002600bc022806b00d201cc018804d00e212dc02580dd00020354292816d007e019c0624001805e01a408381dd008a085c07b806b00e60194096804b001200140b8868b0ae6440c3c3878f0f224554397871b004a003c171810f022603241dd800080e700bc816812280e30194065406980ca05cc01784b70096011400285f30086067c018804d02f60282032c17f02b605cc00285f301f6010c07b8217009a087401f404b8006035a01ec003010e036c04a809f2caa01a201bc0330339009630491c5097e13340274009808a0024018804c801300bc01289bd0012056c08380cb03b205c406a80f7000a022c022806b0012056c065800301ae0ad408382db018a0a0485180b32f4202ec7864025808a00240ad800301ae041c00285a30be60632004c17f009a010c07b82050c6a0094091800302e600142f9802f00960024190808501160c9c3d386410f8a1e34371873b0e361af48da803d077e0f1c01b8109013602bca89815704920ae41738225024d00f600285f3000605cc1028635024600bc00480850f2e1dec32086bd0f4e1b8c3c6832701160c8402583cd075a00dc084809b015e13c40d68102806f) (ReplayFast.packedGroup 6 0x14c02f8045042a2c0203bc045169d017e0228a7e80b3131c5708959007b0854539401f803e006c0228003007a1f544b2863500b2017c4a2808b00ee303c0d087971fe61f5cbaf8335012a571c4ac4077808a1abc03b80b306ce08d2045c003008a007c02883450d5e105403b80b31d15017e0018051205a088c1a281a100be33147d1405f9e1e02fc7464059807a007c0018051031e1f1ca45902d0182068478780bf26ae3a3201ec01b003e000c23e818f205a029200fc02b00a2007c0408059082a104c01e4059803601cc89d401f800600ac00d8073014e007c02c8e55016e02a42bd8e9680b3007c987821504c9007e05380730eda025c72a401b8056006c0288059003e029c2d881351d15006e0288059003e029c043801b01d600e63a98265056e01e404e807e803f007c0288035810e02e200fc039006a007a01cc08b00a2006c2848167007100d60458051010e006c01a80b303ea42ba01ac08b00a20164043805f2c4a53f4a738035046e00ac1b2405f8116014400d8965097244ec74584ff20ae02f4266805e817b057c03a408b8036059c03b405d897e133402e40378116078c01b408ba20207cc8784055817a022a003c00700a900e60038038818f001caac40c5800e0d32000c66f000103060958000817b001c0bb40b7800e10c2059c00712cd02c600397d6815f001c6b240ad800e10ca055c007163902a600397d2814b589c00040a18182000204fc0071629025e003836e812b001c2b5409392420002047c0072f2d023600388de811755940004089800e08c2043c465000102168d780008107185c000408188c6000203fc007153501f60038a9880f3001c4524077800e0b6a039c00702c501c60038aa480db001c4a84065800e2a8a030c00714d50166230800080af001c5404049ad260002023c0011d7a012402b8045008e25940e0818f1cd9015e00080650076015c23296aa80af000401d80450092015c030805880af0004024804512ca011c02b8ebd05823aec26095810af608e201dc03b0001016600381632f2e397a024c04900b1015e024805900023af4036800300ae3aec03280731ca601c42bd8ca480e7001c54e81371cbe05540228c9e80db0124022806c80af0124022805700db01644b24057800201940228ebd0092070c036805708ca016464f405780023af402384bf00923ae493480ed00ae15ec570406d800e00042708e83008e0114024807302c604c41188e49069e06d4262806d08f231d462b8eb1065e0af474f4073800e2a740aa8e5e80e308a4000404980020124032406d994a131464c40659d7a0194918822a80cb078c74f4061836a0d3a019c001008e00cc5a5405980ca016403b800700ca01b4030805900e22a6c00790eb056a2a1c11d80de80e3001c54d815512ae1384607843525ee1e0c38d96f924722a1c2a089e480b30184036805900ca1384607844f00f22124039814709ea1dec3c187610e36001c54e96f900e101e6003806500c2113c036805909c2303c03c8a9d2ace0c2203cc44f056a4bdc3bd87830ec21c6c03883090b4e03bc2e14071800e13845448079115a058c038407b800e01ec000407984765d44069938901d101c60a5809d1cbd01b6158806509c2303c424800709c2303c54e8acd089e1a3202cc00700ca01c415884e1181e212445880a701362a7456692f703161dec0da806d0e96554402c407180ca01c4227807788862b32038c007014e026c03284e1181e018403884c5031613b454d878302aa1c6cb7c8a8704760a9c0c98acc80e3018412380a701e6026c03284e1181e01b4038807300f201da03dc1ef021501e600384e1181e131c276877b0f061d2c38d93951536255c39a815524722a1c9fd89e480ef01d415a815525ee3d3c3be869f01a101d60038a9c80e7001c4d38fb302aa2a72038c01f014e06d403284e12a420372036c0a7036a01ae08780dc80d3001c60b895080cb03f400080610c2e559403280b912ad0196032800103c2011c03481ef03e200ec57c40698002011c4af895907d618d4033d0ab12a90196032806701724aba033c00103c218d403380b9008e06e44af89352d2e168c5894067817221ca032c0f3013a029c75e4061800e09e400f405f854e03a40c0400f801e22aa02ec1a50a1501660a1800a80a701144b2401f800202b400f4023815a000200fc007000201647d4802302c603cc02e8e01003e011c9d881af004e018483e805300bd0186003800104620d3c099811b1b35017e700907d04121a1c0eb818f015501760038163023e045c08e91771b3501660648b2d24523a42029d5b9037e47e47fb40238002014c23084650172011c01140538002433c31880cd1d2248a40638f1080a345ec000404d800e2aa200ac0150001012e00080498cde0004231917b0087001c13c4041856e52b43ee871b07ca267a007c00715362b34007804115a2010cb8c8a708087011456c40418002394c56c800f14e2001c54d800f159a0adc02085f312ae010c56a86d5016a2794543817506624af455e4043800e023c000404180860002019c5a11675003e4ab8001001e033c568400f800e2a6c566833102a213840b18033000213840228047001e2b645698abd04d254fa019c0a70c6a00cc66e403f8c0e18245704023868a068485a40078002008c00393b1007e)) (q (ReplayFast.packedGroup 5 0xb040b780110982002c00e4013857a499c0099267073e10d427083d900c6280c008401b804a002425d84e1001a0b0400d8021082a01ac0184021804212ec18b8360804300240098415002a05bc064802080370064004801524ce004c20a801b001704e4005401b882a049400d975c801b002400a8025001a013c037813924ce004c20a800a801b13840128009002a069c0068027002610540a0800a804f499c016402589c20f9a00ac4e107ce01cc2e2902d0111002e0b78111281d000600c854f0b4e0004013937d001605642cc4001800202842d3854f06ce16fc2de8019007a020c042904b0c9a07340128135011200ac2a78367000600540dc81a1068a1db40538e2d0186018a015c469205a025c7ec805b00c500062d385bd07b200640418085086a00cc2a7800100720124607802b303206ac017868d01f900f600c80330a9e169c05c8039009200acc0c81ab005e07340128135007a15542a98ef101863e4201ec5a700923f640aa80fc80735e642cb852906d100de0ec911a806701b405c80298052020c001804b010a01fc03a843500ca092c03e402f8b4e16fc2a7864b056219348258141058205642cb8599039607b2015c5a7018d00a603082470031002e12e800a804f0964005402584b6002a011c0830031004e1cb80128043011c0fa81f91d590076019913503e6445200dc0832526028c97140198086002a00bc0550015004e0178036802301d40468bbc8017008c0288021003602ec099922902820204043802b008a002c0088239003a4c3c05b8e548023002c0288021003602ec00c8011026604fc0a08087005601148568fad013e06f405b400b80a2008400d80bb002e00ac0d88027001600641b48011027e05040438045004a040400981bd003a13040564013808a01440108087003604e4b198141027e02ec00880190016005c01581b1004a0da41a480270202004c0999229010200e40478e548027131c26680ad03a2164c04c400b80a2008400d802b017600641b4801703620044099813f24520504b198139010e01145708025004e02ac0808091037a00a432383a10016004c48d40218006006c05d948b005606bc09f804510ea2594034802b004242ba019c1f903ea443c88f84791ef100c601881d2803f06d4111401b8056006c030806d042a01c200dc01b003e016407e80510102303c019894d00a210d40aa84ef0ef24554a5680528067006c00f805901fa01440408c0f007a00cc10a8ad480670144040843505b201dc31a80332c5100f602f803d15c1017e00d801f00b203f40288081181e1c8c3bd874b272a026c89d813720ad016600d80fd00b2) (q (ReplayFast.packedGroup 4 0x9441f5806680030014006804512ca256401d89610002001c043804907ca253402e8040800f002c002804512ca25644ab8cb301f900160038005000600ec57c4007800e03f401a8008800f002c002800315a6011457e800f15bd001605c80190016004431a8005007600340248c0f01fa001c06c89ef13ce003e0008cb2800b005c01d8023010a004401f84350016003407e8155181e0114bc1800f003e001461d91570695003e005800f00260cbc9d6840b1159004e005892e8023002c0118085086a00ec0228ad915ca2c0428b857b29ea2b2a006c03b00da00340148070801b00340018064801b002c036807b001a01fc29680af2d2e063c5be400d808a000c036806500260054005806d00ca00ec038857b00fe003400d874f0f1a0042006c00b00fe01d41b3800c8027002c01d8071009a02c403f969700ea004c04280830bce018493180b500ad006e005807f086a51c400f80790956507c03a401580ca01340048013801601fc21a8087181e03f403a953f0e964eb403e4011a8be01f2006c251006d002e022804b00160064041809301f9002e00c84e1002a0034160801b0016009400280c51f9a3f5c0f58fbc8017006400a800d00361384005805b018a13841608fd7098a02e44b2400b8012104420a8015001a006c009881509c2) (ReplayFast.packedGroup 0 0xb008a000c000800512ae257c4b2863512b2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34553 : (runProg 6 (evenMask 217) (s34553,get4 s34553 0) p34553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h4 h12 h26 h28 h30 h64 h76 h79 h84 h90 h102 h107 h116 h117 h120 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u4 Z141 4)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s34553 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4227,Z7535,(R u1 Z4 1)⟩,⟨(R Z1126 u118 118),Z5222,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2151,(R Z5656 u102 102),Z2151,Z2151⟩,⟨(R u57 Z3020 57),(R Z6996 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4914 u84 84),(R (R Z7695 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5327 u26 26) u90 90),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2320,Z5772,Z2320,Z2320⟩,⟨Z3357,Z7121,Z3357,Z3357⟩⟩,⟨⟨Z674,(R Z5006 u102 102),(R Z7810 u116 116),Z674⟩,⟨(R Z1657 u128 128),(R (R Z5411 u26 26) u90 90),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2489,(R Z6286 u116 116),Z2489,Z2489⟩,⟨Z3595,Z7234,Z3595,Z3595⟩⟩,⟨⟨Z864,(R Z5115 u84 84),Z864,Z864⟩,⟨(R u4 Z1833 4),Z5527,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2676,(R Z6694 u116 116),Z2676,Z2676⟩,⟨Z3763,Z7402,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4327 u102 102),(R Z7578 u28 28),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1187,Z5245,Z1187,Z1187⟩,⟨Z2188,(R Z5678 u107 107),Z2188,Z2188⟩,⟨Z3071,Z7038,Z3071,Z3071⟩⟩,⟨⟨Z484,(R (R Z4937 u26 26) u90 90),(R Z7732 u116 116),Z484⟩,⟨(R Z1499 u125 125),(R (R Z5345 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u62 Z2358 62),(R Z5802 u107 107),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3427,Z7148,Z3427,Z3427⟩⟩,⟨⟨Z695,Z5034,Z7831,Z695⟩,⟨Z1712,Z5436,Z1712,Z1712⟩,⟨(R u121 Z2541 121),Z6370,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7272,Z3635,Z3635⟩⟩,⟨⟨(R Z938 u3 3),(R (R Z5138 u84 84) u102 102),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z1873,(R Z5553 u107 107),Z1873,Z1873⟩,⟨(R u62 Z2789 62),Z6897,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3824,(R Z7444 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4439,Z7598,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 Z1279 121),(R Z5267 u102 102),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2248,Z5707,Z2248,Z2248⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7058 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u12 Z550 12),Z4956,(R Z7751 u28 28),(R u12 Z550 12)⟩,⟨(R Z1574 u15 15),(R (R (R Z5365 u26 26) u90 90) u102 102),(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨Z2402,Z5855,Z2402,Z2402⟩,⟨Z3470,Z7167,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R Z5064 u84 84) u107 107),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1754,(R Z5459 u102 102),Z1754,Z1754⟩,⟨Z2585,Z6522,Z2585,Z2585⟩,⟨Z3689,(R Z7290 u116 116),Z3689,Z3689⟩⟩,⟨⟨(R u4 Z986 4),(R (R Z5163 u84 84) u107 107),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1949,Z5591,Z1949,Z1949⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6923,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,⟨Z3866,Z7468,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u7 Z306 7),(R Z4619 u107 107),(R Z7645 u28 28),(R u7 Z306 7)⟩,⟨Z1377,Z5302,Z1377,Z1377⟩,⟨Z2280,(R Z5736 u102 102),Z2280,Z2280⟩,⟨(R (R Z3260 u125 125) u128 128),Z7078,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z628 79),Z4986,Z7777,(R u79 Z628 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5385 u26 26) u90 90) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,(R Z6130 u28 28),Z2454,Z2454⟩,⟨Z3528,Z7207,Z3528,Z3528⟩⟩,⟨⟨Z800,(R (R (R Z5083 u26 26) u84 84) u90 90),Z800,Z800⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z5502,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨Z2655,Z6610,Z2655,Z2655⟩,⟨Z3735,Z7342,Z3735,Z3735⟩⟩,⟨⟨(R Z1097 u30 30),(R (R Z5196 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2053 u56 56),(R Z5624 u107 107),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2953 121),Z6955,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨Z4067,Z7497,Z4067,Z4067⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4263 u26 26) u90 90),Z7548,(R u1 Z13 1)⟩,⟨(R u7 Z1135 7),Z5227,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2161,(R Z5662 u102 102),Z2161,Z2161⟩,⟨(R u57 Z3030 57),Z7005,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4920 u84 84),Z7708,(R u65 Z415 65)⟩,⟨(R Z1469 u30 30),(R (R (R Z5331 u26 26) u90 90) u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2332,Z5778,Z2332,Z2332⟩,⟨Z3375,(R Z7126 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R Z678 u30 30),Z5013,Z7818,(R Z678 u30 30)⟩,⟨(R u1 Z1666 1),(R Z5420 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,(R Z6311 u28 28),Z2498,Z2498⟩,⟨Z3610,Z7244,Z3610,Z3610⟩⟩,⟨⟨Z897,(R Z5121 u84 84),Z897,Z897⟩,⟨(R u4 Z1838 4),(R Z5536 u102 102),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2686,Z6885,Z2686,Z2686⟩,⟨Z3776,Z7408,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4347,Z7584,(R u1 Z42 1)⟩,⟨Z1203,(R Z5249 u107 107),Z1203,Z1203⟩,⟨Z2202,Z5682,Z2202,Z2202⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7043 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R (R Z4941 u26 26) u90 90) u102 102),(R Z7736 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R u126 Z1541 126),(R (R Z5351 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2365 62),(R Z5810 u107 107),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3439,Z7154,Z3439,Z3439⟩⟩,⟨⟨Z701,Z5040,(R Z7835 u116 116),Z701⟩,⟨Z1723,(R Z5443 u102 102),Z1723,Z1723⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6394 u116 116),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3649,(R Z7276 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R (R Z5143 u84 84) u102 102),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨(R u117 Z1914 117),Z5561,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2842,Z6905,Z2842,Z2842⟩,⟨Z3835,(R Z7448 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z247,Z4491,Z7613,Z247⟩,⟨Z1358,Z5271,Z1358,Z1358⟩,⟨(R u12 Z2252 12),(R Z5712 u102 102),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z7063,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u12 (R u4 Z557 4) 12),Z4964,(R Z7755 u28 28),(R u12 (R u4 Z557 4) 12)⟩,⟨(R u79 Z1582 79),(R (R (R Z5371 u26 26) u90 90) u102 102),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨Z2409,Z6041,Z2409,Z2409⟩,⟨Z3498,Z7181,Z3498,Z3498⟩⟩,⟨⟨(R u12 Z770 12),(R Z5071 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1761 u102 102),Z5466,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z6550 u28 28),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3707,Z7298,Z3707,Z3707⟩⟩,⟨⟨Z1044,(R Z5172 u84 84),Z1044,Z1044⟩,⟨(R u7 Z1986 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2939 57),Z6928,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z3875,Z7473,Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R (R u7 (R Z317 u3 3) 7) u15 15),Z4651,Z7656,(R (R u7 (R Z317 u3 3) 7) u15 15)⟩,⟨Z1384,(R (R Z5313 u26 26) u90 90),Z1384,Z1384⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z5746 u102 102),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3321,Z7086,Z3321,Z3321⟩⟩,⟨⟨Z635,Z4992,Z7783,Z635⟩,⟨Z1633,(R (R Z5391 u26 26) u90 90),Z1633,Z1633⟩,⟨Z2463,Z6175,Z2463,Z2463⟩,⟨Z3546,Z7212,Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z5089 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),(R Z5512 u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨Z2659,(R Z6622 u116 116),Z2659,Z2659⟩,⟨Z3741,(R Z7355 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z1102 u30 30),(R (R Z5200 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z5631,Z2083,Z2083⟩,⟨(R u121 Z2961 121),Z6968,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4087 u107 107),(R Z7512 u28 28),(R Z4087 u107 107),(R Z4087 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4279 u26 26) u90 90) u107 107),Z7553,(R u65 Z21 65)⟩,⟨(R u7 Z1143 7),Z5234,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,Z5666,Z2173,Z2173⟩,⟨(R u57 Z3034 57),Z7018,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4926 u102 102),(R Z7716 u116 116),(R u65 Z424 65)⟩,⟨Z1475,(R (R Z5335 u26 26) u90 90),Z1475,Z1475⟩,⟨(R Z2344 u125 125),(R Z5790 u107 107),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3382,(R Z7132 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z685,Z5020,Z7822,Z685⟩,⟨(R u65 Z1694 65),Z5424,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2505 u128 128),Z6334,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3614,(R Z7252 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5127 u84 84) u102 102),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1849,(R Z5542 u107 107),Z1849,Z1849⟩,⟨(R u117 Z2758 117),Z6889,(R u117 Z2758 117),(R u117 Z2758 117)⟩,⟨Z3783,Z7416,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4383,(R Z7589 u28 28),(R u65 Z68 65)⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5253,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2213,Z5688,Z2213,Z2213⟩,⟨(R Z3120 u128 128),Z7047,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4945 u26 26) u90 90),(R Z7741 u28 28),(R u12 Z496 12)⟩,⟨Z1553,(R (R Z5355 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u126 Z2377 126),Z5823,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z7158,Z3446,Z3446⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5050,(R Z7844 u116 116),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1730,Z5447,Z1730,Z1730⟩,⟨Z2563,(R Z6442 u116 116),Z2563,Z2563⟩,⟨Z3661,Z7280,Z3661,Z3661⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5150 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨Z1930,Z5572,Z1930,Z1930⟩,⟨(R Z2850 u56 56),Z6911,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3854,Z7454,Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z270,(R Z4551 u102 102),(R Z7625 u116 116),Z270⟩,⟨(R Z1366 u28 28),(R Z5283 u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2256,(R (R Z5719 u102 102) u107 107),Z2256,Z2256⟩,⟨(R Z3233 u64 64),Z7068,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4969,(R (R Z7761 u28 28) u116 116),(R (R u12 Z569 12) u28 28)⟩,⟨(R u79 Z1589 79),(R (R Z5375 u26 26) u90 90),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2418,(R Z6062 u28 28),Z2418,Z2418⟩,⟨Z3506,Z7193,Z3506,Z3506⟩⟩,⟨⟨Z774,(R (R (R Z5075 u26 26) u84 84) u90 90),Z774,Z774⟩,⟨Z1765,(R Z5474 u107 107),Z1765,Z1765⟩,⟨Z2617,(R (R Z6563 u28 28) u116 116),Z2617,Z2617⟩,⟨Z3713,Z7303,Z3713,Z3713⟩⟩,⟨⟨(R u117 Z1058 117),(R Z5178 u84 84),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u7 Z1993 7),(R Z5607 u102 102),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2943 57),Z6933,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨Z3879,Z7482,Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z4904 u84 84),Z7669,(R u7 Z338 7)⟩,⟨Z1391,(R (R Z5317 u26 26) u90 90),Z1391,Z1391⟩,⟨(R Z2294 u76 76),(R Z5756 u107 107),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3328,(R Z7093 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R Z650 u69 69),Z4996,Z7798,(R Z650 u69 69)⟩,⟨Z1640,(R (R Z5397 u26 26) u90 90),Z1640,Z1640⟩,⟨(R Z2478 u64 64),(R Z6195 u28 28),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3572,Z7220,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z843 65),(R Z5102 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1821,Z5516,Z1821,Z1821⟩,⟨(R Z2663 u116 116),Z6638,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3753,Z7372,Z3753,Z3753⟩⟩,⟨⟨Z1107,(R (R Z5206 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u121 Z2115 121),Z5637,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6976,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4131 u84 84),(R Z7522 u28 28),(R Z4131 u84 84),(R Z4131 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4295 u26 26) u90 90),(R Z7564 u116 116),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),Z5239,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2183,(R Z5672 u107 107),Z2183,Z2183⟩,⟨(R u121 Z3055 121),(R Z7032 u116 116),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z436,Z4931,(R Z7725 u116 116),Z436⟩,⟨(R Z1495 u125 125),(R (R (R Z5341 u26 26) u90 90) u102 102),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2348,(R Z5796 u107 107),Z2348,Z2348⟩,⟨Z3388,Z7138,Z3388,Z3388⟩⟩,⟨⟨Z690,(R Z5027 u107 107),Z7826,Z690⟩,⟨(R u65 Z1701 65),Z5431,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2516 57),Z6354,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3618,Z7261,Z3618,Z3618⟩⟩,⟨⟨Z917,(R Z5132 u84 84),Z917,Z917⟩,⟨(R (R Z1868 u68 68) u116 116),Z5549,(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6893,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨Z3799,Z7430,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z158 4) 12),Z4419,(R Z7593 u28 28),(R u12 (R u4 Z158 4) 12)⟩,⟨(R u57 Z1254 57),(R (R Z5259 u102 102) u107 107),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2244,Z5696,Z2244,Z2244⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7051 u116 116),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4951 u26 26) u90 90),(R (R Z7746 u28 28) u116 116),(R u79 Z531 79)⟩,⟨Z1562,(R (R Z5361 u26 26) u90 90),Z1562,Z1562⟩,⟨(R u126 Z2390 126),Z5841,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3454,Z7163,Z3454,Z3454⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5059 u84 84),(R Z7851 u116 116),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1741,Z5453,Z1741,Z1741⟩,⟨Z2576,Z6502,Z2576,Z2576⟩,⟨Z3672,(R Z7285 u116 116),Z3672,Z3672⟩⟩,⟨⟨(R u4 Z976 4),(R Z5156 u84 84),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1937,(R Z5587 u102 102),Z1937,Z1937⟩,⟨(R u117 Z2862 117),Z6918,(R u117 Z2862 117),(R u117 Z2862 117)⟩,⟨Z3861,Z7461,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),Z4587,Z7631,(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1372,Z5293,Z1372,Z1372⟩,⟨(R u12 Z2260 12),(R Z5725 u102 102),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3256,Z7074,Z3256,Z3256⟩⟩,⟨⟨(R Z621 u15 15),Z4977,(R Z7765 u28 28),(R Z621 u15 15)⟩,⟨(R u79 Z1598 79),(R (R Z5381 u26 26) u90 90),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R u79 Z2431 79),Z6089,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3519,Z7202,Z3519,Z3519⟩⟩,⟨⟨(R Z782 u15 15),(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R Z1787 u3 3),Z5482,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2632,Z6590,Z2632,Z2632⟩,⟨Z3719,Z7323,Z3719,Z3719⟩⟩,⟨⟨Z1077,(R Z5186 u84 84),Z1077,Z1077⟩,⟨Z2030,(R Z5617 u107 107),Z2030,Z2030⟩,⟨(R u57 Z2948 57),Z6939,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨Z3883,(R Z7488 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u7 Z342 7),(R (R Z4910 u84 84) u102 102),(R Z7690 u28 28),(R u7 Z342 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5321 u26 26) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2310,Z5763,Z2310,Z2310⟩,⟨Z3341,Z7103,Z3341,Z3341⟩⟩,⟨⟨Z656,(R Z5002 u102 102),Z7803,Z656⟩,⟨Z1649,(R (R Z5403 u26 26) u90 90),Z1649,Z1649⟩,⟨Z2482,Z6219,Z2482,Z2482⟩,⟨Z3579,(R Z7225 u116 116),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z851 65),(R Z5109 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u4 Z1827 4),(R Z5523 u107 107),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2669,Z6670,Z2669,Z2669⟩,⟨Z3758,(R Z7381 u116 116),Z3758,Z3758⟩⟩,⟨⟨Z1114,(R Z5211 u102 102),Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z5652,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6990 u116 116),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4187 u84 84),(R Z7527 u28 28),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4231,Z7539,(R u1 Z5 1)⟩,⟨(R Z1127 u118 118),Z5223,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2157,(R Z5657 u102 102),Z2157,Z2157⟩,⟨(R u57 Z3021 57),(R Z6997 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4915 u84 84),Z7698,(R u1 Z392 1)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5328 u26 26) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2323,Z5773,Z2323,Z2323⟩,⟨Z3359,Z7123,Z3359,Z3359⟩⟩,⟨⟨(R Z675 u30 30),(R Z5007 u102 102),(R Z7813 u116 116),(R Z675 u30 30)⟩,⟨(R Z1658 u128 128),(R (R Z5417 u26 26) u90 90),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2491,Z6294,Z2491,Z2491⟩,⟨Z3596,Z7241,Z3596,Z3596⟩⟩,⟨⟨Z871,(R (R Z5118 u84 84) u107 107),Z871,Z871⟩,⟨(R u4 Z1834 4),Z5530,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2680,Z6698,Z2680,Z2680⟩,⟨Z3764,Z7403,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4331,Z7579,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1193,Z5246,Z1193,Z1193⟩,⟨Z2196,(R Z5679 u107 107),Z2196,Z2196⟩,⟨(R Z3092 u64 64),Z7039,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4938 u26 26) u90 90),(R Z7733 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨(R u126 Z1530 126),(R (R Z5346 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u62 Z2360 62),(R Z5805 u107 107),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,(R Z7150 u116 116),Z3430,Z3430⟩⟩,⟨⟨Z696,Z5035,(R Z7832 u116 116),Z696⟩,⟨Z1715,Z5437,Z1715,Z1715⟩,⟨(R u121 Z2542 121),Z6374,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,Z7273,Z3642,Z3642⟩⟩,⟨⟨(R Z940 u3 3),(R (R (R Z5139 u84 84) u102 102) u107 107),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z1876,(R Z5554 u107 107),Z1876,Z1876⟩,⟨(R u62 Z2790 62),Z6898,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3825,(R Z7445 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4443,Z7601,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 Z1280 121),(R Z5268 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2249 12),(R Z5709 u102 102),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u126 Z3205 126),Z7059,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u12 (R u4 Z551 4) 12),(R Z4957 u107 107),(R (R Z7752 u28 28) u116 116),(R u12 (R u4 Z551 4) 12)⟩,⟨(R Z1578 u15 15),(R (R (R Z5366 u26 26) u90 90) u102 102),(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2403,Z5856,Z2403,Z2403⟩,⟨Z3471,(R Z7168 u116 116),Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R Z5066 u84 84),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1758,(R Z5462 u102 102),Z1758,Z1758⟩,⟨Z2586,(R Z6527 u116 116),Z2586,Z2586⟩,⟨Z3690,Z7293,Z3690,Z3690⟩⟩,⟨⟨(R u4 Z989 4),(R (R Z5164 u84 84) u107 107),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1950,Z5592,Z1950,Z1950⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),Z6924,(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩,⟨Z3868,Z7469,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 Z309 7),Z4623,(R Z7647 u28 28),(R u7 Z309 7)⟩,⟨Z1378,Z5305,Z1378,Z1378⟩,⟨Z2282,(R Z5738 u102 102),Z2282,Z2282⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7080 u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z629 79),Z4989,Z7778,(R u79 Z629 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5388 u26 26) u90 90) u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2455,(R Z6131 u28 28),Z2455,Z2455⟩,⟨Z3531,Z7208,Z3531,Z3531⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R (R Z5086 u26 26) u84 84) u90 90),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R (R Z1814 u67 67) u103 103),Z5508,(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨Z2656,Z6614,Z2656,Z2656⟩,⟨Z3737,Z7346,Z3737,Z3737⟩⟩,⟨⟨(R Z1098 u30 30),(R (R (R Z5197 u26 26) u90 90) u102 102),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2055 u56 56),Z5625,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2955 121),Z6960,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4071,Z7498,Z4071,Z4071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4267 u26 26) u90 90),Z7549,(R u1 Z15 1)⟩,⟨(R u7 Z1137 7),Z5228,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,(R Z5663 u107 107),Z2162,Z2162⟩,⟨(R u57 Z3031 57),Z7006,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4921 u26 26) u90 90),Z7712,(R u65 Z418 65)⟩,⟨(R Z1470 u30 30),(R (R Z5332 u26 26) u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2336,Z5782,Z2336,Z2336⟩,⟨Z3376,(R Z7128 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z682,Z5014,Z7819,Z682⟩,⟨(R u1 Z1672 1),Z5421,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u128 128),Z6314,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3611,(R Z7246 u116 116),Z3611,Z3611⟩⟩,⟨⟨Z909,(R Z5122 u84 84),Z909,Z909⟩,⟨Z1839,(R Z5537 u102 102),Z1839,Z1839⟩,⟨(R Z2691 u56 56),Z6886,(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3778,(R Z7409 u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4367,Z7585,(R u1 Z44 1)⟩,⟨(R Z1205 u56 56),Z5250,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,Z5685,Z2207,Z2207⟩,⟨Z3107,Z7044,Z3107,Z3107⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4942 u26 26) u90 90),(R Z7737 u28 28),(R Z491 u90 90)⟩,⟨(R u126 Z1542 126),(R (R (R Z5352 u26 26) u90 90) u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 Z2367 62),(R Z5816 u107 107),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3441,Z7155,Z3441,Z3441⟩⟩,⟨⟨Z702,Z5041,Z7836,Z702⟩,⟨Z1724,Z5444,Z1724,Z1724⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6409 u28 28),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3651,Z7277,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R (R Z5146 u84 84) u102 102),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),Z5566,(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨Z2843,(R Z6907 u28 28),Z2843,Z2843⟩,⟨Z3837,(R Z7449 u28 28),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z267,Z4511,Z7615,Z267⟩,⟨(R Z1362 u28 28),Z5276,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2253,(R Z5715 u102 102),Z2253,Z2253⟩,⟨Z3211,Z7064,Z3211,Z3211⟩⟩,⟨⟨(R u12 Z559 12),Z4965,(R (R Z7757 u28 28) u116 116),(R u12 Z559 12)⟩,⟨Z1583,(R (R (R Z5372 u26 26) u90 90) u102 102),Z1583,Z1583⟩,⟨Z2412,Z6043,Z2412,Z2412⟩,⟨Z3500,Z7182,Z3500,Z3500⟩⟩,⟨⟨(R u12 Z771 12),(R Z5072 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1762,Z5467,Z1762,Z1762⟩,⟨(R Z2611 u118 118),(R Z6554 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3708,Z7299,Z3708,Z3708⟩⟩,⟨⟨(R Z1046 u53 53),(R Z5173 u84 84),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1987 7),(R Z5600 u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z6929,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z3876,Z7475,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u7 (R u4 Z335 4) 7),Z4667,Z7663,(R u7 (R u4 Z335 4) 7)⟩,⟨Z1388,(R (R Z5314 u26 26) u90 90),Z1388,Z1388⟩,⟨(R (R Z2291 u76 76) u107 107),(R Z5752 u102 102),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3322,Z7088,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z638 79),(R Z4993 u107 107),Z7787,(R u79 Z638 79)⟩,⟨Z1634,(R (R Z5392 u26 26) u90 90),Z1634,Z1634⟩,⟨Z2467,Z6178,Z2467,Z2467⟩,⟨Z3547,(R Z7213 u116 116),Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z5091 u84 84) u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1818,Z5513,Z1818,Z1818⟩,⟨(R Z2660 u116 116),Z6626,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3746,(R Z7356 u28 28),Z3746,Z3746⟩⟩,⟨⟨Z1103,(R (R Z5201 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u57 Z2086 57),Z5632,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2962 121),(R Z6969 u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4095,Z7515,Z4095,Z4095⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4283 u26 26) u90 90),(R Z7559 u116 116),(R u65 Z22 65)⟩,⟨(R u7 Z1145 7),Z5235,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2175,Z5667,Z2175,Z2175⟩,⟨(R u121 Z3045 121),Z7019,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4927,Z7717,(R u65 Z427 65)⟩,⟨Z1484,(R (R Z5338 u26 26) u90 90),Z1484,Z1484⟩,⟨(R Z2345 u125 125),(R Z5791 u107 107),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3384,(R Z7133 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z686,(R Z5021 u107 107),Z7823,Z686⟩,⟨(R u65 Z1695 65),Z5425,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2506 u128 128),Z6335,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3615,(R Z7253 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5128 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1855,Z5544,Z1855,Z1855⟩,⟨(R u117 Z2761 117),Z6890,(R u117 Z2761 117),(R u117 Z2761 117)⟩,⟨Z3784,Z7419,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4387 u107 107),(R Z7590 u28 28),(R u65 Z69 65)⟩,⟨Z1235,Z5256,Z1235,Z1235⟩,⟨Z2214,Z5691,Z2214,Z2214⟩,⟨(R (R Z3123 u116 116) u128 128),Z7048,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u12 Z503 12),(R (R Z4946 u26 26) u90 90),(R Z7742 u28 28),(R u12 Z503 12)⟩,⟨Z1554,(R (R Z5356 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u126 Z2380 126),Z5827,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z7159,Z3447,Z3447⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),Z5056,Z7845,(R u79 (R u71 Z736 71) 79)⟩,⟨Z1735,Z5448,Z1735,Z1735⟩,⟨Z2566,(R Z6443 u116 116),Z2566,Z2566⟩,⟨Z3663,(R Z7281 u116 116),Z3663,Z3663⟩⟩,⟨⟨Z971,(R Z5151 u84 84),Z971,Z971⟩,⟨Z1931,Z5576,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6913,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,⟨Z3858,Z7456,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z271,(R Z4555 u107 107),Z7627,Z271⟩,⟨Z1368,(R Z5284 u107 107),Z1368,Z1368⟩,⟨(R u12 Z2257 12),(R (R Z5720 u102 102) u107 107),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨(R Z3234 u64 64),Z7069,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z599,(R Z4970 u107 107),(R Z7762 u28 28),Z599⟩,⟨(R u79 Z1591 79),(R (R Z5376 u26 26) u90 90),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R Z2423 u15 15),Z6070,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3512,Z7197,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z775 12),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨Z1767,(R Z5475 u107 107),Z1767,Z1767⟩,⟨Z2619,Z6570,Z2619,Z2619⟩,⟨Z3715,Z7314,Z3715,Z3715⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5181 u84 84),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1995 7),(R Z5608 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2945 57),(R Z6936 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z3880,(R Z7484 u116 116),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u7 (R u4 Z339 4) 7),(R (R (R Z4905 u26 26) u84 84) u90 90),Z7674,(R u7 (R u4 Z339 4) 7)⟩,⟨Z1392,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1392,Z1392⟩,⟨Z2295,(R Z5759 u107 107),Z2295,Z2295⟩,⟨Z3333,Z7094,Z3333,Z3333⟩⟩,⟨⟨Z652,Z4997,Z7799,Z652⟩,⟨Z1643,(R (R Z5398 u26 26) u90 90),Z1643,Z1643⟩,⟨(R Z2479 u64 64),Z6202,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3574,Z7222,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z845 65),(R Z5103 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1822 4),Z5519,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2664 u116 116),Z6641,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3754,(R Z7375 u116 116),Z3754,Z3754⟩⟩,⟨⟨Z1108,(R (R Z5207 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z5638,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6978,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4135 u84 84),(R Z7523 u28 28),(R Z4135 u84 84),(R Z4135 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4307 u26 26) u90 90),Z7565,(R u65 Z33 65)⟩,⟨Z1182,Z5240,Z1182,Z1182⟩,⟨Z2185,(R Z5673 u107 107),Z2185,Z2185⟩,⟨(R u121 Z3057 121),Z7033,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z440,Z4932,Z7726,Z440⟩,⟨(R Z1496 u125 125),(R (R Z5342 u26 26) u90 90),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 Z2351 62),(R Z5797 u107 107),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3390,Z7141,Z3390,Z3390⟩⟩,⟨⟨Z691,(R Z5028 u107 107),(R Z7828 u116 116),Z691⟩,⟨(R u65 Z1703 65),Z5433,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2530 u53 53),Z6358,(R Z2530 u53 53),(R Z2530 u53 53)⟩,⟨Z3619,Z7266,Z3619,Z3619⟩⟩,⟨⟨Z919,(R Z5133 u84 84),Z919,Z919⟩,⟨(R (R Z1869 u68 68) u116 116),Z5550,(R (R Z1869 u68 68) u116 116),(R (R Z1869 u68 68) u116 116)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6894,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨Z3800,Z7437,Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z159 4) 12),(R Z4427 u102 102),(R Z7594 u28 28),(R u12 (R u4 Z159 4) 12)⟩,⟨(R u121 Z1274 121),(R Z5260 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,Z5697,Z2245,Z2245⟩,⟨(R u62 Z3181 62),Z7054,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z4952,(R Z7748 u28 28),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨Z1566,(R (R Z5362 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u126 Z2393 126),Z5842,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3456,Z7164,Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R Z5061 u84 84),(R Z7852 u116 116),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1746,(R Z5454 u102 102),Z1746,Z1746⟩,⟨Z2581,Z6506,Z2581,Z2581⟩,⟨Z3675,Z7286,Z3675,Z3675⟩⟩,⟨⟨Z977,(R (R Z5158 u84 84) u107 107),Z977,Z977⟩,⟨Z1939,Z5588,Z1939,Z1939⟩,⟨(R u120 Z2914 120),Z6919,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z3862,Z7463,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4591 u107 107),Z7636,(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1373,Z5296,Z1373,Z1373⟩,⟨(R u12 Z2261 12),(R Z5726 u102 102),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3257,Z7075,Z3257,Z3257⟩⟩,⟨⟨(R Z623 u15 15),Z4978,(R (R Z7766 u28 28) u116 116),(R Z623 u15 15)⟩,⟨(R Z1601 u87 87),(R (R (R Z5382 u26 26) u90 90) u107 107),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨(R u79 Z2437 79),Z6102,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3522,Z7204,Z3522,Z3522⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z5080 u26 26) u84 84) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1788 u3 3),Z5488,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2635,(R Z6594 u116 116),Z2635,Z2635⟩,⟨Z3722,Z7328,Z3722,Z3722⟩⟩,⟨⟨Z1079,(R Z5192 u84 84),Z1079,Z1079⟩,⟨Z2035,(R Z5618 u107 107),Z2035,Z2035⟩,⟨(R u121 Z2949 121),Z6940,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨Z3885,Z7490,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u7 Z343 7),(R Z4911 u84 84),(R Z7691 u28 28),(R u7 Z343 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5322 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,Z5767,Z2316,Z2316⟩,⟨Z3351,(R Z7105 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z657,(R (R Z5003 u102 102) u107 107),(R Z7806 u116 116),Z657⟩,⟨(R Z1654 u128 128),(R (R Z5406 u26 26) u90 90),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2484,(R Z6226 u116 116),Z2484,Z2484⟩,⟨Z3589,Z7231,Z3589,Z3589⟩⟩,⟨⟨(R u65 Z853 65),(R Z5110 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u4 Z1828 4),Z5524,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2670,Z6674,Z2670,Z2670⟩,⟨Z3759,Z7388,Z3759,Z3759⟩⟩,⟨⟨Z1116,Z5216,Z1116,Z1116⟩,⟨(R Z2131 u107 107),(R Z5653 u102 102),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6992 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨(R (R Z4191 u26 26) u90 90),(R (R Z7529 u28 28) u116 116),(R (R Z4191 u26 26) u90 90),(R (R Z4191 u26 26) u90 90)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4255 u26 26) u90 90),(R Z7544 u116 116),(R u1 Z6 1)⟩,⟨(R Z1128 u118 118),(R Z5224 u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2159,(R Z5658 u102 102),Z2159,Z2159⟩,⟨(R u57 Z3022 57),(R (R Z6999 u28 28) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4916 u84 84),Z7701,(R u1 Z398 1)⟩,⟨Z1447,(R (R (R Z5329 u26 26) u90 90) u102 102),Z1447,Z1447⟩,⟨Z2326,Z5774,Z2326,Z2326⟩,⟨Z3372,Z7124,Z3372,Z3372⟩⟩,⟨⟨(R Z676 u30 30),(R Z5010 u102 102),Z7814,(R Z676 u30 30)⟩,⟨Z1659,Z5418,Z1659,Z1659⟩,⟨Z2493,Z6306,Z2493,Z2493⟩,⟨Z3608,Z7242,Z3608,Z3608⟩⟩,⟨⟨Z877,(R Z5119 u84 84),Z877,Z877⟩,⟨(R u4 Z1836 4),Z5531,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2681,(R Z6702 u116 116),Z2681,Z2681⟩,⟨Z3773,Z7404,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4335 u107 107),Z7581,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1196,(R Z5247 u102 102),Z1196,Z1196⟩,⟨Z2198,Z5680,Z2198,Z2198⟩,⟨(R (R Z3093 u28 28) u64 64),Z7040,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4939 u26 26) u90 90),(R Z7734 u28 28),(R Z488 u76 76)⟩,⟨(R u126 Z1535 126),(R (R Z5347 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u62 Z2362 62),(R Z5806 u107 107),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3434,Z7152,Z3434,Z3434⟩⟩,⟨⟨Z699,Z5036,Z7833,Z699⟩,⟨Z1717,Z5438,Z1717,Z1717⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6378,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3645,Z7274,Z3645,Z3645⟩⟩,⟨⟨(R Z942 u3 3),(R (R Z5141 u84 84) u102 102),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z1893,(R Z5558 u107 107),Z1893,Z1893⟩,⟨(R u62 Z2792 62),(R Z6899 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3830,(R Z7446 u28 28),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4447,(R Z7603 u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1282 u90 90),Z5269,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R Z5710 u102 102),Z2250,Z2250⟩,⟨(R u126 Z3206 126),Z7061,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u12 Z553 12),Z4959,(R Z7753 u28 28),(R u12 Z553 12)⟩,⟨(R Z1579 u15 15),(R (R (R Z5367 u26 26) u90 90) u102 102),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨Z2404,Z5868,Z2404,Z2404⟩,⟨Z3472,Z7169,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z754 79),(R Z5067 u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1759 u102 102),(R Z5463 u102 102),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2596,(R Z6534 u28 28),Z2596,Z2596⟩,⟨Z3691,Z7294,Z3691,Z3691⟩⟩,⟨⟨(R Z992 u28 28),(R Z5166 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u7 Z1981 7),Z5593,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),Z6925,(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩,⟨Z3873,Z7470,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 Z310 7),Z4627,(R Z7648 u28 28),(R u7 Z310 7)⟩,⟨Z1379,Z5306,Z1379,Z1379⟩,⟨Z2285,(R Z5741 u102 102),Z2285,Z2285⟩,⟨Z3318,Z7084,Z3318,Z3318⟩⟩,⟨⟨Z631,Z4990,(R Z7780 u116 116),Z631⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5389 u26 26) u90 90) u107 107),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2458,Z6155,Z2458,Z2458⟩,⟨Z3534,Z7209,Z3534,Z3534⟩⟩,⟨⟨Z811,(R (R (R Z5087 u26 26) u84 84) u90 90),Z811,Z811⟩,⟨(R (R Z1815 u67 67) u107 107),Z5509,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2657,Z6615,Z2657,Z2657⟩,⟨Z3738,Z7347,Z3738,Z3738⟩⟩,⟨⟨(R Z1100 u30 30),(R (R Z5198 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u120 Z2073 120),Z5626,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z2956 121),(R Z6961 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4079 u102 102),(R Z7499 u116 116),(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4271 u26 26) u90 90) u102 102),(R Z7550 u116 116),(R u1 Z17 1)⟩,⟨(R u7 Z1139 7),Z5229,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2164,Z5664,Z2164,Z2164⟩,⟨(R u57 Z3032 57),Z7012,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4923,Z7713,(R u65 Z421 65)⟩,⟨(R Z1471 u30 30),(R (R Z5333 u26 26) u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,Z5788,Z2339,Z2339⟩,⟨Z3378,(R Z7129 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z683,Z5015,Z7820,Z683⟩,⟨(R u65 Z1689 65),(R Z5422 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),Z6318,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3612,(R Z7248 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5125 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1845,(R Z5540 u102 102),Z1845,Z1845⟩,⟨(R Z2692 u56 56),Z6887,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3780,Z7412,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4375,(R Z7586 u116 116),(R u65 Z66 65)⟩,⟨(R Z1207 u56 56),Z5251,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2210,Z5686,Z2210,Z2210⟩,⟨(R (R Z3118 u116 116) u128 128),Z7045,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z7738 u28 28),(R (R Z492 u76 76) u90 90)⟩,⟨(R u126 Z1546 126),(R (R Z5353 u26 26) u90 90),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2368 62),Z5817,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3443,(R Z7156 u116 116),Z3443,Z3443⟩⟩,⟨⟨Z703,Z5042,Z7837,Z703⟩,⟨Z1726,(R Z5445 u107 107),Z1726,Z1726⟩,⟨Z2560,(R Z6410 u28 28),Z2560,Z2560⟩,⟨Z3656,Z7278,Z3656,Z3656⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5147 u84 84) u102 102),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1925,Z5570,Z1925,Z1925⟩,⟨(R (R Z2848 u53 53) u56 56),Z6908,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,⟨Z3839,(R Z7450 u28 28),Z3839,Z3839⟩⟩⟩,⟨⟨⟨Z268,(R Z4523 u102 102),(R Z7616 u116 116),Z268⟩,⟨(R Z1363 u28 28),(R Z5278 u107 107),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2254,(R Z5716 u102 102),Z2254,Z2254⟩,⟨Z3231,Z7065,Z3231,Z3231⟩⟩,⟨⟨(R u12 (R u4 Z561 4) 12),Z4966,(R Z7758 u28 28),(R u12 (R u4 Z561 4) 12)⟩,⟨(R u79 Z1585 79),(R (R (R Z5373 u26 26) u90 90) u107 107),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨Z2413,Z6047,Z2413,Z2413⟩,⟨Z3501,Z7184,Z3501,Z3501⟩⟩,⟨⟨Z772,(R (R (R Z5073 u26 26) u84 84) u90 90),Z772,Z772⟩,⟨(R Z1763 u102 102),Z5468,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6559 u28 28),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3710,Z7300,Z3710,Z3710⟩⟩,⟨⟨(R Z1049 u53 53),(R Z5176 u84 84),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1990 7),(R Z5601 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z6931,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z3877,Z7480,Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4671,Z7667,(R u7 Z336 7)⟩,⟨Z1389,(R (R Z5315 u26 26) u90 90),Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z5754 u107 107),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3325,Z7090,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z641 79),Z4994,Z7791,(R u79 Z641 79)⟩,⟨Z1637,(R (R Z5395 u26 26) u90 90),Z1637,Z1637⟩,⟨(R Z2475 u64 64),Z6190,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3548,Z7216,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5093 u84 84) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1819,Z5514,Z1819,Z1819⟩,⟨(R Z2661 u116 116),Z6630,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3750,Z7363,Z3750,Z3750⟩⟩,⟨⟨Z1104,(R (R Z5202 u26 26) u90 90),Z1104,Z1104⟩,⟨(R u57 Z2089 57),Z5633,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2963 121),Z6973,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4099,Z7518,Z4099,Z4099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4287 u26 26) u90 90),Z7561,(R u65 Z23 65)⟩,⟨(R u7 Z1146 7),(R Z5236 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,Z5670,Z2177,Z2177⟩,⟨(R u121 Z3046 121),Z7021,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4928 u107 107),Z7719,(R u65 Z428 65)⟩,⟨Z1487,(R (R Z5339 u26 26) u90 90),Z1487,Z1487⟩,⟨(R Z2346 u125 125),(R Z5794 u107 107),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3385,(R Z7134 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z687,(R Z5022 u107 107),Z7824,Z687⟩,⟨(R u65 Z1698 65),Z5426,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2507,Z6338,Z2507,Z2507⟩,⟨Z3616,(R Z7254 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5129 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z1865 u116 116),Z5545,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2764 117),(R Z6891 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩,⟨Z3789,(R Z7421 u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4391,(R Z7591 u28 28),(R u65 Z70 65)⟩,⟨(R u57 Z1248 57),Z5257,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2242,Z5692,Z2242,Z2242⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7049,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z509,(R (R Z4947 u26 26) u90 90),(R Z7743 u28 28),Z509⟩,⟨Z1557,(R (R Z5357 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u126 Z2384 126),Z5837,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3451,Z7160,Z3451,Z3451⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7846 u116 116),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1736,Z5449,Z1736,Z1736⟩,⟨Z2570,Z6466,Z2570,Z2570⟩,⟨Z3665,Z7282,Z3665,Z3665⟩⟩,⟨⟨(R u4 Z973 4),(R Z5152 u84 84),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1933,Z5580,Z1933,Z1933⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6914,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,⟨Z3859,Z7457,Z3859,Z3859⟩⟩⟩,⟨⟨⟨Z290,Z4559,(R Z7628 u116 116),Z290⟩,⟨Z1369,Z5286,Z1369,Z1369⟩,⟨(R u12 Z2258 12),(R (R Z5723 u102 102) u107 107),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨(R Z3235 u64 64),(R Z7072 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z609,Z4972,(R Z7763 u28 28),Z609⟩,⟨Z1592,(R (R Z5377 u26 26) u90 90),Z1592,Z1592⟩,⟨(R Z2425 u15 15),Z6074,(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3515,Z7198,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z777 12),(R (R (R (R Z5077 u26 26) u84 84) u90 90) u102 102),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1770,(R Z5476 u107 107),Z1770,Z1770⟩,⟨Z2620,Z6578,Z2620,Z2620⟩,⟨Z3716,Z7320,Z3716,Z3716⟩⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z5182 u84 84),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u7 Z1996 7),Z5615,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z6937,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z3881,Z7485,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u4 Z340 4) 7),(R Z4908 u84 84),Z7678,(R u7 (R u4 Z340 4) 7)⟩,⟨Z1393,(R (R Z5319 u26 26) u90 90),Z1393,Z1393⟩,⟨Z2299,(R Z5760 u107 107),Z2299,Z2299⟩,⟨Z3337,Z7096,Z3337,Z3337⟩⟩,⟨⟨Z653,Z5000,(R Z7801 u116 116),Z653⟩,⟨Z1644,(R (R Z5401 u26 26) u90 90),Z1644,Z1644⟩,⟨(R Z2480 u64 64),Z6214,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3575,Z7223,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5106 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5521 u102 102),Z1824,Z1824⟩,⟨Z2665,Z6650,Z2665,Z2665⟩,⟨Z3756,Z7377,Z3756,Z3756⟩⟩,⟨⟨Z1110,Z5209,Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z5642,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6979,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R Z4163 u84 84),(R Z7524 u28 28),(R Z4163 u84 84),(R Z4163 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4311 u26 26) u90 90),(R Z7568 u28 28),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1183,Z5241,Z1183,Z1183⟩,⟨Z2186,(R Z5674 u107 107),Z2186,Z2186⟩,⟨(R u121 Z3059 121),Z7035,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u12 Z453 12),Z4935,(R Z7728 u116 116),(R u12 Z453 12)⟩,⟨(R Z1497 u125 125),(R (R (R Z5343 u26 26) u90 90) u107 107),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u62 Z2354 62),(R Z5800 u107 107),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3424,(R Z7143 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z692,Z5029,Z7829,Z692⟩,⟨(R u65 Z1704 65),(R Z5434 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2535 121),(R Z6362 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,Z7267,Z3620,Z3620⟩⟩,⟨⟨Z926,(R Z5136 u84 84),Z926,Z926⟩,⟨(R (R Z1870 u68 68) u116 116),(R Z5551 u107 107),(R (R Z1870 u68 68) u116 116),(R (R Z1870 u68 68) u116 116)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z6895,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨Z3821,Z7440,Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u12 (R u4 Z161 4) 12),Z4431,(R (R Z7595 u28 28) u116 116),(R u12 (R u4 Z161 4) 12)⟩,⟨(R u121 Z1276 121),(R Z5261 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2246 12),Z5700,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨(R u62 Z3182 62),Z7055,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u12 Z547 12),Z4953,(R Z7749 u28 28),(R u12 Z547 12)⟩,⟨Z1568,(R (R (R Z5363 u26 26) u90 90) u102 102),Z1568,Z1568⟩,⟨(R Z2396 u102 102),Z5846,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3458,(R Z7165 u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R (R Z5062 u84 84) u102 102),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1752,(R (R Z5455 u102 102) u107 107),Z1752,Z1752⟩,⟨Z2582,Z6510,Z2582,Z2582⟩,⟨Z3677,(R Z7288 u116 116),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5159 u84 84) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1945,(R Z5589 u107 107),Z1945,Z1945⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),Z6920,(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩,⟨Z3863,Z7465,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R Z4595 u107 107),Z7639,(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1375,Z5297,Z1375,Z1375⟩,⟨(R u12 Z2262 12),(R Z5732 u102 102),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7076,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z625 u15 15),Z4979,(R (R Z7768 u28 28) u116 116),(R Z625 u15 15)⟩,⟨Z1606,(R (R (R Z5383 u26 26) u90 90) u107 107),Z1606,Z1606⟩,⟨(R u79 Z2443 79),Z6111,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3524,(R Z7205 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z788 79),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1790 u3 3),Z5493,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2637,Z6602,Z2637,Z2637⟩,⟨Z3724,Z7336,Z3724,Z3724⟩⟩,⟨⟨Z1082,(R (R Z5193 u26 26) u90 90),Z1082,Z1082⟩,⟨Z2041,(R Z5619 u107 107),Z2041,Z2041⟩,⟨(R u121 Z2951 121),Z6942,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z3886,(R Z7491 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z4912 u84 84) u107 107),(R Z7692 u28 28),(R u7 Z344 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5325 u26 26) u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2318,Z5768,Z2318,Z2318⟩,⟨Z3352,Z7114,Z3352,Z3352⟩⟩,⟨⟨Z663,(R Z5004 u102 102),Z7808,Z663⟩,⟨(R Z1655 u128 128),(R (R Z5407 u26 26) u90 90),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2485,Z6238,Z2485,Z2485⟩,⟨Z3591,Z7232,Z3591,Z3591⟩⟩,⟨⟨(R u65 Z854 65),(R Z5113 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1830,Z5525,Z1830,Z1830⟩,⟨Z2674,Z6686,Z2674,Z2674⟩,⟨Z3760,(R Z7390 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R Z1124 u118 118),Z5220,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2136,(R (R Z5654 u102 102) u107 107),Z2136,Z2136⟩,⟨Z3018,(R Z6993 u28 28),Z3018,Z3018⟩,⟨Z4195,(R Z7530 u28 28),Z4195,Z4195⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4259 u26 26) u90 90),Z7546,(R u1 Z7 1)⟩,⟨(R u7 Z1132 7),(R Z5226 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2160,(R Z5661 u102 102),Z2160,Z2160⟩,⟨(R u57 Z3029 57),Z7002,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4919 u84 84),(R Z7703 u116 116),(R u1 Z404 1)⟩,⟨Z1461,(R (R Z5330 u26 26) u90 90),Z1461,Z1461⟩,⟨Z2330,Z5777,Z2330,Z2330⟩,⟨Z3373,Z7125,Z3373,Z3373⟩⟩,⟨⟨(R Z677 u30 30),(R Z5012 u107 107),(R Z7815 u116 116),(R Z677 u30 30)⟩,⟨(R u1 Z1663 1),Z5419,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R Z6310 u28 28),Z2495,Z2495⟩,⟨Z3609,Z7243,Z3609,Z3609⟩⟩,⟨⟨Z883,(R Z5120 u84 84),Z883,Z883⟩,⟨(R u4 Z1837 4),(R (R Z5533 u102 102) u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2682,Z6884,Z2682,Z2682⟩,⟨Z3775,Z7407,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4343,Z7583,(R u1 Z41 1)⟩,⟨Z1199,Z5248,Z1199,Z1199⟩,⟨Z2200,Z5681,Z2200,Z2200⟩,⟨(R (R Z3094 u28 28) u64 64),Z7042,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4940 u26 26) u90 90),(R Z7735 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R u126 Z1536 126),(R (R Z5350 u26 26) u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u62 Z2364 62),(R Z5809 u107 107),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3437,Z7153,Z3437,Z3437⟩⟩,⟨⟨Z700,Z5037,Z7834,Z700⟩,⟨Z1718,Z5441,Z1718,Z1718⟩,⟨(R u121 Z2548 121),Z6390,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3647,Z7275,Z3647,Z3647⟩⟩,⟨⟨Z958,(R (R Z5142 u84 84) u102 102),Z958,Z958⟩,⟨(R Z1894 u53 53),Z5560,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩,⟨Z3833,(R Z7447 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4467,Z7612,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1341,Z5270,Z1341,Z1341⟩,⟨(R u12 Z2251 12),(R Z5711 u102 102),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨(R u126 Z3209 126),Z7062,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 (R u4 Z555 4) 12),Z4960,(R Z7754 u28 28),(R u12 (R u4 Z555 4) 12)⟩,⟨Z1580,(R (R (R Z5368 u26 26) u90 90) u102 102),Z1580,Z1580⟩,⟨Z2407,Z6030,Z2407,Z2407⟩,⟨Z3473,(R Z7170 u116 116),Z3473,Z3473⟩⟩,⟨⟨Z758,(R Z5068 u84 84),Z758,Z758⟩,⟨(R Z1760 u102 102),(R Z5464 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z6543 u28 28),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3696,(R Z7297 u28 28),Z3696,Z3696⟩⟩,⟨⟨Z1023,(R Z5167 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1984 7),Z5597,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2938 57),Z6926,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z3874,(R Z7472 u116 116),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4647,Z7653,(R u7 Z316 7)⟩,⟨Z1381,Z5312,Z1381,Z1381⟩,⟨(R Z2289 u107 107),(R Z5742 u102 102),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3319,(R Z7085 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z632,(R Z4991 u102 102),Z7781,Z632⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5390 u26 26) u90 90),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2461,(R Z6162 u116 116),Z2461,Z2461⟩,⟨Z3545,Z7211,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z5088 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z5511,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨Z2658,Z6618,Z2658,Z2658⟩,⟨Z3739,Z7349,Z3739,Z3739⟩⟩,⟨⟨(R Z1101 u30 30),(R (R (R Z5199 u26 26) u90 90) u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5627,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R u121 Z2957 121),Z6964,(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4083,Z7508,Z4083,Z4083⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4275 u26 26) u90 90),Z7551,(R (R u1 Z18 1) u3 3)⟩,⟨(R u7 Z1141 7),Z5230,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2166,Z5665,Z2166,Z2166⟩,⟨(R u57 Z3033 57),Z7016,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4925,Z7714,(R u65 Z422 65)⟩,⟨(R Z1472 u30 30),(R (R Z5334 u26 26) u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2342 u125 125),(R Z5789 u107 107),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3380,(R Z7130 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z684,Z5019,(R Z7821 u116 116),Z684⟩,⟨(R u65 Z1692 65),Z5423,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),Z6326,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3613,(R Z7249 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5126 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1846,(R Z5541 u102 102),Z1846,Z1846⟩,⟨(R u117 Z2757 117),Z6888,(R u117 Z2757 117),(R u117 Z2757 117)⟩,⟨Z3782,(R Z7413 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4379 u102 102),(R Z7588 u28 28),(R u65 Z67 65)⟩,⟨(R u120 Z1223 120),Z5252,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2212,Z5687,Z2212,Z2212⟩,⟨(R (R Z3119 u116 116) u128 128),Z7046,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨Z493,(R (R Z4944 u26 26) u90 90),(R (R Z7739 u28 28) u116 116),Z493⟩,⟨(R Z1547 u90 90),(R (R (R Z5354 u26 26) u90 90) u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2370,Z5821,Z2370,Z2370⟩,⟨Z3445,Z7157,Z3445,Z3445⟩⟩,⟨⟨Z704,Z5049,Z7839,Z704⟩,⟨Z1729,Z5446,Z1729,Z1729⟩,⟨Z2561,(R Z6411 u28 28),Z2561,Z2561⟩,⟨Z3658,Z7279,Z3658,Z3658⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z5148 u84 84) u107 107),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1928,Z5571,Z1928,Z1928⟩,⟨(R (R Z2849 u53 53) u56 56),Z6910,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,⟨Z3840,(R (R Z7451 u28 28) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨Z269,(R Z4527 u102 102),Z7623,Z269⟩,⟨(R Z1364 u28 28),(R Z5279 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u12 Z2255 12),(R (R Z5718 u102 102) u107 107),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨(R Z3232 u64 64),(R Z7066 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u12 (R u4 Z564 4) 12),Z4967,(R Z7759 u28 28),(R u12 (R u4 Z564 4) 12)⟩,⟨Z1586,(R (R Z5374 u26 26) u90 90),Z1586,Z1586⟩,⟨Z2415,Z6051,Z2415,Z2415⟩,⟨Z3505,(R Z7192 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z773,(R (R (R Z5074 u26 26) u84 84) u90 90),Z773,Z773⟩,⟨(R Z1764 u102 102),Z5472,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2613,(R (R Z6562 u28 28) u116 116),Z2613,Z2613⟩,⟨Z3712,Z7302,Z3712,Z3712⟩⟩,⟨⟨(R u117 Z1056 117),(R Z5177 u84 84),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1992 7),(R Z5606 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2942 57),Z6932,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨Z3878,(R Z7481 u116 116),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4691,Z7668,(R u7 Z337 7)⟩,⟨Z1390,(R (R (R Z5316 u26 26) u90 90) u102 102),Z1390,Z1390⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z5755 u107 107),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3326,Z7091,Z3326,Z3326⟩⟩,⟨⟨Z644,Z4995,(R Z7792 u116 116),Z644⟩,⟨Z1638,(R (R Z5396 u26 26) u90 90),Z1638,Z1638⟩,⟨(R Z2477 u64 64),(R Z6194 u28 28),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3550,(R Z7217 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z5097 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1820,Z5515,Z1820,Z1820⟩,⟨(R Z2662 u116 116),Z6634,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3752,(R Z7368 u116 116),Z3752,Z3752⟩⟩,⟨⟨Z1105,(R (R Z5203 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u57 Z2095 57),Z5636,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u121 Z2964 121) u125 125),Z6975,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R (R (R Z4127 u26 26) u84 84) u90 90),(R Z7520 u116 116),(R (R (R Z4127 u26 26) u84 84) u90 90),(R (R (R Z4127 u26 26) u84 84) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4291 u26 26) u90 90),Z7563,(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z5238 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2180,Z5671,Z2180,Z2180⟩,⟨(R u121 Z3048 121),Z7023,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4929,Z7722,(R u65 Z430 65)⟩,⟨Z1490,(R (R Z5340 u26 26) u90 90),Z1490,Z1490⟩,⟨(R Z2347 u125 125),(R Z5795 u107 107),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3386,(R (R Z7135 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z689,(R Z5023 u107 107),(R Z7825 u116 116),Z689⟩,⟨(R u65 Z1700 65),Z5429,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2509 57),(R Z6342 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3617,(R (R Z7255 u28 28) u116 116),Z3617,Z3617⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5131 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z1867 u68 68) u116 116),Z5546,(R (R Z1867 u68 68) u116 116),(R (R Z1867 u68 68) u116 116)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6892,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨Z3795,Z7427,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4399,(R Z7592 u28 28),(R u65 Z71 65)⟩,⟨(R u57 Z1253 57),(R Z5258 u102 102),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2243,Z5693,Z2243,Z2243⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7050,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R (R Z4950 u26 26) u90 90),(R Z7744 u28 28),(R (R Z519 u3 3) u15 15)⟩,⟨Z1560,(R (R Z5358 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u126 Z2386 126),Z5838,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3452,(R Z7161 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5058 u84 84),(R Z7849 u116 116),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1740,Z5452,Z1740,Z1740⟩,⟨Z2572,Z6498,Z2572,Z2572⟩,⟨Z3668,Z7283,Z3668,Z3668⟩⟩,⟨⟨Z974,(R Z5155 u84 84),Z974,Z974⟩,⟨Z1936,Z5586,Z1936,Z1936⟩,⟨(R u120 Z2856 120),Z6916,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3860,(R Z7459 u116 116),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z4567,(R Z7630 u116 116),(R (R Z294 u69 69) u72 72)⟩,⟨Z1370,Z5292,Z1370,Z1370⟩,⟨Z2259,(R (R Z5724 u102 102) u107 107),Z2259,Z2259⟩,⟨Z3255,Z7073,Z3255,Z3255⟩⟩,⟨⟨(R Z620 u15 15),Z4973,(R (R Z7764 u28 28) u116 116),(R Z620 u15 15)⟩,⟨(R u79 Z1595 79),(R (R Z5380 u26 26) u90 90),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2430,Z6081,Z2430,Z2430⟩,⟨Z3517,(R Z7200 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z778,(R (R (R Z5078 u26 26) u84 84) u90 90),Z778,Z778⟩,⟨Z1773,(R Z5480 u107 107),Z1773,Z1773⟩,⟨Z2623,Z6586,Z2623,Z2623⟩,⟨Z3718,(R Z7322 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z1076,(R Z5185 u84 84),Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z5616,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2947 57),Z6938,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z3882,(R Z7486 u116 116),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u7 (R u4 Z341 4) 7),(R Z4909 u84 84),(R Z7683 u116 116),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1427,(R (R Z5320 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2302,Z5761,Z2302,Z2302⟩,⟨Z3339,(R Z7097 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z654,Z5001,Z7802,Z654⟩,⟨Z1646,(R (R Z5402 u26 26) u90 90),Z1646,Z1646⟩,⟨Z2481,Z6218,Z2481,Z2481⟩,⟨Z3577,Z7224,Z3577,Z3577⟩⟩,⟨⟨(R u65 Z849 65),(R Z5107 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u4 Z1825 4),Z5522,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z6654,Z2668,Z2668⟩,⟨Z3757,Z7378,Z3757,Z3757⟩⟩,⟨⟨Z1113,Z5210,Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z5646,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6988,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4167 u84 84),(R Z7526 u28 28),(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4315,Z7571,(R u4 (R u1 Z36 1) 4)⟩,⟨Z1184,Z5242,Z1184,Z1184⟩,⟨Z2187,(R Z5675 u107 107),Z2187,Z2187⟩,⟨(R Z3069 u107 107),Z7037,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z473,Z4936,Z7729,Z473⟩,⟨(R Z1498 u125 125),(R (R Z5344 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u62 Z2356 62),(R Z5801 u107 107),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3425,Z7147,Z3425,Z3425⟩⟩,⟨⟨Z693,Z5030,(R Z7830 u116 116),Z693⟩,⟨Z1706,Z5435,Z1706,Z1706⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6366,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3633,Z7268,Z3633,Z3633⟩⟩,⟨⟨Z932,(R Z5137 u84 84),Z932,Z932⟩,⟨Z1871,(R Z5552 u107 107),Z1871,Z1871⟩,⟨(R (R u117 Z2771 117) u125 125),Z6896,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,⟨Z3823,(R Z7442 u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4435 u107 107),(R Z7596 u28 28),(R u4 (R Z164 u3 3) 4)⟩,⟨(R u121 Z1277 121),(R Z5266 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2247,Z5701,Z2247,Z2247⟩,⟨(R u62 Z3191 62),Z7057,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 (R u4 Z548 4) 12),Z4954,(R Z7750 u28 28),(R u12 (R u4 Z548 4) 12)⟩,⟨Z1571,(R (R (R (R Z5364 u26 26) u90 90) u102 102) u107 107),Z1571,Z1571⟩,⟨Z2401,Z5852,Z2401,Z2401⟩,⟨Z3469,Z7166,Z3469,Z3469⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z5063 u84 84),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1753,(R Z5458 u102 102),Z1753,Z1753⟩,⟨Z2584,Z6518,Z2584,Z2584⟩,⟨Z3679,Z7289,Z3679,Z3679⟩⟩,⟨⟨(R u4 Z982 4),(R (R Z5160 u84 84) u107 107),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1948,Z5590,Z1948,Z1948⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R Z6922 u28 28),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩,⟨Z3864,(R Z7466 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R Z4599 u107 107),(R Z7643 u28 28),(R (R Z298 u69 69) u102 102)⟩,⟨Z1376,Z5301,Z1376,Z1376⟩,⟨Z2279,(R Z5733 u102 102),Z2279,Z2279⟩,⟨(R (R Z3259 u125 125) u128 128),Z7077,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u79 Z626 79),(R Z4982 u107 107),Z7776,(R u79 Z626 79)⟩,⟨Z1614,(R (R (R Z5384 u26 26) u90 90) u107 107),Z1614,Z1614⟩,⟨(R (R Z2448 u103 103) u107 107),Z6114,(R (R Z2448 u103 103) u107 107),(R (R Z2448 u103 103) u107 107)⟩,⟨Z3525,Z7206,Z3525,Z3525⟩⟩,⟨⟨(R u79 Z794 79),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1794,Z5498,Z1794,Z1794⟩,⟨Z2651,Z6606,Z2651,Z2651⟩,⟨Z3733,Z7339,Z3733,Z3733⟩⟩,⟨⟨Z1088,(R (R Z5195 u26 26) u90 90),Z1088,Z1088⟩,⟨Z2052,(R Z5623 u107 107),Z2052,Z2052⟩,⟨(R u121 Z2952 121),(R Z6949 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4059 u26 26) u90 90),Z7494,(R (R Z4059 u26 26) u90 90),(R (R Z4059 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨Z387,(R Z4913 u84 84),(R Z7693 u28 28),Z387⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5326 u26 26) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2319,Z5769,Z2319,Z2319⟩,⟨Z3353,Z7120,Z3353,Z3353⟩⟩,⟨⟨Z667,(R Z5005 u102 102),Z7809,Z667⟩,⟨(R Z1656 u128 128),(R (R Z5410 u26 26) u90 90),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2487,Z6250,Z2487,Z2487⟩,⟨Z3593,Z7233,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z856 65),(R Z5114 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u4 Z1831 4),Z5526,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,Z6690,Z2675,Z2675⟩,⟨Z3762,(R Z7393 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R Z1125 u118 118),Z5221,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2145,(R Z5655 u102 102),Z2145,Z2145⟩,⟨(R u57 Z3019 57),(R Z6994 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4207,Z7532,Z4207,Z4207⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34553 ok34553)
