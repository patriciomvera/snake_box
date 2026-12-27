import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29062 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8486367059599694495788) (lf 155653) (lf 155653)) (node (lf 7046832167) (lf 1130507970141470742) (lf 7046832167) (lf 7046832167)) (node (lf 58829979639883) (lf 118757188632596) (lf 58829979639883) (lf 58829979639883)) (lf 2023669)) (node (node (lf 3288473613) (lf 136354475212896) (lf 3288473613) (lf 3288473613)) (node (lf 11879702699) (lf 1130531060825522212) (lf 11879702699) (lf 11879702699)) (node (lf 6375923735) (lf 855785095276511268) (lf 6375923735) (lf 6375923735)) (lf 3227907)) (node (node (lf 1269787) (lf 116561118134336) (lf 1269787) (lf 1269787)) (node (lf 34638576115739) (lf 1130525565414785092) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401323098144) (lf 14899675230) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3227975)) (node (node (lf 14966579351) (lf 1130496974085505032) (lf 14966579351) (lf 14966579351)) (node (lf 13624729795) (lf 96766150443016) (lf 13624729795) (lf 13624729795)) (lf 9076870068535266164902) (lf 100066027552796))) (node (node (node (lf 1409359877) (lf 128654404042796) (lf 1409359877) (lf 1409359877)) (node (lf 10994736881380318601250) (lf 1130494776270176282) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13557596300) (lf 7969786155846221561878) (lf 13557596300) (lf 13557596300)) (lf 2007157)) (node (node (lf 10403094675) (lf 8265006136212335362102) (lf 10403094675) (lf 10403094675)) (node (lf 12953460909) (lf 1130500274902138922) (lf 12953460909) (lf 12953460909)) (node (lf 123709622493385) (lf 828759099599880230) (lf 123709622493385) (lf 123709622493385)) (lf 3211535)) (node (node (lf 120409073901723) (lf 123158724870216) (lf 120409073901723) (lf 120409073901723)) (node (lf 12685107357) (lf 16846094424) (lf 12685107357) (lf 12685107357)) (node (lf 15504007363) (lf 8560289153779092930622) (lf 15504007363) (lf 15504007363)) (lf 3277151)) (node (node (lf 15100813469) (lf 1130484879725854732) (lf 15100813469) (lf 15100813469)) (node (lf 13490495621) (lf 8191327221019652587528) (lf 13490495621) (lf 13490495621)) (lf 15638257865) (lf 100066027552796))) (node (node (node (lf 1122313) (lf 125356808634426) (lf 1122313) (lf 1122313)) (node (lf 26941055131685) (lf 1130496975696117792) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040845519) (lf 828752501724708890) (lf 16040845519) (lf 16040845519)) (lf 16577781943)) (node (node (lf 1237015) (lf 9150593966940080570422) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 16845766704) (lf 30239992635415) (lf 30239992635415)) (node (lf 104576584825608357357961242) (lf 8191327237512327004198) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178785)) (node (node (lf 10478164980977407000588) (lf 8412724223781565628506) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309487) (lf 6051162634893771505672) (lf 105015911309487) (lf 105015911309487)) (lf 125909316706469) (lf 3391851)) (node (node (lf 11476983971) (lf 1130525561656688652) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 6125057699778824273932) (lf 127007486189767) (lf 127007486189767)) (lf 109412288176133265261412394) (lf 8486484144393913319452))) (node (node (node (lf 11610988677) (lf 136352864600136) (lf 11610988677) (lf 11610988677)) (node (lf 846773498580123812) (lf 1130494776941264932) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 102762974726248130400632900) (lf 855785095008075808) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1007707)) (node (node (lf 10805747849) (lf 8634031091878768312378) (lf 10805747849) (lf 10805747849)) (node (lf 105015642742935) (lf 134705745166440) (lf 105015642742935) (lf 105015642742935)) (node (lf 12839366271999406669852) (lf 8191327243009885143088) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3359031)) (node (node (lf 4228128799) (lf 136354877866086) (lf 4228128799) (lf 4228128799)) (node (lf 106115691323553) (lf 6125039683181291503624) (lf 106115691323553) (lf 106115691323553)) (lf 128108608643239) (lf 3539321)) (node (node (lf 125355869642884) (lf 1130514567077117972) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502125765) (lf 84672327663636) (lf 119310502125765) (lf 119310502125765)) (lf 16040943791) (lf 116559775957036)))) (node (node (node (node (lf 548883) (lf 8412670155297269645356) (lf 548883) (lf 548883)) (node (lf 7046733833) (lf 1130514567211335702) (lf 7046733833) (lf 7046733833)) (node (lf 1486246157188972619) (lf 6051225692985136201750) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 2007219)) (node (node (lf 9731940489) (lf 1867876) (lf 9731940489) (lf 9731940489)) (node (lf 11745452199) (lf 134702523793446) (lf 11745452199) (lf 11745452199)) (node (lf 12618104419557378146326) (lf 1044936279626416164) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 3449251)) (node (node (lf 10404224882845128286226) (lf 123158187999296) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11585104749883086422042) (lf 1103500669249847366) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101313184) (lf 1071975470918910040) (lf 15101313184) (lf 15101313184)) (lf 3391829)) (node (node (lf 53330676293661) (lf 1130507969201946632) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235375299) (lf 12349145096) (lf 15235375299) (lf 15235375299)) (lf 7047274597) (lf 116558702215196))) (node (node (node (lf 2483134469) (lf 116560447045686) (lf 2483134469) (lf 2483134469)) (node (lf 102815948431523) (lf 1130507970409906202) (lf 102815948431523) (lf 102815948431523)) (node (lf 1695823) (lf 999900282413105174) (lf 1695823) (lf 1695823)) (lf 2040053)) (node (node (lf 14161207443) (lf 7822320307239519846454) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 1130512369530224682) (lf 1466419) (lf 1466419)) (node (lf 14564368585) (lf 12349390886) (lf 14564368585) (lf 14564368585)) (lf 3162391)) (node (node (lf 981886983952629915) (lf 136352864600136) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 864795044787617948) (lf 16846225512) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8634112179769926238370) (lf 122058944790596) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3490145)) (node (node (lf 15100813457) (lf 1103472078054785036) (lf 15100813457) (lf 15100813457)) (node (lf 14295801989) (lf 6124985642184786214924) (lf 14295801989) (lf 14295801989)) (lf 16712016073) (lf 8043645193033766928412))) (node (node (node (lf 13490004101) (lf 109964048269376) (lf 13490004101) (lf 13490004101)) (node (lf 11068532859376786292748) (lf 1130507970812559392) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6107603027) (lf 7969786158045244817434) (lf 6107603027) (lf 6107603027)) (lf 1693419988264583272)) (node (node (lf 12282224791) (lf 126456051843126) (lf 12282224791) (lf 12282224791)) (node (lf 11437512784544503578662) (lf 1130531061630828592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610245001371) (lf 8781505956480817807402) (lf 122610245001371) (lf 122610245001371)) (lf 3227943)) (node (node (lf 88521223348365) (lf 8634112174264247173210) (lf 88521223348365) (lf 88521223348365)) (node (lf 864796144299262110) (lf 6051198663690790535176) (lf 864796144299262110) (lf 864796144299262110)) (lf 1099004218327990436) (lf 3285391)) (node (node (lf 15235113123) (lf 1130491477332590612) (lf 15235113123) (lf 15235113123)) (node (lf 126457663258823) (lf 91268860657676) (lf 126457663258823) (lf 126457663258823)) (lf 1126030764498763946) (lf 8486511165991677591580))) (node (node (node (lf 647215) (lf 125358553464916) (lf 647215) (lf 647215)) (node (lf 846773498580074636) (lf 134702523777060) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 117112149942421) (lf 107762877497376) (lf 117112149942421) (lf 117112149942421)) (lf 2056379)) (node (node (lf 14563844233) (lf 123157785346106) (lf 14563844233) (lf 14563844233)) (node (lf 7010591510958326464662) (lf 1130512370872401982) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123710025195727) (lf 972881985465417790) (lf 123710025195727) (lf 123710025195727)) (lf 3244351)) (node (node (lf 6375596059) (lf 2056309) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305118384) (lf 828752500516749320) (lf 869299194305118384) (lf 869299194305118384)) (lf 135805324288199) (lf 3391869)) (node (node (lf 10847144912193109418018) (lf 1130525562193559572) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128106595147913) (lf 87970862596116) (lf 128106595147913) (lf 128106595147913)) (lf 1076488969238724782) (lf 126455380754476)))) (node (node (node (node (lf 1335429) (lf 119858310889516) (lf 1335429) (lf 1335429)) (node (lf 1333122667527847944) (lf 1130522263792844822) (lf 1333122667527847944) (lf 1333122667527847944)) (node (lf 15772278987) (lf 7010483406417541988374) (lf 15772278987) (lf 15772278987)) (lf 2023603)) (node (node (lf 11879456905) (lf 2031736) (lf 11879456905) (lf 11879456905)) (node (lf 16040452263) (lf 1130512369261789222) (lf 16040452263) (lf 16040452263)) (node (lf 8120901717) (lf 8560181053094384680996) (lf 8120901717) (lf 8120901717)) (lf 3227913)) (node (node (lf 10404369013426501148690) (lf 128655746220096) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 105015911211163) (lf 1130534361642156102) (lf 105015911211163) (lf 105015911211163)) (node (lf 6913040483) (lf 8191237178713918963774) (lf 6913040483) (lf 6913040483)) (lf 3359063)) (node (node (lf 10805829789) (lf 16442785800) (lf 10805829789) (lf 10805829789)) (node (lf 55531042054213) (lf 104462731952136) (lf 55531042054213) (lf 55531042054213)) (lf 66527500738633) (lf 126454307012636))) (node (node (node (lf 11074084997) (lf 126456051843126) (lf 11074084997) (lf 11074084997)) (node (lf 129205167055019) (lf 16845586458) (lf 129205167055019) (lf 129205167055019)) (node (lf 6375989319) (lf 107762206408726) (lf 6375989319) (lf 6375989319)) (lf 8121147495)) (node (node (lf 10537312403) (lf 8265096208204882935862) (lf 10537312403) (lf 10537312403)) (node (lf 12282388643) (lf 1103500667370799146) (lf 12282388643) (lf 12282388643)) (node (lf 16711950553) (lf 1071957877524906022) (lf 16711950553) (lf 16711950553)) (lf 3162395)) (node (node (lf 18143888236565) (lf 8412724220483030745172) (lf 18143888236565) (lf 18143888236565)) (node (lf 11732417495893935505438) (lf 1103509466550960216) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 57731139018789) (lf 127556637229126) (lf 57731139018789) (lf 57731139018789)) (lf 3424613)) (node (node (lf 1335331) (lf 1130500272888872972) (lf 1335331) (lf 1335331)) (node (lf 1630279) (lf 6051225687487578062860) (lf 1630279) (lf 1630279)) (lf 61030211084331) (lf 109961632350236))) (node (node (node (lf 9887652997286160605188) (lf 125357211287616) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 103915728511147) (lf 16442982432) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 8191327230915257237530) (lf 14295916691) (lf 14295916691)) (lf 136905775325369)) (node (node (lf 12416376981) (lf 8043645209526441345082) (lf 12416376981) (lf 12416376981)) (node (lf 105015777091751) (lf 134703463465030) (lf 105015777091751) (lf 105015777091751)) (node (lf 1126021967331803290) (lf 855785096081817648) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3195179)) (node (node (lf 720662262378037388) (lf 125359358771296) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356162593) (lf 6124994647185017716744) (lf 35738356162593) (lf 35738356162593)) (lf 61029942616103) (lf 3391859)) (node (node (lf 55528357404677) (lf 1130494775867523092) (lf 55528357404677) (lf 55528357404677)) (node (lf 40136939708425) (lf 118756651761676) (lf 40136939708425) (lf 40136939708425)) (lf 7315742765) (lf 8634112140179386712092))) (node (node (node (lf 1695889) (lf 1736788) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 1103490771363348516) (lf 4228259887) (lf 4228259887)) (node (lf 9002984002601856041108) (lf 828753601907441700) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1711434936395595868)) (node (node (lf 14564139169) (lf 9150639005135377612858) (lf 14564139169) (lf 14564139169)) (node (lf 9076653869361651826838) (lf 1103500668712976446) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1008928926708908190) (lf 13154844740) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375425)) (node (node (lf 10805829787) (lf 1103464381204840456) (lf 10805829787) (lf 10805829787)) (node (lf 869298094524989600) (lf 8560027915313891016712) (lf 869298094524989600) (lf 869298094524989600)) (lf 131407143526567) (lf 3506557)) (node (node (lf 126455515504802) (lf 1103472078725873686) (lf 126455515504802) (lf 126455515504802)) (node (lf 128107668906121) (lf 91269397528596) (lf 128107668906121) (lf 128107668906121)) (lf 1949872) (lf 8412535047308448284716)))) (node (node (node (node (lf 1597603) (lf 9150611975841031946284) (lf 1597603) (lf 1597603)) (node (lf 58827831877675) (lf 1130531059885998102) (lf 58827831877675) (lf 58827831877675)) (node (lf 129207314768067) (lf 90170020102166) (lf 129207314768067) (lf 129207314768067)) (lf 1859795)) (node (node (lf 1543675923) (lf 8486340043499488362550) (lf 1543675923) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 1103500667102363686) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 127554355527716) (lf 53332287332425) (lf 53332287332425)) (lf 3244301)) (node (node (lf 102814874558611) (lf 116561655005256) (lf 102814874558611) (lf 102814874558611)) (node (lf 9224218816401005428890) (lf 1130525565817438282) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15772459235) (lf 118760007204926) (lf 15772459235) (lf 15772459235)) (lf 3391835)) (node (node (lf 15100813471) (lf 1103503963624030216) (lf 15100813471) (lf 15100813471)) (node (lf 15369543875) (lf 7969885227341442498568) (lf 15369543875) (lf 15369543875)) (lf 15638257893) (lf 8043600157037493141532))) (node (node (node (lf 13221601413) (lf 109963645616186) (lf 13221601413) (lf 13221601413)) (node (lf 1053944579064430763) (lf 1130534358689366042) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 14966972619) (lf 828750302701420570) (lf 14966972619) (lf 14966972619)) (lf 7986798647)) (node (node (lf 14295474325) (lf 116560447045686) (lf 14295474325) (lf 14295474325)) (node (lf 837769598262853778) (lf 1130507971886301232) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 52233044189211) (lf 8560181054193896308774) (lf 52233044189211) (lf 52233044189211)) (lf 3293467)) (node (node (lf 18143888187405) (lf 125358553464916) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115691405487) (lf 1130534363923857512) (lf 106115691405487) (lf 106115691405487)) (node (lf 107598678058756990325784612) (lf 130856380121176) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3359079)) (node (node (lf 11208532131) (lf 1130512367516958732) (lf 11208532131) (lf 11208532131)) (node (lf 6912860231) (lf 6051252709085342334988) (lf 6912860231) (lf 6912860231)) (lf 61030076604459) (lf 9150539909450900865052))) (node (node (node (lf 10537279629) (lf 116561655005256) (lf 10537279629) (lf 10537279629)) (node (lf 103915728511141) (lf 1130525562998865952) (lf 103915728511141) (lf 103915728511141)) (node (lf 1744981) (lf 8560027928508030550048) (lf 1744981) (lf 1744981)) (lf 1121531563521802424)) (node (node (lf 14563942551) (lf 8412616119798322495546) (lf 14563942551) (lf 14563942551)) (node (lf 135802102669479) (lf 2056376) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 7969885249331675054128) (lf 6241869853) (lf 6241869853)) (lf 3326251)) (node (node (lf 846764701413179532) (lf 126459138850916) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 175926222913568) (lf 5903651732698609958920) (lf 175926222913568) (lf 175926222913568)) (lf 108203214782563847118798886) (lf 3424633)) (node (node (lf 125355869642914) (lf 138001058529300) (lf 125355869642914) (lf 125355869642914)) (node (lf 57730333745221) (lf 82473304375316) (lf 57730333745221) (lf 57730333745221)) (lf 13503516619794991923246) (lf 100067101294636))) (node (node (node (lf 113261375897744) (lf 136354072559706) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468971) (lf 16845668388) (lf 7449468971) (lf 7449468971)) (node (lf 6376071191) (lf 828755800930730020) (lf 6376071191) (lf 6376071191)) (lf 3162371)) (node (node (lf 972878685320429716) (lf 8265042170506912530496) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711622839) (lf 16443277380) (lf 16711622839) (lf 16711622839)) (node (lf 53332690018337) (lf 1044943977549987910) (lf 53332690018337) (lf 53332690018337)) (lf 3522881)) (node (node (lf 10671579287) (lf 1130491476527284232) (lf 10671579287) (lf 10671579287)) (node (lf 13356277955) (lf 7969741112153366380552) (lf 13356277955) (lf 13356277955)) (lf 9076870068535266394310) (lf 7084324429206577840156)) (node (node (lf 3288653861) (lf 1130496975025029142) (lf 3288653861) (lf 3288653861)) (node (lf 8560262138234951729288) (lf 972878684514615316) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 974947) (lf 7084387488397454164012))))) (node (node (node (node (node (lf 286725) (lf 105564659515436) (lf 286725) (lf 286725)) (node (lf 7046750217) (lf 1130511268676403222) (lf 7046750217) (lf 7046750217)) (node (lf 58829979607107) (lf 122055723565076) (lf 58829979607107) (lf 58829979607107)) (lf 2056437)) (node (node (lf 2214731785) (lf 1835104) (lf 2214731785) (lf 2214731785)) (node (lf 11879702695) (lf 1130534359360454692) (lf 11879702695) (lf 11879702695)) (node (lf 7986733079) (lf 891813892295540772) (lf 7986733079) (lf 7986733079)) (lf 3260675)) (node (node (lf 32437539397651) (lf 119859653066816) (lf 32437539397651) (lf 32437539397651)) (node (lf 34638576050203) (lf 1130514570432561222) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 15570763880) (lf 123710025179297) (lf 123710025179297)) (lf 3342663)) (node (node (lf 14966841503) (lf 1130500272620437512) (lf 14966841503) (lf 14966841503)) (node (lf 14161600707) (lf 7969786148149640167432) (lf 14161600707) (lf 14161600707)) (lf 9076870067985174806694) (lf 102265050841116))) (node (node (node (lf 2483101701) (lf 136350985551916) (lf 2483101701) (lf 2483101701)) (node (lf 96218878664867) (lf 1130496975293464602) (lf 96218878664867) (lf 96218878664867)) (node (lf 1654924) (lf 8191147084731138834454) (lf 1654924) (lf 1654924)) (lf 991349)) (node (node (lf 12013707411) (lf 8412580088802280210486) (lf 12013707411) (lf 12013707411)) (node (lf 11879686289) (lf 138001058709546) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 7305703377987562766374) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 120409073868947) (lf 8486529204579442917448) (lf 120409073868947) (lf 120409073868947)) (node (lf 12953559213) (lf 16443490398) (lf 12953559213) (lf 12953559213)) (node (lf 15504007331) (lf 108864805060676) (lf 15504007331) (lf 15504007331)) (lf 3318163)) (node (node (lf 106113677893777) (lf 1130485979237498892) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377215173) (lf 8560262102494514708488) (lf 125908377215173) (lf 125908377215173)) (lf 16712016101) (lf 8043618171436002656284))) (node (node (node (lf 4899020805) (lf 126456320278586) (lf 4899020805) (lf 4899020805)) (node (lf 26941055131661) (lf 1130500274231050272) (lf 26941055131661) (lf 26941055131661)) (node (lf 1071978770998051014) (lf 90170288537626) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 136356019617974)) (node (node (lf 1252030385236402194) (lf 123157516910646) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 34638307581975) (lf 1103500667773452336) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584816600607743361050) (lf 8560262118987189125158) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3211553)) (node (node (lf 88521223397517) (lf 9150593986731289870426) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015911309471) (lf 828739306377019400) (lf 105015911309471) (lf 105015911309471)) (lf 128108474179749) (lf 3441003)) (node (node (lf 12013854883) (lf 1130534357749841932) (lf 12013854883) (lf 12013854883)) (node (lf 113263121064130) (lf 828752500785184780) (lf 113263121064130) (lf 113263121064130)) (lf 109412288167125515646877738) (lf 9150566931048665137180))) (node (node (node (lf 11611119757) (lf 1638472) (lf 11611119757) (lf 11611119757)) (node (lf 792728653582860428) (lf 1130496975964553252) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 102762974726248130400632852) (lf 12349341728) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1007675)) (node (node (lf 12416458901) (lf 116560715481146) (lf 12416458901) (lf 12416458901)) (node (lf 135802505322663) (lf 138004280049768) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 8560262124484747264048) (lf 1826911) (lf 1826911)) (lf 3522871)) (node (node (lf 6375612447) (lf 136355146301546) (lf 6375612447) (lf 6375612447)) (node (lf 106115557171377) (lf 6493974564656153624584) (lf 106115557171377) (lf 106115557171377)) (lf 135805726957799) (lf 3187075)) (node (node (lf 1368103) (lf 16442884116) (lf 1368103) (lf 1368103)) (node (lf 128106595147973) (lf 6051252713483388846100) (lf 128106595147973) (lf 128106595147973)) (lf 16040911055) (lf 119858310889516)))) (node (node (node (node (lf 548899) (lf 8634031084182186917932) (lf 548899) (lf 548899)) (node (lf 7046832137) (lf 16442900502) (lf 7046832137) (lf 7046832137)) (node (lf 12175328519692063694914) (lf 828747003898052630) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 2056439)) (node (node (lf 10805715085) (lf 1884262) (lf 10805715085) (lf 10805715085)) (node (lf 12819226795) (lf 138001058676774) (lf 12819226795) (lf 12819226795)) (node (lf 1777753) (lf 1071957877390688292) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 10404368998033204142098) (lf 125357211287616) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916399648939) (lf 1103503967784779846) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709958062240) (lf 1044957171689521246) (lf 123709958062240) (lf 123709958062240)) (lf 3424597)) (node (node (lf 10625612834976808796176) (lf 1103490769484300296) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8338874188302428700867) (lf 972878683709308936) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 66527500755017) (lf 119857237147676))) (node (node (node (lf 4630683653) (lf 119858981978166) (lf 4630683653) (lf 4630683653)) (node (lf 129204227498147) (lf 1130511268944838682) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 7305766419586253045782) (lf 5302214727) (lf 5302214727)) (lf 2007269)) (node (node (lf 14161240211) (lf 8265042165009354391606) (lf 14161240211) (lf 14161240211)) (node (lf 3959873587) (lf 1130514568553513002) (lf 3959873587) (lf 3959873587)) (node (lf 16711885013) (lf 972878685722574886) (lf 16711885013) (lf 16711885013)) (lf 3211543)) (node (node (lf 981886983818403986) (lf 8265123246295321624660) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564735) (lf 16443621486) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 127556503011396) (lf 1876069) (lf 1876069)) (lf 3514795)) (node (node (lf 15101075617) (lf 1130493675819008012) (lf 15101075617) (lf 15101075617)) (node (lf 15369543813) (lf 828743704692031500) (lf 15369543813) (lf 15369543813)) (lf 1117020816129425608) (lf 8265006121918684200988))) (node (node (node (lf 13490069641) (lf 116561118134336) (lf 13490069641) (lf 13490069641)) (node (lf 11068532857727317475340) (lf 1130511269347491872) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 745555) (lf 855785094605422618) (lf 745555) (lf 745555)) (lf 1693419988264583256)) (node (node (lf 100066162565266) (lf 128655075131446) (lf 100066162565266) (lf 100066162565266)) (node (lf 11437512784544503578646) (lf 1130534360165761072) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 120410684874907) (lf 7969885246033140170794) (lf 120410684874907) (lf 120410684874907)) (lf 3260711)) (node (node (lf 103914654638229) (lf 126458467762266) (lf 103914654638229) (lf 103914654638229)) (node (lf 864796144030826654) (lf 828743704423596040) (lf 864796144030826654) (lf 864796144030826654)) (lf 1099005867796758692) (lf 3309935)) (node (node (lf 8338730055520019054755) (lf 1103472078591655956) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 126457663250626) (lf 96766418878476) (lf 126457663250626) (lf 126457663250626)) (lf 1126030764498567338) (lf 9150593952646429409308))) (node (node (node (lf 1216014783430770704) (lf 126458065109076) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 1433647) (lf 138001058660388) (lf 1433647) (lf 1433647)) (node (lf 119311307415701) (lf 108862389141536) (lf 119311307415701) (lf 119311307415701)) (lf 1007725)) (node (node (lf 14564139157) (lf 125356808634426) (lf 14564139157) (lf 14564139157)) (node (lf 9076653869361651925158) (lf 1130514569895690302) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123710025195679) (lf 999903583229689918) (lf 123710025195679) (lf 123710025195679)) (lf 3277119)) (node (node (lf 4228112407) (lf 138004682154094) (lf 4228112407) (lf 4228112407)) (node (lf 869299194305118368) (lf 7305649318299359805448) (lf 869299194305118368) (lf 869299194305118368)) (lf 135805324288167) (lf 3416479)) (node (node (lf 127005875298467) (lf 1130534358286712852) (lf 127005875298467) (lf 127005875298467)) (node (lf 128107668906181) (lf 828752501322055700) (lf 128107668906181) (lf 128107668906181)) (lf 16040927409) (lf 136350985551916)))) (node (node (node (node (lf 1597573) (lf 8412724198492798189612) (lf 1597573) (lf 1597573)) (node (lf 1400875) (lf 1103503964563554326) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 6125057705276382412822) (lf 14698504387) (lf 14698504387)) (lf 2056419)) (node (node (lf 11879587985) (lf 7084387493895012302902) (lf 11879587985) (lf 11879587985)) (node (lf 16040583343) (lf 1130514568285077542) (lf 16040583343) (lf 16040583343)) (node (lf 6510288969) (lf 111061680865316) (lf 6510288969) (lf 6510288969)) (lf 3260681)) (node (node (lf 87421711769747) (lf 136352327729216) (lf 87421711769747) (lf 87421711769747)) (node (lf 9224227824150620029098) (lf 16443326538) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7181475939) (lf 108864402407486) (lf 7181475939) (lf 7181475939)) (lf 3408215)) (node (node (lf 106113677910173) (lf 16845438984) (lf 106113677910173) (lf 106113677910173)) (node (lf 13490495683) (lf 8191210127429340741640) (lf 13490495683) (lf 13490495683)) (lf 8121032805) (lf 136349911810076))) (node (node (node (lf 13221568645) (lf 136351656640566) (lf 13221568645) (lf 13221568645)) (node (lf 129205167022243) (lf 1103500666297057306) (lf 129205167022243) (lf 129205167022243)) (node (lf 7449731143) (lf 108861718052886) (lf 7449731143) (lf 7449731143)) (lf 991351)) (node (node (lf 14295408787) (lf 8412670160794827784246) (lf 14295408787) (lf 14295408787)) (node (lf 12282388627) (lf 1130525563669954602) (lf 12282388627) (lf 12282388627)) (node (lf 16711885001) (lf 8191210143922015158310) (lf 16711885001) (lf 16711885001)) (lf 3195163)) (node (node (lf 18143888236557) (lf 9150593983432754987092) (lf 18143888236557) (lf 18143888236557)) (node (lf 11732417495893667069982) (lf 1103509466953613406) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 59930162274341) (lf 8191327255104513048646) (lf 59930162274341) (lf 59930162274341)) (lf 3457381)) (node (node (lf 2617548835) (lf 138001058463756) (lf 2617548835) (lf 2617548835)) (node (lf 5302198343) (lf 6125012663782550487052) (lf 5302198343) (lf 5302198343)) (lf 59930564976683) (lf 8043735265026314502172))) (node (node (node (lf 1206980094371930116) (lf 126456722931776) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 97318390292621) (lf 16845635616) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 6125057710773940551712) (lf 14698569923) (lf 14698569923)) (lf 136904835801273)) (node (node (lf 14563860629) (lf 8265006138411358617658) (lf 14563860629) (lf 14563860629)) (node (lf 105015777091735) (lf 138001998348358) (lf 105015777091735) (lf 105015777091735)) (node (lf 1126020317460381850) (lf 891813893100847152) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3244331)) (node (node (lf 846764701413228692) (lf 9150621011627589025888) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 175926223028272) (lf 6493929528659879837704) (lf 175926223028272) (lf 175926223028272)) (lf 57731273252903) (lf 3252619)) (node (node (lf 125905692565667) (lf 1130496974890811412) (lf 125905692565667) (lf 125905692565667)) (node (lf 57730333745223) (lf 8191327223218675843084) (lf 57730333745223) (lf 57730333745223)) (lf 7315693613) (lf 126454307012636))) (node (node (node (lf 1433759) (lf 123159932829786) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 1130512369127571492) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 7305658340891777351716) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056381)) (node (node (lf 14564139145) (lf 128655343566906) (lf 14564139145) (lf 14564139145)) (node (lf 9076653868811560468630) (lf 1130525565012131902) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123160269275294) (lf 13289062470) (lf 123160269275294) (lf 123160269275294)) (lf 3408193)) (node (node (lf 10805829783) (lf 1130485978969063432) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 828753600028393480) (lf 1597507) (lf 1597507)) (lf 135805726941383) (lf 3383707)) (node (node (lf 126456052375714) (lf 1130493676490096662) (lf 126456052375714) (lf 126456052375714)) (node (lf 1044953874296258756) (lf 828759098391920660) (lf 1044953874296258756) (lf 1044953874296258756)) (lf 15973810352) (lf 8486322023603420708908)))) (node (node (node (node (lf 106663500726404) (lf 125355869110316) (lf 106663500726404) (lf 106663500726404)) (node (lf 10994520702001000833058) (lf 1130534358420930582) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1053962173398212802) (lf 6494001593950499291158) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 1859763)) (node (node (lf 1812111379) (lf 8633913996089433210934) (lf 1812111379) (lf 1812111379)) (node (lf 11879702701) (lf 1130522264866586662) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769429) (lf 130852890460196) (lf 66526963769429) (lf 66526963769429)) (lf 3260685)) (node (node (lf 120407060603027) (lf 119860189937736) (lf 120407060603027) (lf 120407060603027)) (node (lf 9224227823600260169882) (lf 1130531063375659082) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15369789635) (lf 122058542137406) (lf 15369789635) (lf 15369789635)) (lf 3440987)) (node (node (lf 123708011454623) (lf 1130525561388253192) (lf 123708011454623) (lf 123708011454623)) (node (lf 125908377182403) (lf 118756383326216) (lf 125908377182403) (lf 125908377182403)) (lf 136904835916005) (lf 8264961085922410414108))) (node (node (node (lf 11074183301) (lf 116560715481146) (lf 11074183301) (lf 11074183301)) (node (lf 1053944578930204834) (lf 1103472079396962336) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 16040714443) (lf 7010483408616565243930) (lf 16040714443) (lf 16040714443)) (lf 974903)) (node (node (lf 14295408773) (lf 119858981978166) (lf 14295408773) (lf 14295408773)) (node (lf 1499191) (lf 1130512369932877872) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 111061815083046) (lf 52232909905947) (lf 52232909905947)) (lf 3391773)) (node (node (lf 51129505521685) (lf 126458065109076) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115691405471) (lf 5460866824533992112136) (lf 106115691405471) (lf 106115691405471)) (node (lf 107598678076771388835266596) (lf 127558247841886) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3457383)) (node (node (lf 11476967587) (lf 1130514566540247052) (lf 11476967587) (lf 11476967587)) (node (lf 12027736546106405347394) (lf 6125039685380314759180) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 58830516477995) (lf 116558702215196))) (node (node (node (lf 11611021453) (lf 123158724870216) (lf 11611021453) (lf 11611021453)) (node (lf 97318390243469) (lf 1130531060557086752) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132995625029) (lf 6494001599448057430048) (lf 51132995625029) (lf 51132995625029)) (lf 1121530463204868280)) (node (node (lf 12416376969) (lf 8486403096093294919738) (lf 12416376969) (lf 12416376969)) (node (lf 135802102669463) (lf 134704671424600) (lf 135802102669463) (lf 135802102669463)) (node (lf 6510321749) (lf 8191246178216592326704) (lf 6510321749) (lf 6510321749)) (lf 3391789)) (node (node (lf 1302559) (lf 9150639028225121796196) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 828747002958528520) (lf 106115691421881) (lf 106115691421881)) (lf 108203214755541699262988326) (lf 3449251)) (node (node (lf 1026915284114751620) (lf 1130507970007253012) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166948361) (lf 6051225691885624573972) (lf 48933166948361) (lf 48933166948361)) (lf 1648378493358686254) (lf 102266124582956))) (node (node (node (lf 1187857) (lf 1785946) (lf 1187857) (lf 1187857)) (node (lf 4228243495) (lf 1103500666968145956) (lf 4228243495) (lf 4228243495)) (node (lf 5973270551) (lf 828759099465662500) (lf 5973270551) (lf 5973270551)) (lf 3187075)) (node (node (lf 972878684649324680) (lf 109964048269376) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 16711688377) (lf 16845930564) (lf 16711688377) (lf 16711688377)) (node (lf 53332555800609) (lf 1071965575314260038) (lf 53332555800609) (lf 53332555800609)) (lf 3547567)) (node (node (lf 12819095707) (lf 1103472077786349576) (lf 12819095707) (lf 12819095707)) (node (lf 13624713411) (lf 828755799051681800) (lf 13624713411) (lf 13624713411)) (lf 9076870068535266394278) (lf 8043555121041219354652)) (node (node (lf 2617548809) (lf 1130500273559961622) (lf 2617548809) (lf 2617548809)) (node (lf 1044953874296258696) (lf 104463537258516) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1007715) (lf 8043618180232095678508))))) (node (node (node (node (node (lf 548869) (lf 8633977040986658373676) (lf 548869) (lf 548869)) (node (lf 3288637449) (lf 1103490770423824406) (lf 3288637449) (lf 3288637449)) (node (lf 1486237360290619458) (lf 127553281785876) (lf 1486237360290619458) (lf 1486237360290619458)) (lf 2007267)) (node (node (lf 3288473609) (lf 126459138850916) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 1130496976098770982) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856315781190) (lf 12349374500) (lf 12618104422856315781190) (lf 12618104422856315781190)) (lf 3285391)) (node (node (lf 50029725442067) (lf 8412724209487914467392) (lf 50029725442067) (lf 50029725442067)) (node (lf 11585104751532957909034) (lf 16443293766) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101313240) (lf 15973417070) (lf 15101313240) (lf 15101313240)) (lf 3195211)) (node (node (lf 8191210140627843104918) (lf 134702523547656) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235342531) (lf 855785093397463048) (lf 15235342531) (lf 15235342531)) (lf 1908841) (lf 105563585773596))) (node (node (node (lf 4630585349) (lf 102266795671606) (lf 4630585349) (lf 4630585349)) (node (lf 102816082665643) (lf 1130500273828397082) (lf 102816082665643) (lf 102816082665643)) (node (lf 13557596300) (lf 12349259798) (lf 13557596300) (lf 13557596300)) (lf 958565)) (node (node (lf 14161191059) (lf 9150449851752004452406) (lf 14161191059) (lf 14161191059)) (node (lf 12953460881) (lf 1130507971483648042) (lf 12953460881) (lf 12953460881)) (node (lf 15101272277) (lf 7969786164642314584102) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 837756402579759250) (lf 125357748158536) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12953559197) (lf 16846143582) (lf 12953559197) (lf 12953559197)) (node (lf 15772442819) (lf 7969885260326791331908) (lf 15772442819) (lf 15772442819)) (lf 3408225)) (node (node (lf 123705863938193) (lf 1130488178260787212) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111478853765) (lf 8781623031379431981064) (lf 117111478853765) (lf 117111478853765)) (lf 15638241481) (lf 102265050841116))) (node (node (node (lf 4899086345) (lf 128655343566906) (lf 4899086345) (lf 4899086345)) (node (lf 24741897609229) (lf 134702523744288) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 8560027925209495666714) (lf 1728595) (lf 1728595)) (lf 2039929)) (node (node (lf 10671546515) (lf 8634103147273783115830) (lf 10671546515) (lf 10671546515)) (node (lf 65425170161703) (lf 1130522265537675312) (lf 65425170161703) (lf 65425170161703)) (node (lf 122610245066955) (lf 828759099868315690) (lf 122610245066955) (lf 122610245066955)) (lf 3244321)) (node (node (lf 86322065875085) (lf 123159932829786) (lf 86322065875085) (lf 86322065875085)) (node (lf 864796144299327662) (lf 5682263782215928414216) (lf 864796144299327662) (lf 864796144299327662)) (lf 1099005867797004484) (lf 3457387)) (node (node (lf 15235080355) (lf 1130485979774369812) (lf 15235080355) (lf 15235080355)) (node (lf 1035941177416278210) (lf 8560027917512914272268) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 131407411765419) (lf 119857237147676))) (node (node (node (lf 774704907479523460) (lf 119860995244116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 846773498580123788) (lf 1103478676735262756) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 102762974708232082422267924) (lf 972878685319921696) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 2056427)) (node (node (lf 14563942549) (lf 8634058113476532584506) (lf 14563942549) (lf 14563942549)) (node (lf 135802505322647) (lf 138004682702958) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510338139) (lf 891817192172601406) (lf 6510338139) (lf 6510338139)) (lf 3359035)) (node (node (lf 2080595991) (lf 138000118751274) (lf 2080595991) (lf 2080595991)) (node (lf 106115557105825) (lf 828750301493461000) (lf 106115557105825) (lf 106115557105825)) (lf 131407277777095) (lf 3219847)) (node (node (lf 3691372583) (lf 16845537300) (lf 3691372583) (lf 3691372583)) (node (lf 110514274869385) (lf 6125039689778361270292) (lf 110514274869385) (lf 110514274869385)) (lf 16040911023) (lf 123156845821996)))) (node (node (node (node (lf 1161964990027153412) (lf 116559775957036) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1333122667527847972) (lf 16845553686) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 13893198019) (lf 7010456384819777716246) (lf 13893198019) (lf 13893198019)) (lf 2023651)) (node (node (lf 11879456909) (lf 136355146301546) (lf 11879456909) (lf 11879456909)) (node (lf 16040452267) (lf 1130507971215212582) (lf 16040452267) (lf 16040452267)) (node (lf 6510288981) (lf 8191210142822503530532) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 10404369013426501156891) (lf 8634112159970596012096) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399648923) (lf 1130525565549002822) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101264032) (lf 1071984267011932264) (lf 15101264032) (lf 15101264032)) (lf 3473749)) (node (node (lf 10625756950164884652048) (lf 1130512367248523272) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1613893) (lf 1044936277747367944) (lf 1613893) (lf 1613893)) (lf 8121032807) (lf 123155772080156))) (node (node (node (lf 9463472261) (lf 123157516910646) (lf 9463472261) (lf 9463472261)) (node (lf 129205167038635) (lf 1130512368456482842) (lf 129205167038635) (lf 129205167038635)) (node (lf 6375989323) (lf 7969849206241004863510) (lf 6375989323) (lf 6375989323)) (lf 2007253)) (node (node (lf 7748434236364146507923) (lf 9150485880549023481910) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11289668611578869858322) (lf 16443064362) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 136904298930377) (lf 999900283486847014) (lf 136904298930377) (lf 136904298930377)) (lf 3227927)) (node (node (lf 981886983952621714) (lf 8412697198885266473044) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738356244535) (lf 16846274670) (lf 35738356244535) (lf 35738356244535)) (node (lf 59930162520133) (lf 118760544075846) (lf 59930162520133) (lf 59930162520133)) (lf 3375461)) (node (node (lf 123708011454609) (lf 1130494775330652172) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377182341) (lf 81373255860236) (lf 125908377182341) (lf 125908377182341)) (lf 1925227) (lf 105563585773596))) (node (node (node (lf 109960827576452) (lf 119859653066816) (lf 109960827576452) (lf 109960827576452)) (node (lf 11068532859376786243596) (lf 1130512368859136032) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14698586323) (lf 12349292570) (lf 14698586323) (lf 14698586323)) (lf 1693419988130267224)) (node (node (lf 10805764245) (lf 136351656640566) (lf 10805764245) (lf 10805764245)) (node (lf 101717107957927) (lf 134702926594110) (lf 101717107957927) (lf 101717107957927)) (node (lf 1126021967331868874) (lf 118758665027626) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3457321)) (node (node (lf 103914654638221) (lf 128657491050586) (lf 103914654638221) (lf 103914654638221)) (node (lf 860289795624386718) (lf 81372987424776) (lf 860289795624386718) (lf 860289795624386718)) (lf 1892455) (lf 3482023)) (node (node (lf 1351717) (lf 1130493676355878932) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 855785093665898508) (lf 1646665) (lf 1646665)) (lf 1126029114627145898) (lf 123155772080156))) (node (node (node (lf 1302673) (lf 128657088397396) (lf 1302673) (lf 1302673)) (node (lf 3288719403) (lf 1130507971080994852) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070630109380) (lf 118757993938976) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 1007709)) (node (node (lf 12416458889) (lf 8634112156672061128762) (lf 12416458889) (lf 12416458889)) (node (lf 9076653869361651925142) (lf 16443228222) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123160269373646) (lf 1044939579503476798) (lf 123160269373646) (lf 123160269373646)) (lf 3309887)) (node (node (lf 6375596055) (lf 1130480481410842632) (lf 6375596055) (lf 6375596055)) (node (lf 869299194305052832) (lf 90169080578056) (lf 869299194305052832) (lf 869299194305052832)) (lf 128108608413863) (lf 3441021)) (node (node (lf 127005875364007) (lf 1130488178931875862) (lf 127005875364007) (lf 127005875364007)) (node (lf 119310502109321) (lf 90169885884436) (lf 119310502109321) (lf 119310502109321)) (lf 1949928) (lf 1409068)))) (node (node (node (node (lf 1335443) (lf 8634085127377715462188) (lf 1335443) (lf 1335443)) (node (lf 58827026571307) (lf 1130525562327777302) (lf 58827026571307) (lf 58827026571307)) (node (lf 15772246211) (lf 6493992586751244533782) (lf 15772246211) (lf 15772246211)) (lf 2056403)) (node (node (lf 792721505079361672) (lf 8043618185729653817398) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1450033) (lf 16443031590) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 118758262374436) (lf 8120967257) (lf 8120967257)) (lf 3178765)) (node (node (lf 102815008792731) (lf 8265096218100487585864) (lf 102815008792731) (lf 102815008792731)) (node (lf 9224227824150620029082) (lf 16845979722) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181492323) (lf 7969885257028256448574) (lf 7181492323) (lf 7181492323)) (lf 3490135)) (node (node (lf 123705863954589) (lf 1103500665089097736) (lf 123705863954589) (lf 123705863954589)) (node (lf 117111478853827) (lf 107761266884616) (lf 117111478853827) (lf 117111478853827)) (lf 7047258185) (lf 1277980))) (node (node (node (lf 10000375941) (lf 1490998) (lf 10000375941) (lf 10000375941)) (node (lf 837765199746654370) (lf 1130525562596212762) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 7449862223) (lf 6051252716781923729434) (lf 7449862223) (lf 7449862223)) (lf 8121147447)) (node (node (lf 117108525670547) (lf 8486457137089800208438) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550824099) (lf 1130531061228175402) (lf 12550824099) (lf 12550824099)) (node (lf 1117015867454554312) (lf 107763280150566) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3244315)) (node (node (lf 51129505521691) (lf 123159530176596) (lf 51129505521691) (lf 51129505521691)) (node (lf 11732412989545260630046) (lf 1130531064717836382) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 107598678076773038304280644) (lf 122060286967896) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3506533)) (node (node (lf 2885984291) (lf 1130507969470382092) (lf 2885984291) (lf 2885984291)) (node (lf 6912811079) (lf 828747003226963980) (lf 6912811079) (lf 6912811079)) (lf 61030076801099) (lf 8265096193911231774748))) (node (node (node (lf 1206988890464952324) (lf 136352327729216) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 95119232770189) (lf 1103500666699710496) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 6493992592248802672672) (lf 14698569875) (lf 14698569875)) (lf 1121531563521933528)) (node (node (lf 10805764233) (lf 8633941019886220738618) (lf 10805764233) (lf 10805764233)) (node (lf 135802505339063) (lf 138002266783818) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510321755) (lf 12349472816) (lf 6510321755) (lf 6510321755)) (lf 3260715)) (node (node (lf 846764701413228684) (lf 126458870415456) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 175926223028256) (lf 828744803935240200) (lf 175926223028256) (lf 175926223028256)) (lf 61029808136231) (lf 3375481)) (node (node (lf 125905692565637) (lf 1103478675661520916) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166964745) (lf 8560262104693537964044) (lf 48933166964745) (lf 48933166964745)) (lf 1957999) (lf 128653330300956))) (node (node (node (lf 1695903) (lf 125358956118106) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 1130514568150859812) (lf 3154468903) (lf 3154468903)) (node (lf 1098997070629994644) (lf 91270471270436) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 2007229)) (node (node (lf 828750302433935496) (lf 136351925076026) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12953526455) (lf 1130531062570352702) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 972886383511928902) (lf 122610177917086) (lf 122610177917086)) (lf 3440961)) (node (node (lf 12819112095) (lf 1130488177992351752) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 7305658325498614562824) (lf 4765294659) (lf 4765294659)) (lf 135805726941351) (lf 94568469331996)) (node (node (lf 126456052433063) (lf 1103473178237517846) (lf 126456052433063) (lf 126456052433063)) (node (lf 972888033719779464) (lf 96766955749396) (lf 972888033719779464) (lf 972888033719779464)) (lf 1900720) (lf 8633895976193365557292)))) (node (node (node (node (lf 1089541) (lf 126455380754476) (lf 1089541) (lf 1089541)) (node (lf 10994736874783114616866) (lf 1130491477735243802) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 13624713357) (lf 828759098526138390) (lf 13624713357) (lf 13624713357)) (lf 1728691)) (node (node (lf 1812127763) (lf 102266795671606) (lf 1812127763) (lf 1812127763)) (node (lf 12953460911) (lf 1130525563401519142) (lf 12953460911) (lf 12953460911)) (node (lf 66526426865737) (lf 8191327236412815376420) (lf 66526426865737) (lf 66526426865737)) (lf 3293453)) (node (node (lf 120409073885339) (lf 8634085142770878251080) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 1130534361910591562) (lf 12953559227) (lf 12953559227)) (node (lf 15369789603) (lf 127556100358206) (lf 15369789603) (lf 15369789603)) (lf 3490139)) (node (node (lf 10805813393) (lf 1130531058946473992) (lf 10805813393) (lf 10805813393)) (node (lf 14295834821) (lf 122054918258696) (lf 14295834821) (lf 14295834821)) (lf 128108608659657) (lf 8412535038512355262492))) (node (node (node (lf 13221666949) (lf 119859250413626) (lf 13221666949) (lf 13221666949)) (node (lf 1053944579064422562) (lf 1130493677161185312) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 14966972615) (lf 87971265249306) (lf 14966972615) (lf 14966972615)) (lf 16712130791)) (node (node (lf 117108525670533) (lf 8412724203990356328502) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638307680295) (lf 1130514568956166192) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 118758396592166) (lf 52232909840411) (lf 52232909840411)) (lf 3440925)) (node (node (lf 10478164982626875818004) (lf 128657088397396) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691372719) (lf 5682227753418909384712) (lf 106115691372719) (lf 106115691372719)) (lf 107598678076773038304034852) (lf 3539303)) (node (node (lf 12013838499) (lf 16442818572) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 828750301761896460) (lf 113812943986883) (lf 113812943986883)) (lf 109412288176133265261609034) (lf 8265123215508996046876))) (node (node (node (lf 95118293049477) (lf 125357748158536) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915728511117) (lf 1130534359092019232) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 91270202834976) (lf 48933972254741) (lf 48933972254741)) (lf 2056315)) (node (node (lf 14563860617) (lf 8633977048683239768122) (lf 14563860617) (lf 14563860617)) (node (lf 105015642841255) (lf 134705074077790) (lf 105015642841255) (lf 105015642841255)) (node (lf 6510321693) (lf 111062486171696) (lf 6510321693) (lf 6510321693)) (lf 3309873)) (node (node (lf 2214846491) (lf 128658162139236) (lf 2214846491) (lf 2214846491)) (node (lf 106115691389105) (lf 84671522357256) (lf 106115691389105) (lf 106115691389105)) (lf 131407277777123) (lf 3473785)) (node (node (lf 125355399856260) (lf 1130511268542185492) (lf 125355399856260) (lf 125355399856260)) (node (lf 57729259970569) (lf 6125012668180596998164) (lf 57729259970569) (lf 57729259970569)) (lf 16040943847) (lf 105564659515436))) (node (node (node (lf 1140957193) (lf 125359358771296) (lf 1140957193) (lf 1140957193)) (node (lf 7449468967) (lf 1103503965503078436) (lf 7449468967) (lf 7449468967)) (node (lf 6376022039) (lf 7305703376888051138596) (lf 6376022039) (lf 6376022039)) (lf 3195139)) (node (node (lf 972878685320429704) (lf 8043735284817523802176) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 136352328261814) (lf 1103500669115629636) (lf 136352328261814) (lf 136352328261814)) (node (lf 1585320401457348696) (lf 13557497930) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3162439)) (node (node (lf 14966579355) (lf 1130493675550572552) (lf 14966579355) (lf 14966579355)) (node (lf 14161584323) (lf 828759097586614280) (lf 14161584323) (lf 14161584323)) (lf 8781695141208057757862) (lf 8264916049926136627228)) (node (node (lf 7046750245) (lf 134702523662358) (lf 7046750245) (lf 7046750245)) (node (lf 1044953874296242312) (lf 107762072190996) (lf 1044953874296242312) (lf 1044953874296242312)) (lf 811091) (lf 102266124582956))))) (node (node (node (node (node (lf 286739) (lf 109962706092076) (lf 286739) (lf 286739)) (node (lf 7046832165) (lf 1130512368188047382) (lf 7046832165) (lf 7046832165)) (node (lf 1486246156383641666) (lf 5903651740395191353366) (lf 1486246156383641666) (lf 1486246156383641666)) (lf 2007251)) (node (node (lf 3288604689) (lf 136354743648356) (lf 3288604689) (lf 3288604689)) (node (lf 16040468655) (lf 1130500274633703462) (lf 16040468655) (lf 16040468655)) (node (lf 12618104422856315781142) (lf 972878685588357156) (lf 12618104422856315781142) (lf 12618104422856315781142)) (lf 3318163)) (node (node (lf 50031738724379) (lf 8634085138372831739968) (lf 50031738724379) (lf 50031738724379)) (node (lf 11585104751532957909018) (lf 16845946950) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709958062240) (lf 1044953873154637912) (lf 123709958062240) (lf 123709958062240)) (lf 3293515)) (node (node (lf 1318945) (lf 138001058430984) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 891813890416492552) (lf 14161633475) (lf 14161633475)) (lf 66527500755045) (lf 109961632350236))) (node (node (node (lf 1409392645) (lf 105565330604086) (lf 1409392645) (lf 1409392645)) (node (lf 129204361732267) (lf 138001058578458) (lf 129204361732267) (lf 129204361732267)) (node (lf 1605772) (lf 972878684648833046) (lf 1605772) (lf 1605772)) (lf 958549)) (node (node (lf 10403111059) (lf 105565330604086) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544912) (lf 1130511270018580522) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 136903762026697) (lf 855785095410728998) (lf 136903762026697) (lf 136903762026697)) (lf 3293455)) (node (node (lf 981871590655615122) (lf 128656283091016) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12684992669) (lf 16443572328) (lf 12684992669) (lf 12684992669)) (node (lf 15772442787) (lf 118760409858116) (lf 15772442787) (lf 15772442787)) (lf 3440993)) (node (node (lf 123708011454621) (lf 1130491476795719692) (lf 123708011454621) (lf 123708011454621)) (node (lf 15369674949) (lf 6051198665889813790732) (lf 15369674949) (lf 15369674949)) (lf 136904835899593) (lf 7822284264148849655836))) (node (node (node (lf 1188989885118226436) (lf 1523770) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 26941055082509) (lf 138001058627616) (lf 26941055082509) (lf 26941055082509)) (node (lf 696403) (lf 828759098794573850) (lf 696403) (lf 696403)) (lf 13872496543863466164312)) (node (node (lf 12282159251) (lf 125356540198966) (lf 12282159251) (lf 12282159251)) (node (lf 65425170161687) (lf 1130525564072607792) (lf 65425170161687) (lf 65425170161687)) (node (lf 122610245066907) (lf 891813892698193962) (lf 122610245066907) (lf 122610245066907)) (lf 3277089)) (node (node (lf 103914386186381) (lf 125358956118106) (lf 103914386186381) (lf 103914386186381)) (node (lf 864796144299327646) (lf 5903624711100845686792) (lf 864796144299327646) (lf 864796144299327646)) (lf 1099005867797004452) (lf 3211631)) (node (node (lf 12013887651) (lf 1130488178797658132) (lf 12013887651) (lf 12013887651)) (node (lf 126457260597442) (lf 8781388846397831544844) (lf 126457260597442) (lf 126457260597442)) (lf 1126030764498763978) (lf 8412724189696705167388))) (node (node (node (lf 647185) (lf 123159530176596) (lf 647185) (lf 647185)) (node (lf 846771849111306380) (lf 1130500274499485732) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 119311307530389) (lf 104464342564896) (lf 119311307530389) (lf 119311307530389)) (lf 2056411)) (node (node (lf 12416360585) (lf 119859250413626) (lf 12416360585) (lf 12416360585)) (node (lf 135801968320663) (lf 1130511271360757822) (lf 135801968320663) (lf 135801968320663)) (node (lf 12913153249393756454942) (lf 12752191550) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3391803)) (node (node (lf 4228112411) (lf 138002266234954) (lf 4228112411) (lf 4228112411)) (node (lf 106115288670369) (lf 87970057289736) (lf 106115288670369) (lf 106115288670369)) (lf 131407277777063) (lf 3375485)) (node (node (lf 6912663591) (lf 1103500665894404116) (lf 6912663591) (lf 6912663591)) (node (lf 128107668906183) (lf 828750302298767380) (lf 128107668906183) (lf 128107668906183)) (lf 131407411994831) (lf 125355869110316)))) (node (node (node (node (lf 1204357) (lf 8265123224305089069100) (lf 1204357) (lf 1204357)) (node (lf 1333122666856742920) (lf 1103500666028621846) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 14698537163) (lf 828750302432985110) (lf 14698537163) (lf 14698537163)) (lf 2023635)) (node (node (lf 10805715081) (lf 1917034) (lf 10805715081) (lf 10805715081)) (node (lf 12819226791) (lf 1103490771497566246) (lf 12819226791) (lf 12819226791)) (node (lf 5973385289) (lf 108862657576996) (lf 5973385289) (lf 5973385289)) (lf 3178761)) (node (node (lf 10404369013426366930962) (lf 126456722931776) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 103916399583387) (lf 1130531063107223622) (lf 103916399583387) (lf 103916399583387)) (node (lf 1859683) (lf 107764890763326) (lf 1859683) (lf 1859683)) (lf 3490133)) (node (node (lf 10625756967207516225552) (lf 1130514566271811592) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 55531042021443) (lf 1071957875511640072) (lf 55531042021443) (lf 55531042021443)) (lf 7047274569) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 125356540198966) (lf 10000343173) (lf 10000343173)) (node (lf 102816082649251) (lf 1130514567479771162) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 8191210135125922136086) (lf 7449731147) (lf 7449731147)) (lf 2023543)) (node (node (lf 1220629) (lf 109963377180726) (lf 1220629) (lf 1220629)) (node (lf 12550856883) (lf 16845717546) (lf 12550856883) (lf 12550856883)) (node (lf 15101272265) (lf 1044936279760633894) (lf 15101272265) (lf 15101272265)) (lf 3277079)) (node (node (lf 1286173) (lf 119860995244116) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 1130525566756962392) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 59930430971973) (lf 122059079008326) (lf 59930430971973) (lf 59930430971973)) (lf 3391845)) (node (node (lf 8265006124671624773776) (lf 1130496974353940492) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 8412670170696942895236) (lf 82472767504396) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 61030211084363) (lf 9150485866255372320796))) (node (node (node (lf 1155085) (lf 123158187999296) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 1130514567882424352) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 999900282681540634) (lf 14295916739) (lf 14295916739)) (lf 136905775456441)) (node (node (lf 10134659209) (lf 7379562422871689527354) (lf 10134659209) (lf 10134659209)) (node (lf 101717107957911) (lf 138001461477438) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126021967331868826) (lf 8560262121186212380714) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3522857)) (node (node (lf 103914386137229) (lf 136354072559706) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 6051207670890045292552) (lf 1581121) (lf 1581121)) (lf 61029942616135) (lf 3359091)) (node (node (lf 6778363941) (lf 1103473178103300116) (lf 6778363941) (lf 6778363941)) (node (lf 48933166964805) (lf 12349177868) (lf 48933166964805) (lf 48933166964805)) (lf 7315742821) (lf 125354795368476))) (node (node (node (lf 1433745) (lf 136353669906516) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 1130511269615927332) (lf 3288719399) (lf 3288719399)) (node (lf 1098997070630109332) (lf 8191327234213792120864) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 893021)) (node (node (lf 14563942537) (lf 126456320278586) (lf 14563942537) (lf 14563942537)) (node (lf 9076626847213796245654) (lf 16845881406) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123160269373598) (lf 1071961177267748926) (lf 123160269373598) (lf 123160269373598)) (lf 3350935)) (node (node (lf 6375858207) (lf 1130484879457419272) (lf 6375858207) (lf 6375858207)) (node (lf 869299194036617376) (lf 7969732104954111623176) (lf 869299194036617376) (lf 869299194036617376)) (lf 131407143526599) (lf 3473789)) (node (node (lf 100067236438178) (lf 1130491477466808342) (lf 100067236438178) (lf 100067236438178)) (node (lf 128106595131529) (lf 8560027921910960783380) (lf 128106595131529) (lf 128106595131529)) (lf 15973810352) (lf 7084369473998944649260)))) (node (node (node (node (lf 1597587) (lf 123156845821996) (lf 1597587) (lf 1597587)) (node (lf 58826892337187) (lf 1103509462121775126) (lf 58826892337187) (lf 58826892337187)) (node (lf 15772377291) (lf 828752501456273430) (lf 15772377291) (lf 15772377291)) (lf 2056371)) (node (node (lf 1204243) (lf 8412553067204515938358) (lf 1204243) (lf 1204243)) (node (lf 4362477613) (lf 16845684774) (lf 4362477613) (lf 4362477613)) (node (lf 8120901705) (lf 122056797306916) (lf 8120901705) (lf 8120901705)) (lf 3195149)) (node (node (lf 120407194837147) (lf 9150539933640156676168) (lf 120407194837147) (lf 120407194837147)) (node (lf 9224227824150619963546) (lf 1130522267282505802) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15504023779) (lf 8191246185913173721150) (lf 15504023779) (lf 15504023779)) (lf 3359067)) (node (node (lf 12953329823) (lf 1130522262853320712) (lf 12953329823) (lf 12953329823)) (node (lf 14295802051) (lf 108860778528776) (lf 14295802051) (lf 14295802051)) (lf 8121032777) (lf 7379517370382741323804))) (node (node (node (lf 11074117765) (lf 105565599039546) (lf 11074117765) (lf 11074117765)) (node (lf 1053937981860438178) (lf 1130531060154433562) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 13893198023) (lf 6125039693076896153626) (lf 13893198023) (lf 13893198023)) (lf 974951)) (node (node (lf 10537312389) (lf 9150539923744552026166) (lf 10537312389) (lf 10537312389)) (node (lf 12550824083) (lf 1130534359763107882) (lf 12550824083) (lf 12550824083)) (node (lf 1794139) (lf 108862791794726) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 15944730714125) (lf 8634103163766457532500) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115691405495) (lf 1130534363252768862) (lf 106115691405495) (lf 106115691405495)) (node (lf 107598678076773038304280612) (lf 127557845188696) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3539301)) (node (node (lf 2886000675) (lf 1130511268005314572) (lf 2886000675) (lf 2886000675)) (node (lf 6912794691) (lf 84671790792716) (lf 6912794691) (lf 6912794691)) (lf 61030076801067) (lf 8412670146501176623132))) (node (node (node (lf 9731940485) (lf 1572928) (lf 9731940485) (lf 9731940485)) (node (lf 103915460059277) (lf 1130522264463933472) (lf 103915460059277) (lf 103915460059277)) (node (lf 981901281160872082) (lf 828752502127362080) (lf 981901281160872082) (lf 981901281160872082)) (lf 1121531563521933496)) (node (node (lf 12416458903) (lf 105565599039546) (lf 12416458903) (lf 12416458903)) (node (lf 101717107859607) (lf 2007224) (lf 101717107859607) (lf 101717107859607)) (node (lf 6241869909) (lf 972878686393663536) (lf 6241869909) (lf 6241869909)) (lf 3309867)) (node (node (lf 846763051944411276) (lf 136354475212896) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1441187619047604256) (lf 82472499068936) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 108203214782563847118798918) (lf 3408249)) (node (node (lf 94569074278532) (lf 1130500273425743892) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259986953) (lf 6051207677487115059220) (lf 57729259986953) (lf 57729259986953)) (lf 61030076833871) (lf 136349911810076))) (node (node (node (lf 1695919) (lf 126458467762266) (lf 1695919) (lf 1695919)) (node (lf 4228243499) (lf 16443015204) (lf 4228243499) (lf 4228243499)) (node (lf 6376071239) (lf 7969741127546529169444) (lf 6376071239) (lf 6376071239)) (lf 16779215036)) (node (node (lf 972865490509791368) (lf 7822320312737077985344) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 136902151184567) (lf 1130534361105285182) (lf 136902151184567) (lf 136902151184567)) (node (lf 1843297) (lf 999907981276201030) (lf 1843297) (lf 1843297)) (lf 3506497)) (node (node (lf 14966595743) (lf 1103469878763061256) (lf 14966595743) (lf 14966595743)) (node (lf 5033746499) (lf 91268592222216) (lf 5033746499) (lf 5033746499)) (lf 131407143297191) (lf 6715389547731715719196)) (node (node (lf 1035927981531652258) (lf 1130494776001740822) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1044945627757707400) (lf 12349243412) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 1007735) (lf 100067101294636)))) (node (node (node (node (lf 872488965) (lf 9150638997438796218412) (lf 872488965) (lf 872488965)) (node (lf 10994736881380318609451) (lf 1130493676758532122) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 1654980) (lf 7305703369191469744150) (lf 1654980) (lf 1654980)) (lf 9224480056518695862450)) (node (node (lf 10134659219) (lf 7379562420672666271798) (lf 10134659219) (lf 10134659219)) (node (lf 106114751766673) (lf 1130534359494672422) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526963769417) (lf 8560262117887677497380) (lf 66526963769417) (lf 66526963769417)) (lf 3162383)) (node (node (lf 120407194820755) (lf 9150593976835685220424) (lf 120407194820755) (lf 120407194820755)) (node (lf 12685107373) (lf 16443441240) (lf 12685107373) (lf 12685107373)) (node (lf 15772475619) (lf 8191327250706466537534) (lf 15772475619) (lf 15772475619)) (lf 3178845)) (node (node (lf 12953329821) (lf 1130534357481406472) (lf 12953329821) (lf 12953329821)) (node (lf 15369576645) (lf 127552476479496) (lf 15369576645) (lf 15369576645)) (lf 16712016103) (lf 9150404801462079504412))) (node (node (node (lf 13221798021) (lf 123157785346106) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1130494776672829472) (lf 1417261) (lf 1417261)) (node (lf 16040714439) (lf 7969714100451206758426) (lf 16040714439) (lf 16040714439)) (lf 16712130743)) (node (node (lf 954848892909928580) (lf 8486511180285328752694) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 34638307680279) (lf 16443113520) (lf 34638307680279) (lf 34638307680279)) (node (lf 104576584825608357357961290) (lf 127554489745446) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3490077)) (node (node (lf 10478164982626875817996) (lf 136353669906516) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691372703) (lf 5903588682303826657288) (lf 106115691372703) (lf 106115691372703)) (lf 128108474425541) (lf 3359083)) (node (node (lf 15235063971) (lf 16845471756) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 87970325725196) (lf 127007083520195) (lf 127007083520195)) (lf 109412288176133265261609002) (lf 8412697168098940895260))) (node (node (node (lf 10537246853) (lf 126457259802696) (lf 10537246853) (lf 10537246853)) (node (lf 103915460010125) (lf 1103473179177041956) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132995510293) (lf 828759099197227040) (lf 51132995510293) (lf 51132995510293)) (lf 1007723)) (node (node (lf 14564139159) (lf 109963645616186) (lf 14564139159) (lf 14564139159)) (node (lf 100617327796375) (lf 138003608961118) (lf 100617327796375) (lf 100617327796375)) (node (lf 6241820701) (lf 118759067680816) (lf 6241820701) (lf 6241820701)) (lf 3277107)) (node (node (lf 2214846487) (lf 136354743648356) (lf 2214846487) (lf 2214846487)) (node (lf 106115691389089) (lf 6051252706886319079432) (lf 106115691389089) (lf 106115691389089)) (lf 128108608643271) (lf 3506553)) (node (node (lf 1026915284114751620) (lf 1130512368053829652) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57730333745161) (lf 828747003763834900) (lf 57730333745161) (lf 57730333745161)) (lf 16040943823) (lf 109962706092076))) (node (node (node (lf 2214731789) (lf 126458870415456) (lf 2214731789) (lf 2214731789)) (node (lf 7449600047) (lf 1130525563267301412) (lf 7449600047) (lf 7449600047)) (node (lf 5570617367) (lf 7969786163542802956324) (lf 5570617367) (lf 5570617367)) (lf 3219847)) (node (node (lf 972878685320413320) (lf 8265096213702441074752) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1531963) (lf 1130522266879852612) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 14497022040) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3211591)) (node (node (lf 12819095703) (lf 1130494775062216712) (lf 12819095703) (lf 12819095703)) (node (lf 15235326147) (lf 7305703361494888349704) (lf 15235326147) (lf 15235326147)) (lf 9076843046387410583718) (lf 94568469331996)) (node (node (lf 3288653833) (lf 138001058545686) (lf 3288653833) (lf 3288653833)) (node (lf 1663051) (lf 108861583835156) (lf 1663051) (lf 1663051)) (lf 111830139851395718072385586) (lf 7379562415175108132908))))))
set_option maxRecDepth 524288 in
private def p29062 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3aae2f185ec9d5319943348e989d4f375c30b860b01ea396c17646e78ed61b9a362c08302be062c06186dd0d893a963338e9e8d3b1b5c391869c9d47287c750c08d04b60a9a74fc50d09d93a76046825b1c593a6e6f58a248deb1d6437a4e9983820a2411e4e9789ee13b274ac28303dd3a4e3248e918ce21d5c3b587688d9b1d343664dd580d637540234e8f801e00b40ac812a9d1b2a7423c8a9a9d1719cc07080e706d53a2633980d1019a0daa345c68b0e1d3a1e1418dca8e4f1c9c27f4e7f8ce601cc03681711cfe0a9a742c66906ba0d12741c1751bd6377c6fc8015001e37d40eb4e818cce19a409681290ce6005400780a103ae39fe12d81588e331dac38c4e7d8cca223a3acc75b0eb139ee5148dd7140139e66eb8a268e131dac3844e7788362baa73ac23d154924461a789111ac939ce1ae8a2692231994739832d122139ce33288ca9ce32bac2178af69cdb19943348e6c9cdf05ec1a64e6d847608e400a80731b8139ae2c38d4e9baf05e46eb4e678cce19a47334e698cce19a400f8021136a276c733c0a1028a04aa0a4c08b0291399651185b9145d13be27789749cc7159c2fa4e6184da09bc5424e49886210b47244e5f840a298272ec0891c45396e0508dde9cb301b46e849c780ca004c01c841b083d269672c89c7134204c44d249c7827204cc4e34e599392287409b89a69caf293c0af8a089c7338e44f6815d13dd39560ad8a4102ba057c5118dd713f13936061809d0132271a6f6c21d00d637b43684e379c9a38dc4d74e538cce19945558d7d1551394606189f89c9f07e40ff897c9c9b091c1218a629c971d4c3484e47810e391c51f4e49952635f45484e47810a03b44bf4e458cce120427a8a9c9c870dec2134e4180ea0d3271fc6670cca38f66be8b069c77021c04289789c73057c0b28a1c9c6f09044d5435f8cd2185c305817506be0bbc1a64e35952615545814e338eca1a5a718c6670cca288451785551afa28b26aac5ff0ce235543a74e2f960e389c5924e2d806e0192715c7650da138a60d383709c4f10f470d4e258d3e1d8c34a4e23805a0192710c67301aa387e06781529c3b10bc2198b029c37199c27a4e19802a08f270bc28b047938566fc8a429c27199c332842f08662af46be8aba9c2316e41bb84bd0815383e6be8b0c8d0b02743424e0d8d0e01aa342c68500d51b763a986ac8d0f1ab43a986a28d0b1a14352429980d61a9c14c86870db9382e7058a3502da27b2705c16502d22852704c5b91411381e01b81d6829305246e84e058ec61aa26eacdd50d1d380e14782d103dd1ade3a486b694df29bc4be83d114e538061a7818a9bff19a41ae82d106891a1634286af018537f61a782bb068937ee0b280c29bf3050c6f04df78eca1aca6fac6730cd219941328269051637c26f9c2691be306ec11e4def887213d237ec7630df937b63b286a09bd705d433482851bd30d841a44de78d8206326f2c669069201e41a784291bc7062c0358dd50d8137863348667025119fe03682a686bf19a40ba835f069119ee04e806b0d3e1a8433d867f0d821acc0c684e50215377e0bd8dc09bbb1aa43b1868e9bb719a433281e08e831dac3a04dd78cd2199c6eb41e1851608e20ecc1d9002207826ecc4f5166d375e053812c9bab1d8c34f4dd3825e04c409989eb1386374601a80649b9f199c3328431085a37365888d7d1639372e0dc81ee9b9319cc334804d01e603bc036806f01220dc41a44dc786f20f1a6e2c0131b8700640eb47678ece19c26e0c6690cce04b21a3c43d09e90d161a38073068936fe3348665052617a403a83488dc718b41ce846c8d1b1a3437141c58386071430f468b8d161d7a6dec3251b7718b433b4db980b2109a6dbc38d084d367e318858b0c8d1b966cf86e48d131d6434486f506a536d631b8db3876a12126d8c62905f219626d4c1831b520d226d7c63f0c520bdc32c4d9d8c5236726d6c1bf003536ae1aa82cb0de31bc4370c7730dc136a603b84f29b470c846d14da7896636626d2c3210c52368e33486769b4316a42f6464b8c46192a385c75b0e151c5e3b987169b3f1dcc3aa4d9d8b3e19526cdc093054d366631485a90ca91c463b987109b2f19a418a8317056a08da6cac2a5053a01e26c9c5eb0ca9364602c81a502a9363e0e4828d046d363630986051ab1362e14482369b130e9c20f4d87882e107a393c7590eb61c9a6c2c62b0a89360e313848f088e11826c0c3151af206ec6bfc28b046d35f621b8381083535ee5cd8b9f07a62e5a18cc669063e0c626bcc669063135de19186768ad31d24357455f878a157c2b4861e9aeb19c4398875b0ed906fe0de81bf0c3d35ce21b83c29ae310e420d4d6f8caa18f41e54d6d8bda17d41438d6b888201e26b4c0a508ad196e314865a9acf01cc0d74d658cca19a44794d63812201326b0c3ef009913be4c784bd133513b6277807509d9357e30a86071abb0c9c33b4d5b8c2a181c6acc3250ced355e25f86710e2e35563b987669aa70a3411c4d51838208d26a7c6230c9214dc6a6c7570e5f1dac3974d4b8c2a352630386769a8f02ac0934d458c46165c24f864c9a87188c31a864a9a83113c228801a860b198c155832d060907de0e0828903ed34fe26a866109ca112c25f48f9892a125c47c4d3d892a125c455420d83ce0832323c6230c8d) (ReplayFast.packedGroup 6 0x1b40398a2f1d821abc3a486a50d961b540ff81fb0406272476a82a71d4208fc5318a81036e09d42f5821d00d607a42eb8a829393056c03a80730cca299c0db827500d607a4709854d0bd22b2a35ac34f152e19cc0c381e302aa056c5178ec103f607fc35687530d6a027409780731392042c08484bd14de299c563821303063b32537c0731daa3a8453f8a6303063b7c5364a2f83c601cc0ff81fb14dd2726097808303c6056c333866513921d2435786c71d82063451784f71afa13b44e6ca2d090228d24e4c18701061a4c4e689c894df3a8c51249cd8ce6061c0f18155004a273420e8afa939b008c0398a7503fe27324e4c67303c605540a980730082011c0ff81fb139229d44e6cea11579272601a80750cce19946be841b083a29bc0318dc283c73c3403a80730cca3c3c6e781e3042b3aa455741e3939a078c700817b02b608540008e690d2f030c13b8e0c842b273478781e31c0205ec0ad80730cce19a410a812b002a025c06186af0e921a94035827704f207c457b857709022ba210ac17100820854780817b042a3abc0978f0f03c639f40ad806b0d4a27243a486970dd6090c10c833515713abe13b826d15710856787817b02b608544e689c900d609dc57749c983c638040b8815b0cce1a8c35287530e921ab4061809913923bf443d49c9934e399c4e449cd82e23be210ac12f1d5239f40b8815b009e01f434b823f042a0914035869f0ec61b0477281b91d5e075a34bc07d1e1e38040bd815b00ea01444e68697079a1d94350806b090209dc13c8ae915ee15dc1e44f0f82fa2c92781c07500e61994215842f161a2cdc77bc5770bd1078e77b817d0576078c54e8f0314fe3aa45598e7d00ea01cc3338665041207bc59a80190666106c59b85b916313bde77b8f0d83c62a5a785c01f004226b473389d09c93199c3328e489b9f10d42188dcf0bd215dc5834f0784fe2ada77bc2bb1c0201cc77b8f071b963c26333866514ea35f42408a729e0f3bdc15d8e0100ea01cc333866503de07d400c841b04122c6c2b6848116053bde75482bb1c0239f40398ef70b723c0c531820903ea2ad42b6848115513c0e0398dca9def0aec700807303de07d40dc84811dda2c44541856d04122ce2776c577066629cc1048b0e9dd70f441dd4e7f8a9a07c2700cdd714190cce03a80730cca159c2f441e39cfa05c40be817b1bae056c33386170c1619a40f182f31cfe0ccc4f78a01142a020c13d8eeb1dee380403589a30d3e007c3b1869503f627cc76389f91dda04ac09780510432227277bcdd7066607fc4fd433382e201041998ef71e03020c71d8a429def0ccc73f8dd702f6185c30581e305e639f40b8817d02b601d403981ff03f62b1c5218a671dc61d2477e8f049dd310d46e743339cfa05ec0fd820306663ba45368ef315e93ba6039833302e207ec1018ef91cfe375c0bd86170c16078c1798e7d02fa056c03a8ee9036e3b8c3a48f051dee16e47818f011d4229fa77bc17102fa296c77e8b370bd62cd252dcef714b53c1633388ba9e0705c40fd8ef91cfa01cc03a815b02fa39fc7748ee30e9206dc33386650b723c047788b189e0309ec73f8dd702f6185c30581e305e605c40ad86670cca10d403588bb0d461d4c36481e90aaa3bf477fca4f1afa293277ec6c70d5e056c33386690186025c272812b025e0632774cefd14f10cce0b881fb1df20d3c77483331dfa298c1508e6c9dfb3b1c5574efb94823b1c51e4ef98106294a199c27b1cfe39f40be815b00ea01cc77187490dd60cca77bc5eb14b93ba673f8e7d02e205f40bd815b00ea01cc3338669149229b40418ec7154a3b8c3a486af0d8e030c0c580971dd139fe0bd8e7f1deb0b0c5774ef39d8e2a9403a80730cce199475085eb15ee16e45758ef19c86106a73fc17b1bae3bc40ff8e7e9de3375c70089a3003e05f450a8eeb02f6280413d817113de020c0ad807300d61a7c3b186c10d2a01b433386691dda04ac097818b00a23bbe1a7823f054d3bb66eb817113de02844e2813900a538066eb817d142a3bac0bd8a0104f605c44f7808302b601ac34f87630d82399c0fd89f31c023a72775c6670cca10b42188a091afa281a774c12f02553b9e216806a9cff2ae416189fa9c0304bc0b88dd702b627cc4f78e011cfd3b960ad806d00e619cc1338a3d1c020a9a771c275036e199435286cb00d607a42a685d70bd2373c59b4ee18cd20a147374edf813a059418182c302123b0436e86b49dbb244446a4df18e461b5a533c6650cd2299c6f88aa09db70b4c7424ed9850e17a2763c1bb1d8d3b5e0ec81dd0e0706ec13246ef8dde1c0a76ac6650cd2094c11c46ed8dda1c8c35c4e259c4a01aa769c03704aa3b460dd81d69d9f0a1c2f64e4d8cce19a472680c3012e04aa766caa106062ae2765c6f506b13b2604682a69d8f1994334824f04753b16097818a9c0706e47014ec3860604224e6c07d1d85268600f8021139a268474e89d69d8701440238e4b9c961a62760c09d01853afe181821a8983135422584e509813af627289509d73024c75c4ebb8cd205ec14283489d7305c46e080151bae185c3058deb05e60a0c0f88eab00f13ade03182669d6b19cc333866905060a9c036808d02523ace6e080a102b13ac614b83589d5f19cc3338669001e00ec01b812b025a05c40ac4ead8b0a)) (q (ReplayFast.packedGroup 6 0x28fc5468a9314d62a1a533c07303fe07ec5334a6b86a212f44814a6183c6287a15ec6a903c60af450fca2103fe2892354c4350daa078c0ad80750cce19943548e7d1442287c5118e6500d616e46be841b0d4638c4516837306f61d4c51587011dd5287e0f18ec703f6287a354c29902e60af43548a3f03f63bea354c4350daa056c03586a30ea61c0415e84b90d3e1d8c34a829902e6078c03986650cd2298453584bd155608e476a823f0d5226ea535c29902e62abc0f180730ce6199c76a8ec702aa1f1409981fb13552986339866715262a1425e8ed502aa26b409987c4897301d403986670cca19a41ff841b00320dcc1bd823d154e2a144538e52857b10d436a815b00d61a943a486eb0d421d94382829902fe199c309860b0cca0af46be85830971229e2aa8eea89730a640bf843502b601ac35087650e0a1a943a486eb057a19a4577830311de38fc204c555152d0af621a815b057a2bac25e82c58b72102215ec6670cba1994334830311ce0cd447984bd097612e42db85b11526259c16282bd1aa91a1633386650cd21a1452446d5853205cc77c4685949e0c0c2dc84bd11c90a6614c8a0c8baf0a640c08a0c8533185c30580c10bae0a6436a868506560bcc45349d18cce199421784331dfd229e0f18a3103f607fc1618669114e290c77d89c986062272453c1fb03fe0b0c03989c90606299c4e88367114d27465518ec714d51a1614c85d7018201cc57a89d10d0a29240ff81fb04062b3c55c836714c11a1603980c10bae2bd44e8829906be1a1252dc2a11bb51a160f18a1d02b607fc0fd8203148e290c77d86851d091b562eb80c103c601cc36a8af514b628a41af8a1c95eb05dc0c18a4894b71b541a782990bae03040ad80730cd227440ff81fb040629841af834514863bec342c2bb1df209d452d84350d0929860ad806d00e62a0455c8a6d15ea0a9c7638ea10bd63bcc11f8aa5136a2bdc13a807d086a37b23a8c76b0ea217fa4e8caf306be296236ac34f0532175c06081e30c2e182c19582f313a2298459282c304f6056c036807302ee3b0435787490daa07fc0fd8a431df60a9c0db83031b9f08fc10d4a61946a05dc50e49d1858639a419580c103c6138c0c28f051392041c3d0819509ca230a4e4c66911390a662eb80c103c601cc33386170c1619945108a3f06be05dc1798a8d153a0a6435a84bd152635f42408a908d6b199c3348f05065a239a14cc5d7147e05dc54e8e4900e603041af8a8d03c628840ad80750cce199433486b5150a08f411c8019047e106c54984bd0d960a84543808504e20a62365c66712051ad62eb8a3f00e603041af8a8d03c62884334830311ae01cc06085d7147e0d7c546827702ee2a7472481930d6a2a1c1b38a8a8d6b056c0368085053208fc1218241135a38b453045d793a21ad454b81830bae1b2c4e486c70e921a94041815b03fe0794563806b090210b454dce3f1579275e0ff8ac09393056c041818b031e19a42eb82bb068a19cc0c386cb06e2060c0f181ff144a2b1c09884f913ae03ac56249b3847e3962365c5d705763a1456c45d78306020c0f1815b00ea01cc0ff86cb1cfa07ec5128a1f1d8e288c77187490d8e289c0c5835d025e175a365c15b03fe020c04e8ec10d8a1abc09781330e92175c35286cb03f627241ae89b31d3a29aa4e8caef02b62a6c4e886b5030e01cc33986650cd209ec0fd8dcf047239a404e8ec10d8a1ab409781330ea6175c374836d065e0c0c4d78e9d14c539a60f18a309b9f274454d81fb03fe1ad40c381e30ce6373c5128a1f04b6055415085d69b9f061c339809d0d8a04bc2eb8dc385420db24e8ca9b030e03040f181850d6a056c0398a21151a02747608dc30d8a1ab44d6812f02621d4c4e886e91cb2373c54282771c030c0c1974a9b830e03040f181850d6a020c0ad80731dea28845468a8b1b8626b4700812f0262274472c823f1b9e2a1413b83031cd23a7453080eb004606d454d821b0da61b443a987650d221b0c0238493031d39a60f18a21151a2a14181867306da384e33488d69b9f3b5412a8dce9c03370c4d681e31442020c0ad80730cca19a45178303150a08f476a81bb1b9f397c5434dc383c6288435a808302b601cc33286690266062c51786c706061d24542869b047208fc00f8050945f027453781088d6b19a41a786b505760d1477a8a2e950301cc3328669036206dc73a4a6f8cce1acc3b286c3146f3a5c0c64a2f869e19a435a82bb068a020c0c381e302b619cc5108a8d013a0cb45458a2f025e054c08480b901d61acc4718a9b0eca1b0c246818c945f078c51081870cd21e94098818913a223a4075850c8d6b0d3c35a85d7152d1aa600f8dce8baf078c03a86670cca28bc0ff85d7144a39f40fd8a1f1d8e080c51b85eb14723bc473245d782b607fc0418ec10d5e1d2435286cb0bae07ec4e445d782b63b0435787490d521d8c34a8a2f14de020c036807303f6080c153823f1c02175c13e8dc30bd62ad47638a809c0301cc33286690362000c11e89af1b9f04cc02845d78d4a056c03586cb00ea01cc33386650cd207a42a685e91b86175c4a688f3020e1f526e1cab71d8e2a0a537c15b1d821abc3a486d50d961a94041807500da01cc33281b704ea01ac0f4854d054e17a411f821d04363b8c2eb830303062bda517c08302b6) (ReplayFast.packedGroup 6 0x1cc3338665083616d41bd8ae6820711fc081821d030e05cc4e3c17511ae26962408a00843b08740c189a4936f09e452549a5843a05fc35482991bfe27fc2408ade843b04bc23f843106661aa414c8ea902b62a9457b8a4904f204c4099806b13b626d43508e9d1cb21d94536823f0cfa1b4410e447f88620ccc35482991d52056c19588d900d61a843b286b30da2268423f817302ee271c4db8dd50212292c003809b013a086c4e2823f134a05244f982451345375614c8ea906062aba4e3c6670cd2239c1818a4a936f04bc14c8ea90862056c19988d900d6268423f817702e61a943a486eb0d421d9436886b30d52041c52589b71baa392470e89c7047e086c73481b513e5271e03a806d0cce19944e34e1d9c3a12044d14e499d52236474382bb0669375602781371c3a12044e249b780e601b40ad82991d521aa4218833311b201ac4d0847f02e605dc5258e490d421d94368832b00ea199c33289a51baa3a8c734823f1cb226dc73bce7f084539a610d821f036a2a0c53f85b91e11375614c83331d5210c40ad88d900d6268423f801f1baa0f540728b209bab0a64754843102b60ccc46c8dd4949727e44eec4811565269630b860b1d0e038c17649a188620ccc14c81e300ea01cc33386651bda106c2da837b145511fe4b4847f05323aa4218815b0666236403586a10eca1b44359830302120024003809d043608fc73483d516422834069809b13c911fe0f182991d5210c40ad833311b201ac35087650da21acc354806d00e604bc23f89a1134a26cc1818e490222001c04d821b13ba08fc51ec03900c926ce520813113a5268623f812f05323aa4218815b0666236403586a10eca1b4435986a900da25a41818e77022228f40038e97043608fc03289be92d3085414c447f825e0a64754843102b60ccc46c806b0d421d9436886a9052a041c73b8a3d08fe000c01189a114c626ac4d9821a88ff292c27b8509030211fc52984d902622714225896888ff292c284818109ee0a64754833311b210c40ad806b0d421d9436881070d5239dc51e84d9025e3a8c23f8a5312d30a64754843102b60ccc46c806b0d461d4c356869f0ec61b0432e8ec1031e0aec4888b2d155e25a4766c5b10b6e0afa525c66709da292a751c9f9134627cc72c8dcf836a373a51ec133148228f40da82450435292e199843103c60a64754815b11b201ac0838105025e1a843b286d10cfa0cac03a86030cce199430a8185149604c409989e5013e3a5c0698ea308da0e5c20d801b084606c472c800d047e0ddc10d8aaa9d47027c05f4e9785323aa419988d908621aa40ad806d00e600f401a89af1c9226da525c2991d520ccc46c832b08621aa40ad807500da01cc333866514ba290452c8e490d0a292c73fc37b083539de09782990762078c03986130c1606e474e81f1134a15e401d8e758b320772734c2991d5210c40ad833311b201ac35287490dd61a8c3a987010d5201b403983bb0a9a39960fa82a705760d3c1974e4980d61a943a486eb0d461d4c38086a10eca1b441e88375077615340f881f503620aec10d8eef065d38b61a782a69c3b28544f489c1013a04dc0844e0f890228226f6c2991d52078c580ce7d1cca28e257dc5b9081529860f182991d52288c0ad8a6093a30a647548a4103c6288c0ad8673135e055409989d1156629860c089f91d8228bc196818a93a3199c25e87c491b309dc78345b58d461d4c380837300320f4473f83ba8a630aec0f74431866610cc596433387621aa414c8ea903c6056c03a80410c06199c30986650cd20ccc2da843108562c945578a3116522c540bb818303020f5c20d8a5315de28341bd830307ee151457d8427145e236409785311d3a29e22dac29906662ca42da80750cca01cc2f4854d05323aa433383d713a2298458083bb09020dcc1bb841b141205cc5274b0182b61c043a986a300d609dc5574a6194c22b260bb8b2494c3294c4e8c9d10b6a1aa40f182991d52056c5928aaf146206041818a0d041228bc53c812f02663a744df49d1830e0a640f185b506561aa42718185041229e456c82d71d0d16d62da8aef0d520a646ff8175148d235e57a8af302ea29622dac5b503062bba2dac6a9053216d45798dff15bd16d6577817f0902061c354829903c606142d7cdff13fd120e2dc84068807199477b400b84ee0c0c004800b0222100c110447d803207ba21ac30311ad0b1e21786670cca274421a8a60857f0b1c15f8d548603027425e85b50b5e044408584e706021374241847d1aa92986219817714c12aee6be8b18843b0a647548aa500ea199c3328023036a003410e83730b7239da354c6a90be12a9e70e8b1108562c72535caf303022802354c6a90531299e34f806a8dab0d4418187f88d530ccc2fa45d79d5e09c4552429985322a5a15ecac90aca2aea14cc1ff04060a6456085eb16510a6614c817f057a12e625c827d04fe2a3225cca9f04f62bda15ecb2d0daa0a640bf85d703c6199c33282bd153a2bcc51a84b915660c0c354842f086629867078b188d5312e455981b702b601d4333866500d61a8435187650ea61b4438082210b722c646be841b161a0dcc1bd85551dd62c0225cc0730cca19a411e81bb03f629fa15ec6d5053205cc0bf815b0ce6199c21a86a906da0af4530806b0d461d4c38084b914ce))) (q (q (ReplayFast.packedGroup 6 0x2acc55b8301129904465038aa915d2002604e83030221001603481030532056c03a80730cce19943348005030606042db847f00120afc6be82c70b5e1acc3b286a10b7601aa2d7c10b021a02741818a00858f01cc03a82990206060c2db8ea902b616cc2da806a801311fc002818300d2040c33386650cd204bc00482c70b5e35f42ddc47d1ce116be71f8aa6858f04bc004847f00e601d414c8103000a060c2db818100d21aa40ad806d0cce199403586a10eca1acc3688705058e08846be82c5858a027408884e786062bba162ca011412002c57d422195d20c0c342400988fe01cc03a8299020600140c185b703023aa42d9867a800b0a64754800508fe01cc03a81030b6e2cb413c86a91bfe2a8a002c47f05321aa408189a100d2078c754815b00d600246ff8b2d058a088433286671afa056c03586a10eca1c1434f87630d1e01a40028afb15a9001603a8373000a0f0c1e68046858b040c569422185323aa455140098d4a1d2439086a10eca1c1436886b302b6199c3328185044204340858009058a0c0c5748af71afa2bec57542c58d421d9438284051ca508860ad806d0cce199411082c709762ba46be82c515d512ee333866908fb0c0c47342c794ba2bdc6e98303047e0444003821a8443199c52089b31566139c0c48e89120501a608182991d52056c03a80730cce1994034817302ea05dc19985b7043a2684181806b0d421a943b287490d661b4438286eb08fe08846be82c7066211f404e810888fb0c0c32e84d909062c644b384bb1aca3b3419a4331942a12f450442c7966e12f42d742219d52087418186670cca2c3425e8b03066a106c15d847c80d3040c14c815b00ea01cc33386650662060c0c080690b6e08842dd82bf1afa100c73883030d0228bc1634681943610bc50442bf8302060c08182991d52056c5268a6f057d16ee7548aa9080616ca2dbc5b704ee09e4574840315ed16de7548aa51552100c46c422180d20cc40c0818302060a64754815b00ea01cc333866500d61a843b286b30da20afc6be84030b6a16dc0848007013a08847048a1a8b6f0cc403485b50d3e1d8c360818302b6199c1818a37149116d635187530d5a1a7c3b186c103060a647548aa514c2290215fca0715522ba404e8ec280d30afc23f8069058f0b1c52e406985323aa408185b300d20414083812f0d5201d40988133165a10bc71f89e113762c0c74e8e5914ea08fc01181b504361b4c3a986810d2200340238373079a0f0a2d9ce53085e2ada15fc33103060a6475485b5057e16c646c8a4a857f0cc40c181810b6a041c09781030d52056c333866500d61a7c35086a30ec61d943a986c10d661b4438286ad0cf61a146be82bf14ba2bd452784838016120a15fc4d9020e04bc0c0818302061aa414c8ea902b6199c32e81310266268c760844b057613b427b818f0b6616ec2d885b70b722bac4b382be8b77244457745b3857619744b58af70b5e24442dd85b3057d268e4e289a31d3a3a8a342c12f149a04c409989df13723a7472c8dcf14e519ee14c8ea902b601ac35187530d5a1a7c3b186c102061aa40398aa51552394c4fc89d11d3a3b0453182bb041207d42b68ab48b6b04bc08186a9053201d403986650bd2100c526813313723a7477643318206078c14c8ea902b619a410e89a1066206142da8b2d04f201ac34f86a30ec61d4c36086ad0d0a19ec50a89f314b119ee34282991d52040c10e83310b6a2cb413c89a102b6199c33284bd136e35f4527867b141126de081815b149a19ec503468585323aa408189a102b6087419885b5165a09e403586a10eca1b443338665025e041c4db8685161926de083866909ca142447445b58d520a640f181851bfe040c03a807308062b4a198c29902062684754821d02b605fc199830304ee01ac2da86a10eca1acc3688109000e086c11f815b00d61a943a486eb0d5201b40398e2d0661268603a80730cce19942188ee9161a3c0c55d45b5825e0a647548103043a05fc19982770606056c333866500d61a8435287650e921b44375847f0b6a2c3459b868594b235f40988133163227a44e085b91cb208fc10f45b5866609dc18186670cca12f42d783310b6a29346be86848b6b19a4098818911d2141c06f80d313b116be33386651b9911fe081829900ea01cc218c403160d0cce333866515d22bcc6be84bd15d5087672984bd1565040e0f182991d52056c1998431020628e451189a104f201aa081c6670b5e040c33488e70b5e040c4ed847f02b608742da818315ea28bc50045b593b610c4199815b0b6a291c03545b5843a16bc2da421d8b5e041410e45af93b611fc0c389c68207040c4ed847f08620ccc14c8ea902b6280c2d7806b1baa26da2d7c9db08fe1aa414c815b0d421d94359810b013a16bc5004a038206276c23f843106660a64754815b140601ac5238dd58306292e552827915ed291e14c8ea9136f26dc5964a0388fe056c333869f0ec61b042da8a3715e916d635187530d5a1a7c3b186c113b61aa414c81e302b619a40c28dff148e16d44f9c18b1bfa3b022dac9db08620a6403a80730cce199450a84bd1412106c2da837b1405276e23f843106660a64754815b018205fc5358aa515ee09e403586a10eca1c144ed8e1115d5276e14c8ea90862056c23f833315ee2a9413c806b00ea) (ReplayFast.packedGroup 6 0x23224e3caef050e033400286730cce19a44f480cd13ae033422089c5087e10a44ef8287000a199c33489c7145a09dc6eb812d00d6281c04b86a30ea61ab406189db05862a424f9c27b150927a651889d99bc204b405089d900f1277e0668005010601f452989bf1bf228c24edc0cd000a199c3348a2d1bae04b45038015012e030c15d8e9493b3023404981588dfb1bf434749d7946211f44e8cdd7090228324e3c0cd000a199c3328669145a2aa470c812c938b05ac0b78a151bae28d24a4ca8d165a199c309860b0cca160c574855512911b2e1a888d08d6b1ad43654409960e35f458a40cd819a10242f8496b9afa160a204c96b019a00143348293069a271454b82e10e422834204848108f925ae577896b042a2a5c4e2c1ff019a2b024dcc30305862252390c6650e4126de563848113f509ce1398b2c936b398413a8a8693672abc4d5c4bb15dd229e5968409887e2c1a066c8a70812033223ec4411649033657780cd0cce19a423e8215114d268e333866911cd26861bb840492d7033425d48a792d619a41428005114d25ae57780cd0cce19a454b88e706062abc76381fb14f125a63b2870492cf0a0403c496585021994334823912230a8c03c49039d3a108a479c555129523c64da833315492386199842291bb23742a98a9d090227da46ecb350902286215ec665052617a42fa85850aca0af40f4c1ff152103360f48667000a033427a48db8cce199420d40cd83d211042f8800500ee19a40668aef114f0d241ae8ad884ff16e4479427384e609f454340cd83d20014066827e8dff0b0c369c5b9113509fe2718e2e819b07a413f808300fa26fc0428ac10da60c0c03d80050082199c309860b0cd20ec406684f111aa153c37f8b2d0b06294c54b841d0a06155445383f511b523561418078819b07a421c80cc8dff0ec42a785db962a2cb42dc85da8da726fc1998aae8a9f184c30586650da5033613f807d010a020c03381e90c06199c33286690c2a1aa458a8ac114a626fc1bb8333155e0c0c2dc84830eca1bfc02283bb11ba153c59484ed0b52140c4788b2108f6124450688e1019a11ba241c6b30da21c1424145db8762184c30586650cd2176c54b472185221c82453c3d507a22bfa13fc66703d200146f7827e8cf7106c1bd82830cf601e213fc1e9000a199c13f842909e9100e14884028e970d4446a46d589ea10f42208b1084ff09fc13b816700d61a843b286b30da21c1436a8b150907059c24147219cc617a2369c2870bd217ac2bf46a988822cb213fc1e904fe199c0028dee84ff07a400286a90da6085413f42c5800a386a13fc6d504fe059c0f48aaf058a001433389d7150e1c8403b84f48e431994334823d0376397a162c06b03d20014332866905023b1c1998239047a08fc0d882c51c4e1a7c3b186950cba26e2162c06b0d421d9433e869f0ec61a54390802303f62a4c4d6837705891c8635087650cfa1a7c3b1869514ea26ac1bb801f058b0b1402846d583d21aa459646d39c4e2a9a364c27104f62a1a354c667000a1a42353c6670d23110427a41e983d22c922edc5830b771554476433385023b52162c105001907a616285f1058a16ec15f81e906662bbc204cdff15b10cce0b483030b6e0ccc03e89bf0106294c33286671afa0104334804511be10741fa80f115b10cce13b8ee900d61a9c391874b0d4a1d243758b2d066a0aec2ed854d03e907a62dd82bf058a07a42048333010a2bbc1428ac086670b1415f85bb03d21024333866500ee106c1bd837304d63ba40b4806b0d461d4c3808333050a17c2199c2c5165a0ccc54688a715cd102633386650c1635f430985830cd20c0c71f8b2d081223ba0f4c69103d2020c0428aef158237ac52941e9858a3ba40b485bb0d222cb413c806b0d461d4c36486650cce0afc6be8b0704f200143348a9715de06dc2aa834d057607a2348c2c50c16199433382bf1afa184c2c185bb0cd20c0c596869111dd19ee04684268b77001433485bb0cf63aa410e8aa5051e0d34170848113f119ee2dd8aaf0cf60a2c1408a8d0d0b07fc55c467b955e0b1459680050cd21a1433d84b904e609f41a48a8706ba2a2a33dc6650cd208e411f8ee902d201ac34f87630d2a19ea348ca970aaa2c1a2ddc5bb155e0a0416285f08b771a1410a85ba8d0b021403e8aaf15823b544df45bb858a0cac25c86651dd205a4334806b0d3e1d8c34a8b2d0b7608e411f867b8be23b544df865d803e01522ddc2c51dd205a419584b900d61a9c391874b043a2a142aa85da8b6f0a0c2f845b5850217c2162c2c5164916ce042807d13610b161628291050e16be4eb8a9689cf17d455e856708ff07fc54942c5800a199c33282bf0876106c2f4801900260dec1628078860326ec13282c784861b52162c42700b602342fa85670b32076c53c81fb152d0afe25e8b1483c709043f64103851a08f2002c1e31462040c333866911ce00140ba84e712d1040e0818e3f162a001425e8ac885332cdc2408a1a820700140bb817300d32834004c4811649001677c829903c601d403986670cca040c0028a2d1afa100c6f6400582060a64754815b00ea01cc034800502e605d40bb85b7134201ac35086a50eca1d2435986d10e0a1c8408884030cca199c0888d7d057e0b1450d800915ed0afe333865d0cca25945528e5313f2)) (q (ReplayFast.packedGroup 6 0x229c6f5868683d301a400286670cca19a40f48a351bae04b400b841b00ee10e41a4834d06be0d3c15d816283d301a400286670cca19a41b9812d002a385c333866906e60014096800f002a375c0f480691cfa09bc59689b704e637e46fa87ed03ae38da139c0cd1cfa39542dc8e5684df01a40028dd70cce19a41498349069a0d7c1a782bb0d22058e3338669000a04b404b8de1025e375c06681630d8a05b452c416393de058c50a426b8882153a066c26b13be09cc162806904d6277c13980050cd20a3c1a682e105760d241a78ea90cce37ac0668de1025a09bc4e8812f012e10ec51b827916590336002806913be0334139c26b000a199c332866903d20dcc0968017083601dc214843b04e60a621b9c1e90b5d09ae034826b000a19a4147834d05a20d243398a351bc20dcc0cf837086e719a451a800500d20d340208deb1d4d09be3338669000a04b404b80151bc204bc034828f069a0b846f589d100e210a46f2806b081227ba066c669051e0d3416880cd144d09ae03486170c1609ac1378dd70b660af675d8ee106ba0bba137c085010601a40668e9b143909ae03480050cce185c30586650cd20af41358349069a0d3c15d826f1bae3784096835f05de04bc00a809706ba08f44da8a3684df19a4034800504d60d240668a2104de39cc51242bd80d2001433386650cd228d409680151c2e07a473e837308fe10a403481e90cca0a4c2f482bd0856139a23fce7d03d201a451a829905160a4c1b9c9b7165a19ec2dc847e8533199c3348005025a025c6f0812f1bae01a41a4834d06be0d3c15d806b0d3e1a8c3b187530d821ab40c580c313dd07a603480cd000a185c3058669050a0d241a6835d1cf20bba034c0cd000a199c332866903d228a46eb812d002e0a645758d7d083601a45744299819a07a473d8a290cce19a4002812d012e00541b985b31cfa0a645468ea9154a175c2dc8b2d052214c4342816d15e61a1e22087208d0b10240354531885210ac2018ae888131a8c3a986ad0a62030a14cc3730d0a07a61b9829903d20b162f8843b0e4107a61b986650cce0a646be83ff058a07a454d42c58532199433380050cd228d46eb812d002e106c034c43900d10a6673e8409058a3aa44538dd7143210241628ea9114e199c3348005025a028404b8017002a0dcc2d98dd711b20a643438b0314122784010896500d610a477484f51631259634f86a30ec61d4c34786ad008e030c1e682bb12c91a1e20482c51d52229c3338669000a04b40508097002e00541b985b31bae39f44db88d905321a1c0358429085a10bc6ec46879cfa3aa434f86a30ec61d4c34786ad0d0e16e455489d31ca2008415d8047079a25960f7807707851a1e34f87630d1e27ac5888021008e082c1e68b390ada0f1a162c29906e6033400286670b5e375c162816b138a0d1c50342c586e60a64162847f15350b1620484b906e616bc6eb85b30cce19a4002812d002a025c34382c512ca26b62178b2c92cb39b411f86670cd2001409680971bc204bc2d98dd700d61a7c35187630ea61a54356896503fe3c2c02889ad04aa397a4b2c9fb13d22a1a162c9d9058a270a14cc40912ca3aa414c8667000a28bc27a49f786a2062a14cc8a71bae39f452389c713ba16e414c49c79406286a4dbcabd154216e45654965819a25944e28a2f138d25961b98409097216bc3338669000a04b404b80151bae16cc34384f5081212e41b985af1bae16cc3338669000a04b400a80970d0e25941b985af1bae07fc4db46878cca19a403b823d0d0d16be0668a1e881316bc1b987210811271e06680050cce13d44e245b3800a020c0428e150b65259672289f68cf72a840ff8a848b5f0dcc33480770cce001451a812d002a10240f885670b5d175e75785d7154116be594820b158110262d7837395de271c00286670cca10241b98ea90506274433d88a686e7102406680050cce1994334837312ca35f420d8a2d002e04b24b2c373138e12e420480050cce185c30589651bae274417984f5050219a46eb80cd1cfa27144e189d91ca62a4c50482c3113a086414d87f693b3199c3348005025a025c6eb8e7d085e16e454289f90586030c35787490d4a01ac041807d148237e44d749c3819a27143338669000a04b404b8dd7166e288c77486af0e921a944e1806a92cb00144b288a686e71024002866709ea0dca4ebc5b9155d0dce4e384b90812033400286670cca27144eb83ff0836005c1b9837b1b8228ac51c8e3107a210cc1dd87010ea61a8c4ef806a93af182c4e384091cfa001430b8a351bae2744179828113ae27642dc8a479c1e2c624eccdd70531270e041807d1385274633986670cd22762453c0cd1601102673e86670cca27447548a47114e2abc2dc8408948f28d46eb8a2f00d128de4fc86c5148128d60668a3093a3033451789c500ee271c00286670cca19a425c89d11462375c0968015012e08f471e89df0d0d28be03b80cd1cfa001433386650cd21aa421c8a31162a04b42dc8015047a2aba4e8c0cd1462274459249d78c16184c1d8858313b6275a343c4291cfa1a1c03586a30ea61ab451185b9152627a45044a23943627a454f468788522a144fc82c300d61a1c7284a1982d6286c5048a038b7227e24f4c2c30185270e52e8df91385276e55b85551509275e54289f90586) (ReplayFast.packedGroup 6 0x144c084ef0975087633986650cd237cc11c41b7843a06dc2f842bf800a1994334899f130225e42dc83030e9506de00282bf036e0cc413fc67d131d06de339821d0cca06dc1468669047208f40dd8269057e022c03a85e906021a9c13f43318ce6087433281b7051a19a411c823d037609a415f808b00f2110427385af0cd20a34332823d037609fa15fc1b70cd20a34332823d0376087415f8a93157a07e453a42bf843a19940db828d0cd208f40dd8011057e01b403a85e906021a1413f4301802200143428982857f19cc332828d0cd208e411e81bb04d2001415f844100f2022413f8982857f2b0413f8a970ce60db430b860b06020bcc35a84bd057d0c0615f84bd01b60cc215fc1f914fd09fe0028e4f12fd06de10e86170c1606dc13f8a9315560afc0b982f306e6282215fcabd000a263c332807500e617a4036867306da293c18086cb04022c6a13fc665036e01d403985e900da087413f817302ee108c35486a7057d1aa6036800513022a8454286cb04022ad213fc665036e01d403985e900da087433986170c160db4354818105e6108c13f83030d4e0014334897f130625e44b983510586224a365c02d0cf51aa6339821d06da16cc16386a7805a1a162fa867b8b4201320dbc21d000a06dc4c7867b0cfb03b456a467b95560c0c55e867306da293c1a88e1286032aac55e86730cd20c022edc67301da0da2273c0051306139c56345bb8d4a01aa163c6730cd209940aa85bb0606176c33d84bd14b20b1c4e0467b8cce19a446887fb06a2090c4d345db8cce19a452189b1158e04cc25e87a28b77199c55089af14822acc0998351097a1ea22d9c0050cce19a44c0898312f213bc18186ca836f058c0db85b301da2a2a2d9c1b7150a0c0c10e8a870ce6199c334836d147e0d4446884bd0d222a720dbc21d02c606dc35385af964a139e25e80ed066319cc30b860b05d60da435a41b7843a058c364866708461a440448167155e0c0c0db85af0d421d9435986d1043608fc71184e7025e0434084809d066116be5608a53164a021c77344e7811219cc23fce1f1c45087610e8a3088fb072c00d44098b723b720f4caaf03d22c921b9c2c30cd2272210ec21d0846107c01c816307ca358a13fc17700da00143338981005a13b40268273895e143210ec21d02b601d42a78aa7097209cc5758a8d165a2ba4540837704fe280404e83730b722a944788ec714da00a4006867d0eca1a84035848100fe235a1b9c60b151a01d42a78b2d15d2155400289890c26160c33986650cd2252447684bd020e2bcc3e88acf02ee0d7e073815284ff2a3403a854f165a2ba42aa860b0c26160c3398667018205cc5358a49097a25242dc8aa511e20ccc09981550f8109ce58a821d00ea153c30586130b06185c13982f308460ccc596827f152e0b0c1af830313f109fe332866904fe0c0c369429987de107a139c21d00ea153c33986170c1605cc0c0827301b60bac1b586b5097a2c9213cc3e9009909ce30586130b060014333897f133e263427788f2843b238410e426f9c4a015210ec27304de28c410e827915de185c30582f30cd20c0c14c8a9314120b0c44e429986060ec430b860b05e6199c3328669053210241b988e5138e16e41618a9e86e70ec414c866709ea0dca204c43d09760dce25e833105862a7214cc3030cce19943348895113612f42dc86d5166d09e610e826f1462001413c898915d62cb42dc8949097a2bcc56780f301da3a9213cc60b04de184c2c1821d1462185c13982f30cd20c0c13c8a9314122c7471a82c3113109e610e826f1462185c305827305e609e414c8e1a86bf199433482c3140e286c4e385ba85330c0c14c835f152e0b0c506435f80e2182c30985830cca19a444d88990b722a7c58885530846107c59c802d1ac10a6600286650cd225fc4b986ff133d08761378a310c2e182c13982f30cce2a9454289f9058609fc1d883470cce087445d427f8c26182c554858313b62322137c273000a0a1c137897501220a644f6826b139909be139827f04de10fc7138287057e0b16048807884df09ac1378ae9134a2bca137c26f0a9d0afe30b860b05e60014333866912fe25cc4c484ef137109fe14380051302024413f8299887e01e213fc9f904d62774554427384e628c213cc3030cca19a413f81e9166d09ce557827304f20a6406d8ad48533182c1398613155e09e414c8e270b06138c3328669057e2a345748b2d0aaa16e44a488ed020e38843e842bf8606176c7174299962a2c9425e89b284f3001433386130c161994334897f1312263c4cf83030b7223942778e270b0616ec4c6427394622abc139854f1c4e09e4002899b01b62b7a13cc2bf135509ce5578aef04df2c5423e81e9860612f44d14163800a264a066c0cd04ee09d454640cd93e62a92034c4bd15bd0016334800500d203340f4828f06920d341a782bb05c209bc1398deb1c72058c21c89d084e709bc16281e884df01a40f480050cd20a3c1a682d106923aa4339826f04e60dc46fc8df504f21fb47418e3684f307a403482730be20014137828f1bc219a41a48673069a0b441b881a300f2110417080cd13f605b4563427384de01a40f480050cd20a3c1a682e105760d241a78ea91bd6274413986a902c509be03481e9000a19a4147834d05c23aa40668e391c16)))) (q (q (q (ReplayFast.packedGroup 6 0x5f414c812f042a02644f2429982d639341618e8c84f3199c3348de1025a04bc04b8214844301ac560808714a508560b5869f0d461d8c3a986c10d5a030c1618a87147e391c4fb41e99bae27bc4fd8161010e0d44035869f0ec61b040c7818b142213e40978a1502fa3782088c6b51cfa10043648dd7000a199c334897f130638ec4b98979058605ac1a8806b0d3e1a8c3b187530d821ab4033896f01423b1409540678132030a004c0670506002c00286670cd200240b88093025a00540078e9503e23ae433d899280132bbc56c800b00ce044474a80151b8205f46eb8e7d02c603cc03a800914122c5c23c8b1880133aa410a8dd705060022088cb1502c60244005827f009a07a4088421593ae2cb20f4c1630016019c079850d05ea039c15d81010cce13b44e281e900ce09dc10a41e98cce14346eb840309da08841418eb503d209e403a8009941a0024218427980c637820f4cdd70ce605642d78a0d1c1a3932033c00b00ce06de0b88df908450336002898680cf2bbc0058dd70c2e182c179816300ce12e473e86730cce199433480cd1cda0ccc140823d047e005409581591d16039c0db40cd8016375c30b860b05e6058c03384b9019a07a43098617039617b4048827f009a375c309861504f20fc41f780f90716028400d427f805e09fa0f4c163012200c40f485ec84ff19cc33386691d1d03360b180e7019a02441af4111853217b2066c67302b237840ad8e7d1bae19cc33386690b5e05640958097019a2a4c5278a0913c226ec16181390f4103364e389ad00d61a8c3a986ad01860b0c54285b9153d019e47082870016375c30b860b05e6058c0488673019a019c088836b054e099c733802d01f209ae026821f87da107a088c1630c06182c07981111b260bf2088c34f02c6184c30b81cb01222abc6eb81011cfa180c211802d009a0a842f5841f0a8e0f941c9826b0036271404b8a0d0222184c305857f01861ab43a986e9065e08643f987f111ba162458740678016375c30b860b05e6058c0488287019a39f4339806706d60a9c750823f036f2b542d786b5080227fc0b581b7000209bc4df406782c600c46b1860b01e6019c6cc82fc836f01ac35187530d5a030c088c2c3152d019e0188d630c06184c74080750bd6153c1f282a10a8a0762005ca3100ce2b3c03384bb0015019e0338111001606dc30b860b043e09fc07680d505da0cc41808ae486630a4430b860b05da398c0fa427f8016087c08885da843f019c1818111001606dc75480050ce6199c33489830be209fc19888d1052e1fec13081b9043d0cc6002868709dd09fe0db821f00223aa4211808b000a260c33986670cd20a4410f81b912fa098412080650ff6064c6b584ee843f0a4473181f08223002c0db8ea90c2e182c13f85b100ce087c06a80ed05da2b94088830186622b52088c1b71d5209fc2d8800b00ce087c0768ad5036e002c13f8ea90b62019c10f86170c1619cc25e830104ce00b406a809301da0bb474a81b1050607d4026819711aa10a41e081108603024c14186170c160a9c2738367002210d474a421f86063aa4002898f060205dc713898d06ee00144cf85b9085e024c1418405054e08fc10f86d70e461c1c20344bd81da12f2273c36701260a0c30b860b01aa0bb40cb81f50cf63aac46a427f8016001413f81b70bd6100c00580930506185c305822100ce058c21180d501da0bb474a81f50362044435a8eab00f205dc0344111801603b413b8167036e3aa433381ab033e13b4711823f1d7e1b5c39186b90e0e01a44d08110897b185c3058e87086b03541764405800a0d9c4c34067836e002c0028ea9130203b4551400b80ce2bac0db800b0be214c4524815d1572021c75485d708062ba403586a10eca1c141bb872108822bcc25e840480cf19cc005836d036e3aa43348067157a293c55583510869120e0dc81dc858f031c05640678016019c2f842bf80da01c427a4067836e002c339836d00ce3aa4390807108820b1c01681e90be9019e7548005130616cc34382be8017019c005800513120244211835f8bda00b40f4c2990099019e58a800b03d206dc0b1835f042a019c0488ea90b620a0c33385ed165a16e424187650e8e17642a681f1002201341f88e9e86bf06dc75481e90016058c04881670b6208542f6835f09ce10f413c83e90ada004c1e244e7954e01aa1afc30301220a0c35086a50eca1d2436886eb06be0a9c11f821f1d7e06c40da81f10cf600c42dc8a8286bf0c0c048816705060d3c1508e011cca0aec33d80111d29002e5778b15036e0a0c0f484410806058c048800b054e085433e8a5304ee08fc201822101220a0c33285e90a9a01fc273843106be00b41bb81b5009a3afc1e686d90dde0eea33ec277047e08840b3806b0d421d943688ebf000606d4137835f94f2096c4df400b836e100c1108665050607a422085e90a9a058c339834f06d60a8410a800b06be16be52984e780fe26fa1afc0910ce60d7a110c42b160d002e52982770122059c035869f0d421a8c35287630eca1d4c3a486c10d661b4438086eb0016380415d8e950022013446a83cd03160eec11041e995de2c540db8ea903d1100e21f8402836f06dc51844bb800a03b44c441b7836e2bba1afc35f1c45102614685e886e700c402643318cca19a418184088603) (ReplayFast.packedGroup 6 0x1cb24b2c63f0b460cba4a4c0a1024924461ce83e491e718646c248f1889a1b8a476c28b06952396226838a91c30e041e248dd8cce19da3a1c5c90e852366309867691af11bc306847291a3168c39548a78a8e134244ec4d509fd226e384872f0a6a17f42304899889a0d7a44ac6650ced224e2d28d848ff711343f9c3a706bd1f461d183e48f83024c28281771ad91e8e26685310b851dce1d384008ee308b418c476f89c610d23b6c51906611dae0d3836a8ed3105c2024765823a10d23b1c51d00351d6e3af864a8ea717442e1474f817a0d7a3a6c51d0a36006a3a5c49b0e9336dc230474785362442380c31f0ced1bd626b8700834b1bd41aa4195834a065403c4745894a141239fc48b0c951cee05c846c8e7312443874733845a11c2398c0eb02a51cae28c84728e533a443234723845a0c0238fc2a10be11c762538d988e3706ec11b47158eb21d0a387ce910c951c1e23a871b0eb2192a382c5130b851c0622484c28dff0a2c1888e6e885f10bc2d946fd811601e237dc00f03ad1be61bc83e107850cd618183348ddf00ec0ee46eb804e01fc36f86e980ce381434a46df8272014236dc62b03b90eee28f8330804b00941e883bb0dfa011a36cc179014e0492263c4c71a8d1b5e257850a8dab0244369c0331ac1077e30f81bf0036146c0ef46d1824a04a405584048257149c095456f8ade15cc30f4385870a0e0c30f436586ca19da367c25d029e39721b0c28501260d8415346cb87c60f121b1c3630ced1b2637883528d8f38146f346c18a32361235fc4d509811aee14382a68d6b0c0c0b381088d67097433b46b1867601e2351c1830d451abe2ef80788d5b027c06546a9831a014c71986c28d4f0dfc1d746a5887a0f2a351c2931ad51a8621e83c88d3f1464218468780320772342c56507951a0e037806d06911a0612f86768cfb0de41e146798c5219da338c5b31bcd0bc611f82f08cb310fc1bc83c48caf0de41f183ae8cab00dc045825f0c9b0534032464985260d2a301c379075d0dfe1bf837d0c3d0bc6097806485d30ba430882f08bff18a46b745db8b0a35ea2ecc6691b01019e0af80668baf00ec0eb45c18cbe17022e1c65f0b8516fe32f85be8b7b197c2de44bf8cc212fa29cc6250a7114ee312853a88cb189c23244638c4e118a2e6c6230c91130e33084c28613198c18443078cc60c1a2e5c6230c99118631384608a7b189429e45358c4a14d229bc6250a6d17263ad8730899f1dac26745c78ed61b6a2dcc76b0d7516ce3b18a6689731d8c25c45b18df61be22d7c6fb0d9d153e39587288a971cac38e45498e561c522a3c72b0e1d151639586be8a631d343a244ef8e9a1cea273c74d0e6512f63b984bc89c31dcc39f44d38ee61ce2156c749055913463b88670899f1da433844cd8ede19c2260c76d0ce112f63a785fe89771c7c27042ad8dbe0ab2006c683001912e633c800c88ff02746fd44758cc21302239c62b0a8d11c633285c8862b19a418a446f8c521952236c62d08dd10d633384ce886319942e6442b8cce1342203c66709a5101633384cc880718ac2a544018c5615221f2c62d08e90ef63168470871718b4236435f8c5a11ca199c6650b950cc633285c6865f18a432b431b8c52196218bc66906350c4e3348316860319a4189406987fe01a215ec63d1b390a661c08d7284ff00c46b14005800a265a135c005131d08860028982843f00144c04215800a25f20f4c00512d906de002899c8257149400d411182ee13d2034c0090c2e182c0348dd7057901a6004866902220d1452d812b1462002414281111d0a199c332894d001219a41a6818300d104ae00481111d0a289c088800902563a14334834515460a8433389a304322042095c009050a19a41a681831d0a01a2088c009050a185c305866902220bbc0bf834914b604ac088842301220024305861705de37ac339847f001205fc142809100f200b430b86130c2a096c02681cb018e006c1de8393071504ae066811191c219a4004828506ba0d240368edb0c2e184c30a8163084600b4750804d01ce072c056801b0726107a035c69500171d8c3584009801606dc00480cd001609fc0048dd700d601b402684231cce087c07c406b801609fc0048dd70ce6199c3348de1025a02840ac80f9011209aa004c00901da058a004caef00160014004898f01e62c5c6eb8a0908f23a9458c40098012044475485d70ce60db4005806b01ce03cc0f4821500e605f4110812b14ae11e452c412b82d60a640438351025508862168f028257199c3348221025604bc6f14299958a11e45634221802a025c0f782bb0442030a10ac00b001219cc1b68ea90bae01ac0f48de102b2022414c82150601088635787490d4a0882180ca5708f23a9452c4299885201e414889ac842b002c6f0812f00123aa42eb81e902d60854043827986a2378a10ac009158107a60048ea90bae002c6eb81e908561a042018a0680d7375c00289831c7625cc4bc816b06a208544b7809904f205f44cd842d00d61a7c35187630ea61b04356818f01860aec27286b484f300143338de1025e062c36387490d4a01ac214842d09ea266a10ac0051302260c3398e6712da0994121880282232bbc58a800b0012375c30b860b05e619cc1b686b51cfa100408880e701e61b240f4816b04421a8c3a986ad04f2)) (q (ReplayFast.packedGroup 6 0x6ec3a3826897cf04745efcd5f08692f362d18472976f06ec2004bab8c4e2e0e57a888896230e446c14afb95f62e0c21a86070cce19dc1288257081e104c5884ba787d60eba588caff084e17c4588828d075e004411e47498c4e13442a38748970710d430386670e012d6601f8426968f0e842134b45834a350a59fc3ab167b07542004b3b8b4a0e7c1fb4b0380b62c0a59cc6230c4e21ba59bc23d12ce2ba259ac3ab084d2cb63ab864687db03e41f680f490db21a44368b298c4a2bd2583c18902792bee5838b1b163a2bea592c4b501f12c8614685ee963b0044007823d00e6049258dc06f00da08f400a812495f7103c3338afb0c5619dc1288afe9633028405f4b1785fa03e257fc5f10bea0a342cc85e895f7103c57f8427160e104c33383af15f609445884b1582e206ba588c5f5161f17c4586c5a108112bee33b8b0d05022bea586c23d002a01e405f817113c626f452881390f292c1e57f840f08260c7c091822916022c0e00d8427007e0a8c1344aff881e018402d8afe96030894090807895ff095c12986670cee2bee2f885f5051a17a42b3867b15dd2bde0bd80788f4721a443688450c4a1e8a57ac65f0f47173c3d146bd8eb21af23d1c5130f452bce74885ca95df2a5455f81ff13212bae0b8807895d30a342f84ae78c6a20d2572c8870b9e2232422c6630cbe211256fc2fd15b52b5632f888e95571254387400184e20002504c6691411299e0c080ca8d8f020c36349f98b0e27e219ac07f14cd09de13b83349553186c5554a9d81262aa24f6c633153926862e789ec8dbf0a144d04027804e1b7a542c2771d7d13c60be84f094d7009c535453b8b9e14ea324c1830c9127fe2b08a84805b00b44ff44c782fa131a569c2891aa12b2e08e842a95930474563c4350c3a35e2562c441051a01e2560c43d0df12af625085049577047454d4ab9855e0baa55bc60f06352ad62c481cf0ba625ba559c28303e92abe00a800f03b92aae18a8317063e363a2dbc1f5052216da326c08b0c992aa61b381ae954f06e40f94aa58c3615fa551c61d05dd2a8635680fe953f00ec05f4a9d8922111c24445db8c82145c2bc426b84d6176a526cb9f04d709ac5264a9b889a10d24a4c17d12912a5e30f837f1527148c00d4a91869a0d2c18e8d788acb15940844a6d8382362a513ca2703fe29b2363c1650d8e11fa278c439099213c2546c525082a0cc2545c775039e1e3a0bfc17f06952a1e1168260950b183430286130c320714541c28303e127e6318851113f21732540c44508c129fe26b844908c1299e0138a668d131a242e54a7984a20a9a53ac1d7080129ce22b861e94df001433b475b8722123c6924549888e18cc24285490eb529b60fd8c7c94d704e403f805294cf04e43544a638c320d7a530c5171b0929763ae85ca94b703c40ac4a598d16172a52bc321024d079604181e494a718cc32541e5813a0792135c3d507ae34da0f1c1e3043d01a6034826a935726ac2ab4a4f83f63212526cd2d07be34c20f2c13303c9292e32384bd0ea9292628985cf0a6d291e28b84729487144429a45818aaa32f22bec5810c1a15f22d9c3d119e1079600f80530d321a5436e85b303ca030a520c4c9084528fe20b83309473018c2134a3786420d2251aca35168e2cec0998b44946b28d459f813716b128d609c8131167928c615385f493bf174c4ef4a2f888e36d2516c32305420dc217bc63f05ee0cba515c44708c128a623d8c12804b0dd40124a2798e608146514a2583f207ec5c14a23864a2372510c6690e01287e193806304d125d61938974943b31d41018b6c943707f41048b7694332e7c65f81fb193128560ff81fb18f5284628b857e941b05940b38daa8d73186430e81ca84370c7c18a4109887e0f12028c5e70a3e15e2003c07100de17a2001c1c503dd000618182430006042400080070435000e35c86b71be21a6c75f800300a128260328a07864219da10dc26d0435280e1c4861e940302a406549ff811201324fdc4cd0a6216f24bcc31d12f127e63ab872f0a6927de334831d0ced27ce318864693df129c37149ed872227ae289853493d305d44c4489b8722226a4f2c4170849167628b859c93c30c9c03182648b3b16746c249df839e14f24eec63d065d26364c684fe93b712c418d49d98a8e11824ebc5dd0bdd274e5f38bdf02662eaa4e8c4a1071527365f18133174d27263158676938f144c29b49c58aba187a4e1c4cd09ce14d24e0c5310b7d26fe33184ce936726cc62542cb8c6a0b2c325868d0ec1197600f80471c9619724ddc19f06d526e63458462936f04e40988bb6914f229c23049b58c46191c3ab872f099e17ec29b49b3979a04cc63049b1851207040f849af9bba030a4d6c283134926ae2fc85fd0909269e0e381c90c3d1c9669f849509ca1c6439284fe934b06e40f841b3836612e2365c3790d95268e0498367054d10b621685b29343024c0ba8078933f024c4cec17700f1266e21f83c8932f0a0412781bb0469264e6a685cc8a77144c29d469d8c463a446a1421b8486014434e821a931f0a14153498d8a9e13424c4c28b00f1261e01f801a9307190430f429f853e0c8c4c0c05b04c925fe03b807103e20044026497d82f2029c06548e1886e23824bcc337055e0c024bac06302b125ce142834c92df144429b496d89a6) (ReplayFast.packedGroup 6 0x7460ef84df025e0c4c082865f0c4e35f4260875911120e2420d843b0bda37c42c285a51116218c24e89f2820b17443f6400d8cbe137c097862703be0bfc1ff8e110b9e0c4c4fd84c10baa17244d0800d1bf2218a006c7ed09be189c57a82170b9e197c3b3871709821724289887b1116112437a86310b0e37f46aa81051baa27ac15681d1071e0032708c4df025e077c18988891c1f0e246f6841a8b1716a4259865a8aaf0ed42c584970c961d7427785569c1b14443188e6a9ae7173c564c5d10fcd20c631888308ec7100c23983ab0ec5077e0ef8870958f37941ac49e9892a24c24b2cecf0be917f676c85f483bf2b1c6b985fd03be1e522fec321081e047456484350c3218742ec8315080210740aa8d3113d1077e5638d730bfa103c28485050cd226040ef89649c170abc540c64105dd259656a848b09be189c3f6888f10c617442608759096203c40d480d90332224403c8d431b3e20d444582af0c8207b417745fd8cd22b1c54089811ae6077c20783ff0bf91d2617c89648bfb2b5426f812f0c4e1fb44488883111e218c2d185d10932133429885ed0bea175414385bd0bd217f46eb8e9d0e912a063348ac7130235cc0ef84df15aa18ac31386690fda220c44788630ba2126c26884c11672151c3ac82af1b3e222c28b85990c82361430f838d1501077e1cf85a51b0a186c315839f0b4a109c6c284030c32183401b81de914f189c4534dff8c7e37fa6f3c6691bcd382626d87cc9ae735cc3348de70f291c5638287151a852ce63138835110618d426d8b389a6301646984d73958e223c56a8d729c0b189c57a821312f2215a4d0c591134135ce1ff88891ae6173c26f86271bc327ec26085d50b9237743138dd51342073c3f58da10fbd35ce2e784df0c4e27ec26085d50b9235cc2f685850b4226844314d738c4e137c2e784c10eb217546f088830a0a17b42458d729bc3189c26f84c10eb2126c6f0888a9c03167c6ffc2f9065d37f631c86250b0e3a4a6fdc5d50be137e62d085ec95930c845644a03870e280a6f9c5a30bd937c62cc8dd70afa17cc2ed8e868713006400983889bdb01dc0388b029bcf0c8408e8d490869379614a85f49b9f10ec03c4d4b863a0abc19b831496070a9c5ef4b019896160a1c4c38906f629d2563c40f063e2c0456381211b9d1eee49a84dd0f752c0618f8981082608a4581840f1a962c0421a4de18b0e27ca6eec5850bd9375e28b859908e5260622a8123086922364438b29111918861f9803307f50d5e21d85e8862737643a18dd71bba0c7c6f085091442061c18986210c120c041958981087617c414a888f15aa215c1ab88890de6173c267431382e205d41894de3889229826f0c669063e19e43a18dd71bba0ffc3924ddd863e19a4150826104ca2f7c340841b0c12005c18c830102f6049a6ecc62b144136de3a38db703a609826ebc743063e2b1c090840f1b9d375632f85130b9e374e6ba85369b9f0c7c5108609060226063a389811b9b0a4c2f84db78e8e006c030826493f7197c28985cf13f526063a3898100f136ae038841a9b3b18b45104d9980ea0d2a6c9c255084d363e00b841a9b170dec59b474f87521d3a6c0c3230cf12cde255838a963b188c31288869637113421a8701081e2c6c58e8015023e2cda58ec44d086a1c0458e8413003606ec0e4877304260ffc4478b2911112d161968b448e03199c31687009af712a43714c998752109a5d5c63315552e0e03b841a95f705ec1a4474b89361d2c2e5474390e22bec3a18bab00c6304c4478c9910f61124313821307fe220c57a849b0e9622245c185991ae716144f9888a9933223c31383ff0426224457a8c99111135be00a812c9ad7067c1b64d65873e28e25d5cbab0e85358e765864a8e0b173c3824d6182021bd26afc49b0e96164c2e54d51832201e26a3c43b08360dec51c4d31833a05525d5cbab1a4b0c9c33489c88e971d5c384874a982706842844a618cbe1454318875114c12bfe2a387348f4710ec1468c128e871d0c57d87a31a4a01dc1408afe9a4b2e0c2d2862b047a004400c841b00e210ec02685f104a232fe0b1867697072e0c11e807708360e241bd8d849933168c5c1823d05022c825c1c1c9037611ca3d1c21307fe1e8c3138b82982708f400c841a8b3b0e7c2ce4be785da029e0bc80a7024d2ce624d870e94c31d5c2e6486d8b36145c4364a4d8b362982436c63d0af11d0e57d874318251c9642b872511051d0e21d831f0cd2084c1ff85f104a6109c52685050cee17b4310862b0b0a0fac436888f197e22242e785130e862682526cbe707fe2ce2135c26b14992ce6334831f0cf2084c4e48b39111e32643928856997f2bd442e472590f61e54392889098272bec65f8c129757084c1ff886d111e084c5d54cbf997e106a609caff07fe19a418f8679182532663c68c99109d304e1098c12997f094c7214ca38b9e241264ccaf510ea21f4443872583121c9263ac01303b9312e300867698272ce45c1cb83111d2f9e18f822505422f7c20d801700262f9c6098c4b04d131ce2b1840898970a841148aff03b9304e1508bdf0cd2016c03c8d770676182410d4be78622049c0b8836c97bf10ec2f84afb97be2bea550caa101f92f7e5ef8413081e2f9c03183270236045c609823d00360a04134803f14711d0e3a185c29827))) (q (q (ReplayFast.packedGroup 6 0x351a501c43b1406106a57fcaff0a79383e14880029c0b361401f81d6928b197c4a247078c661c1a6aac3ff071a107a55dc4b31aa926362318abb131937f653682d10601365e6cb840691db35e447683149bc3005400c84568e6303c43984dd580e213ca6dbc65f12c536c614881ee8e7318cc39c49838c56145c4c14ae58cbe2b92125c213009e092a59ac51d03ad296602f8b34922f125449a449991821264456446594b21192458c8b1093a22aa48ac915091a125448b49339aea0c0248fc1cb045e01e248ac9150922247a48ac933092e24526cfc3c30af9247e247891e801b003420f49178926245a418c635106129d600c80130a3629d26cec6350e51365e21c84f29b17139443d4d7f82ea054a579c62315e5346e6ba831498cf346c27c8c669aeb0ad415b801a9ac30a0411b4d5f8956355617d865a9a8f02e425483e49a53352c0808474855b02e41564c99888a0e2a5dbc57f0af62e9e21f83c2966f01cc0c18d96963718ac6d14b07837e075a572c66112992aee057818702a51bd633086f4955734a469783d11739260605c83e4928704f444748799042174c4ae46bd89ba2c1a0efc5d313f104f6006813d03be128c28241df827a00340ef86bc8e8b112c25f46bd8c5a1af420d83871b151af64fb8a211bd9077e006813d0c5a28840ef8d73001a113421a862d027a19a433b830d13021af431e8b3707522a5a35ec00d027a2aec0ef840f0cbe1d141c685fd0b0a222431289eb09ce1af42664745801a1d1409e45fd8bfa17b243bc63f095636c23a2c44d166d077e22683a7166d04f60068745001a18b451081df110204f432f87eb0ba2003442e887909aa0ffc7078b1d0ece1c5c69f48758c82148c30f47cb806a023403247c38f86250c26c87ca8f87135426e87c283bf00343168a21001a077c392c62d1b45172643f84d510ed077e09e81df0032106c21d80710022003442e87450c46197c1ff8e0f0f1a01946b984c1084e21d42e4838d0a262b920efc00d1b3a003409e87450e4a077c58d8ba71ae6188c32f8883106a18d45554ba790f613544414b1b86420abc2068119163635045c1c05f19312c6e3a7801b06f6109c0a2835e881b35e46bf831483bf0c8442e83a70712077c58d842708360abc02f840c96370c841d3838903be109c6bc805f0232006a392c13d07fe003442e87450f1a1c92572cddd0a6921d6311878d0ece1c5c43a8d3f10f91e36572878d09b221ca572c4d509ba1e2a42ec62d13ed1c3e311870e8fff32a40ff8b8883bf0e245c181de8ef302e41af47298c461ca239fce5d084d1c0630d8300827b003431689f7027905066a68646827b224409e800d028211341d3835f1576367457286bd910614ee26e8794828304f4006865f02821af432f862309821d641d3888d089a14ec1c546bd801a0e9c446844d06be02bc1c5848b157610d46bd862302021cfc57284c109a21d642a286bd160e1e1c6cf87908d7b21fc6cf885a828304f400683a7111a11341af80af0716122c55d84351af604042e886bd0e7e1de43ff88011b3e1d5c2dc885d02811af62e8800d089a2aec21a8d7b027a0e9c446835f015e0e2c24581010e022b9435e877e95cb14240a484268d7b17444038817103a2c1c35e8d9e911b145c2cc8d8490bb013c213473f801a113455d8435081e104c0908981063e2c6c6db453b921e18c439f413d801a1c0442e844d157604f421a4245853215f209ec10107fe1fac3a28ba70f26221c42a8ae5163a197c44084c109a222340c485c90a8a04f409f80af048a0d7c1c6853a90bb2edc42e45578a2a155a5dbc00d15761e5400684dd176d21760068abb0f2a1c046b9800d10ae21745dbc74511052176311865f09a2151426085c90eb2113421a8101130218b458380af08da0d7c245838d07520e746a1885d13d61644431485d8cd221744178d9f055e2ca44424ba7910213743c947018e02003259cc43b0be52ca63208a96925718a433482af0c7e187a0efc1df046d1ed62e884ce8f671ecc26a84d90f691ece49584dd0f6527ce1578316881b01dc03a840d00360d2c15b830093b3173c4c989ea801b003443847bd8ba6133a39ac9eb13b21cd2154c4df05511d0e6ba89ea855b067c0ac400d801a223a0efc51d176d00360ef800d0c52368c3ca42a989ae136c3de41df83be0aa43158dd913e50aa615682a9001a077c28481871ae6197c31387ed0f2a21ec0d384d710ae133c3798eb0862700fc1d742ad855200340ef82ad09ae304c3e242ad85520c7c0ef87430626141451c806306f6351c13385ed007e2e9a154c1df055218ac15689f393ee383a4a2c5d109a10ab6154800d03be251415684d71a4a1ef24a2c4db05591bd622488a6855b349418942a9855a00340ef83ff0b0e197c31387951ae6222443d889106422ca459c876704260abc38b82a88b0f135c26d8944855b00340ef8795111221ec448888309ae11240318d5e801b0034447421781160192006c4df025e077c0068313042e0ab432f862707fe37821c7c96506ad0ab60ef800d09be04bc18988890712106c21d8df31121085e2e88d730fd60e242d181d1883610ec2f6400d89be04bc0ef83ff001a0d3c18e8313020a0744289865f0c4e2bd47028213042d0aa66b08d78842f189c3b3871710f620d422486f50c6a355408082a91af1) (ReplayFast.packedGroup 6 0xd4c6f8c2970fd922b60dc84b51c4a24544564dc18a321db421881bb1c6d29d603182cf14e936ce209841e9b3b31bc68f835119c12fe6305873101be377c6e082f300e62692533c117086922b65c58cd703fe32aa454c8a91156126c45642cf96360b3a453c115068606440648184859f018c16785991bae00e40eb80591462006403b85e5078637c2403c60f176d1c4e32082e7984e187a167c2e7047e0b3c2fa89651d910b3e173823f007200b4315853f0a861c4c04682a7083a0e9c1cc807300ee0a0414180690cee051c0a7864d059e142471e82fd01ea13d46ce8a66859f00e401682ce8e271074173823f114e17c401c862b100e19342848441028e150c29f802d0e261a7c2f4807305220e645fc471385ce08fc01c862b100e1934286848b0a1211042718dbf0a7e1614722828d002a00641d3805900f213ac22b89a70c5e392438987570c8e24fc4948961088e36ca724c709071a016403c84eb1c8f21c453f887a914f10744534e45847638dc3b648a7874e229a721c1871d61161e70985869bc7172c44848a780720b9c2c28059047e378c1c689151c8624fc4ab84db1b6e258c22385d1114d390e2e587571c7f1c2471cc8711106218c26d8d829bc700b4315876d0bbe1784403814f0c9a38e403c4b7d800e17c240ec963043223d2173c06305ce023415382870bda00b4031803905ce023420e82a7050601a4140869f00ee01cc1cc83a70c56161429f85430cee051c0a7864d1bc6142471e8b7d00361ae4203881c9c7b309c0e58b7d0035378e20e84f3085600e40168e3f0036072c158881c85cf0b9c2fa481d8ffa208c410880d102220743fb82ab0c46378a71bc4310bc208d26dac51908623b4423942e7883a0b9a650c43518cb051c33b4c27856238da403cdbf0ced0b9e2f880631b6a201c2a1853f007200b4315877307320b9c6df8677028e193428484410bd201cc1488bf996fa006c0e582b105fa1b125becd9d09e91b165be86f485cf00e4016812f1c7a01dc03a84410692002433b8147029e19342158e43002a12d448a84571c8a07d40e282bb05ce0b646138bf919422e2c63280990d89391625a81cb05620bf407f4e43807200b400d8e3f896a03fc71d82fc9c7b00e401685e905220a4c0048677029e1934167c4b501ee03fc17e82cf08fa38ee06380f69b6b201c0318ae9047129863118a60900f150c29f858500c600e431586650eda10c42ef85e1046a1dcc02c867700f2053c3268019002a00b471c85090a1a138c275848b08ae269c3178823101a201c40e8647088e38846da4e39896a24547128cfe9c5f205c272881096fb38bc5be4e378566006a71ac29103e136fe6df80089c6732ac64381fb171538c671280fe9c5f08140fc8b729c5b045c0c881529a8b350400d80b508d9151e2a3875f110635144314e2782b2055c0c8812c9bcf379c48b4e2585fa032407b4e238322061245bc0630845126624c88b69bcf127424d89209b4b1c246c14ca199d2335c1a88c6496fb328450a8b7c9b3b115420340a38146029430f4d51896611ba52dca5b08d906760ce8d509b2318ac623c3271129254e0f389529087115421a48258c661732358ccc51942334462383031086079c412433986721ac26a6c6651aed2cde006848b15261c2a57acb370845249e24b892691ef125c47b45c38426170a4fcc11d080d251607083f48b870ffc2e1472580de01b41a5400d8e4a00322dec5130b791bd65b48c7103fe31ea006ce23111e21c40068af51022173c32f844909ae18944fc400d90e2173c3128d4d09ae11244a286f50a9600326a6caf510f534c6142834a9a5319042bd4c998cbe24f25d5c4af07f92bd657a870a966f10e47784af5864204746f383151af2364427484eb13112b96256850c95930c84385811d1b2201e420784e915952a4e0d0850c8ecb0684139470b8e162c6c43e8b1b0e1625743858b1b152613545648765128d2b2626d870b163624e2549cda50cbe1c2c58d8ac9138f188c5d5498d9b2a0dc2385ce230e1514862908a92929b0e7420f491f871a3262385c70b110521e61cb835e8e171c943854765889a1d9238bc5cf1a991c1e24a87068e1736943118b1b0e1621c426d8879123e2b944c689c7129a1d9c38b8d28938f1fb424d8593039e271a4fcc7670dea1c5c006498d95ca126c26d85931b3a20d248fc8710e16223c08e8d4b163621e46d2849b123e1fb40e78ae71a99247e2c98da490f3173c43c470b9b4a188c3858ae51c2621c424d888f0b9e1d9c38b887b08921bd4006c38d001a107c27183ff097d1c561a58293051e15f2385c88f1b4a1c5424d84db064204746bc82130c46197c2e784c115ea1c2c1ff840715961114271898c8e2b0c8408e8d79081a072453683150bb2202c38a88b9068634c448f840f080e2b2c20f860f087a1a8c1c6858313f224ea38ac93d064204746bc8213057623b459b842b07fe125438a4da59b4a224240fc5d30b9e207a711c6091b4529762738a5c938f271c2e5480b8ba6173c4054d4d8c8e271e6a689c69c431c443aa4e1f8c7a167c19745878b0e24d270ec05f02b1386e2d48aba9c3314443a84e018c7a380270ac0b9095611b22dfc5130b7d1d0e32f87428ecb047419084070eca103c59b84f29c27136c26a88649383133428989c08ab3079c2ac4e11873a)) (q (ReplayFast.packedGroup 6 0x8b43804e258aee38d23d9c063084916f62e785bc8b7f173c2df42a985521eca3d1c5c50f4527ae2e789ea950f0c7c543402780fe009a4edc63f05f2276a506c15d14191ef631287bc9c0b129423641a5834a17326f6c2851b99378e143899e89ff062426e84fe9bbf0b5430f4db5818e0bba6cfc5e50be5367628d839b1b090206494848f127d000604080009adf186c30682ec9ad705444be80f49a4b15d430f449983060d220b7c6410afd051e0b78498800b00146678146847b08f413242e78c8235041734ccd889a11440964a6f8a3a074c23941e39d3208f42bd4147828e0c9c0028a6f1bae16640e98ccd03c609942f9823d8bba179411e4ba3896a03f259cc17102592336466891294df00142138147000a0c9c0f18265199a2e8c2a188b70be62ce42e2840883c700142138147000a33345d183270c5629bc0d081e30ced29be13f8327096a24545374ba3864e18ac1348ba3054615cc1d5804d13ae005433b866703c603340718e26999b34940a34c498036046468d4ba384ce09a4200829b0a3a146411e4b29993e2e8c0fd8cc293af099c134829b047926060ba88ec832b0b6c30f4147832a1bb40a348f78bc2275c2f842218bc211c210ac49111ed06560a3848b122a0e9c4c04147828e001431582151b460884624888d1bae166428b803f0732108c4b28ded032a3bc446d85090996075c0de84c503722edc594862f1122192c42b8847106a0cb471242218c56368c0a38005199a108c1ff82210b0a22443a9c5cb0df71d5c3a08752844317b410fc6fb0be907a6110821f03d133360028ccf028e0854002842708460e3420b8411199a16146b58890999b17d44b2867f199935ae2e58ce38eae1c247234ccf874e109a666c195199713d4284424184820d4a10ac005084e0e9c10a48e78cc2198c4734cbf8736113c1af4ca18bba11c2624c5191bae16642ee8dc108e22b4c1224215842a22425eacd6f0469175e00385f28a8f060c18a424385fa12d467f4215842a31243858547000a2fe43f684b519c62f541238243193e175c6674215800a16142e587570e1208542128c65871a38e210acc490e1616142e587570e8216641ff8752829b0884004814d042931262a385f5000a108c2c285cb0eae1c240028417084e0e34723480789b614022b9c6651391151e0a382cf000a18ac2a3888d1bae166428b83990756132c13f81bd03ae06e46cf842311b6201c54b8573096a09ac4314547828e31242a386fb0bd91d4e423888b111e1fb428a82190ea5312600285850b96109c3ab838d1c7d30fe196883497f3165c43148438236210a53ac281047128be33b8eb302a90b3e03b82ce8a8f0014213838d0846105c2a38e4693af0a04143847091eb14646eb85dd132e11c246cc51908e636d4458c03f1b0922a62cc89d68cff01cc33f46fb800e1aea167c071054d087e6ed87ed0486087a0a3c325000a18ac16789f70cee051c1508df51ad5051e0cf81468baf06ec11d4147864a05540ac81470bad06f630d81bd1c091ac60bd812c8997005437d42cf864a001431589f70cee184c200819f03c705540ac81470142396c01e800903c30dec00d4179856e032a002c005005a18ac1928cbe829b19940f081e2828f006400a8667025a377c03a814391b60022002cb1b000a0b3c0a3814d028618743bc414d8c562364200414380c600dc00282cf03ae00540dc814d0d6200b40a18145025a0d7c1f2817b02f2183c26580f48d630b3c002803703ae051c28e8d851122161441287610b62215c05c8153030e3ac43f6414d889a1de20a3c005059e22340a3814f029a0c9c1af83e50c1e186430e8451080236142c288910916172c358832b1c4a215a358c03703ae06e4769802d099603d417580cb00e63a8435888568997132c17e416f9162127c4544005963605bc00286ed89162a4a002c16f059e223431580050802100c309851b0a3a146433b8147029e05343768509115b35c420f400580c600dc0eb801900091bb62c2861b0c3210d4271805f003602b4063889110621bb240ec2eb0997037c179400582de018c167888d005a18ac01b81d7002a14740de8d850b0a132c00280370caa1424271867303ae005422b881d037d001633b80cd000a2fe417e44cb806e16140eb86670cee195428484e3103a199c26581be903b18bc376c6ed0c8e2242376c7550e2221c44458a2f10c5132e262841e849b0a3c0f8416f922a22b447a8063059e22343158a75039a00dc0eb8ed30a3a36142c2841f02de0a5402784b50fda333440e85cb0eae171c12685d1111d05be2c2803703ae06e40de8ed3025e3194650860f099612d40b74277852617a20b7ccff05fa333442b82bb1bc60cac17980d101ae36740b786ed04ee3002376cc4906a230fa13bc09b0d6a1bb413b4ca18cce3282632c8e109c612d44318c6512c220741da8cca98cb172c3aa887111161c445174a75859e23d453a862b0802186428e805f18ca103c00d8619023610d430d84f3030202c40564c658cce31942034df1887a0f12581c2f305f9207640e882291eb22b453a8063059e016420f841b00ee2c0a466c8f5065a2332358cdf10d6138f60468b7c915b018c167862b0a3210046c28dc100b2104401b8665005a075c76984710bc217ac33b8079029e19544564de3922a378c712c7610b62) (ReplayFast.packedGroup 6 0x18b450b8509096a0f3402389af141500964f8886f0c562abc00a829b004a031c06f81ef14d207ec54440258c562abc53b886f0046025c4f8829b0e8e285c00b800f002a0a8c5058a8f0d1e00941f38b0509022c8c58184390b422c4c0f8837703662a521f3c43f07ce17b2012c4290c5618a431683af15f2082459385eb0b562cac2a68025160a10dc21e856d16262c8c54a816d04fa10b2547c86f002e003c31586290c5a3a140fd83cd03c62a541d785ab0ada29c657c83d11609285e0418a5101e22b5a4f8c9f1163d284e0b581fb15e20b4454c4a058c522b7a4f8c29b0916219c2868505133e10f456b80d711032c1423d8a0a90df003c1518991009a27c41f88ad701da09cc58f88678c5218b4433848d092a21ba433c6291102219a4f8c2a313220a843158aaf0c520a6c2f689f10bc601e40628b27140a285c17e8a6903fa2a22502c5ed018a005430086090aee3a545388a8f05da039c5818a05163e11ec23b8a12951f005474a86a305a22a3a538c0c50c02182430380f301d20bb40bd80ac942f180430486071d220bbc0bd80e7015927c6150829b054626442f680150c0218240f889f115c2031c17982ef142e1a8c0798b3308f22cc2502ca0516162c224f8c5ed002e27c44fac43f079527c64c8862b155e27d44f880f314d127c63158aaf13ea29c44c88a7b191211ec4f849f5854626444fa80f301ba03a45818a8f95ba27f42408ad093eb0a6c00a81f1132232244fa81fd151d322606d8ad693eb32240fe89f4991311ec0fe8a98910312444404b038c12181c6b6818102fa02b20f1c2a3079a32bc0f18b2715f22c141eb8ed51321078e5938c89195e0f3433a82a3053617b44c88af91606180c13381e3084532be65783dd164d32be644899095c318a417e8ae099130f34151804d00662be459383d9163e31c60798ad68c0700e430141e38b8a181430086090cea10fc1bc860300f2042400881e30a8e250a5c6c62b0c5a00fc211837b075d2dce2ee8e6a96d32da46448caf03f62e325b4cb73040607f45b44b7398e208245b94ecf95660a2461c4ecd863205ec180450b8332142a53cc1bd03b1238e45c88e3065a2402278c5ed0bbe25942fa84f108de267c307850d09da13cc0be8e7089e317b42ef89650bea29e40be8079011a3b3427884229d9b29e40be85ed0bbe3b3427a4a798bda3b3c20b84b10bbe25942fa866514f219e276cc0911dab00cc0264ecf896213b2766c5f509d635b40468417084529e620384f30c1e1864036832f08620bec53c4ecb802200641d74ec9973a0f5c6974d43896211ba231c4470922118a372cd430dca0c124fdc62513f515e6308861b0af127364e68bda8cbb2ee461a813717c501f603e865c977704dc5dd4aa58c222a92235c46b075d129e25389109d8f0e7c2d2842708063b1674e85f49d87238421142b98032005c15c4ec1874e298a75fc01708a63aee203812508093ae647f84dd0f4d05060a089ea934316444d04af7863e094c1428af71af13ad626e84db0f6d3ace00d81231a352cf620784e908090eb61d68b3c9d5f14740e9877293ff26c44ff84709d531374267473d8c561cf2751c29308e12c0e1ee83d715f23a8c58246df88220cc21b3c6010c1218a436f836711aa2c0a443c887039e1faa753c87d039e1f92343c03f0d0e0eba39ec25b03b11a36346873c9d4b18ac01881dd0376076433a802d04fe0992433c62d10cd3a8e01f86029d3f016c13444f994a213e459142218c0a08823a1c5cf0e85069631a81a48c0718ac31686029d3701d46b64e999bc617b23e0c5f50f82143274bc1a90a192c2e23d847916153a4632082f28ab318e42ac45ef9cde2acc2f744c5839e29221c3c387098a106a747c0a300352526203894908090b7630f8583038a0b72647c22906312db65b683d5191d0b7614782dd03dd393e1d3838a9bc711046f14acb882e2b2a64dc44108720eea2a3c17d0a8d16ee0f38e4e84db323c2198c9a810b021413685ba9d1b0064008832112653a2631688dc9943050c1bd80089343268424e81409873147c6504bb59d1230e45da4e8b8bba0eea744c1391769392e09c8131176533966728553194d2f9631c81e71c952ef631384df099d2ea65de8ba897bb004c0264bbd97ba04cc5f24bb5977a04c45da4c39826e30e2743c82f039e1f62583c031160d3a16011804685b307d40f882d903891bbe0df86ee9d070c940aa4e81896e049a606c16118190c1e1558306824b05f40924e7b894a143273ccdf70d85319e0188d8503b91f266338d188f371e6c0f387c89ce7145c2cd84728513070414481ee870310dc1c083ca9ce3105c2034e6f852207d2736c4e90a092276272889c8d171a2c52949b58c4a26d42fc85f71ba539ae28f857a9cd32f7c2ef83309ccf065c19f836e9c93136426745378a26139c2988e490a6d370e1918dc29ccb00fc0f049c18c4a270235ac5550aa233e2178c6b505e22a126f4c1751bd1398e0e281f29cc3026c0ae810a9cbf08e411a81c906611ba63748a6a9cb714642384e578a3e1cca72ac11d06421cc2729c3210629394608384749c9f0aac16443a38746224a726cb730aaa2e1a4b6c96d0ab526e64dc86469c970aac19682c89c9316fc0e6821304c1391615085f49c7f19040b7861b05e51c8e18f872294c7298c2004e398e66))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c05f428f93160a3c55147ad807e150c32b47a18f421eb261fcc3f108d32e60568520860f0cb418347a1865a1e82177c61b05dd1eae75c84df09b61eaa651c87d0f1e062442849079946241a657c40904c51dbe080876e890b18cc22584e50c8e38842424c93816602ec00d4c8988263afa041c15f010500060b38000877b12a41de4a458c0a2912638c6651b0107a66fa81e898b712bc74b4c5582623982629c2f51ccd1ce6313873898930c8462447358b9e1cd20f2c15f03c9296e05c8a5a829b19a40a64875856221d209ec5ad02792d1e02b8b46976b0c7468d403b807636b25cbc19706dd2e362648d709547183c5514367971a0d9c1ea83cf17292e366968d2307b62e5a522c60d0c36184c52240b5817a02d42904b63851e07d23e8c0b9000a12a43e849ef961612fa38ec9ef0c1e1c722d3c5a7073e36143068d5096c3165431d83b50a22079c2ad42f78b460bda5afc1f1135a147423947278e4e294a599c63d10da284452382911b952cae26e84c0964712a447849ab876a26aa58ac3251d1126ee19289ba877b02ec1d283bc940307ac0e546ad94021ab42364b13872a0e2a2acc5110ab12c2e1ff841e9613163c0f38cb8930f0c8c4c34b05875e00e4211442588260e64212410384d2098c18f8102960714640028893873e224a378ce990be911ae01e846a870b0ae41c242ef85da0bbc14781c485931bc41644af98c6a2bb63118e9295c3198c1558750956f38542558ab695bf25c430c8e7095b71254490415182b205441908ccc95a336544114aad825610c2520ccdd192607e465d4a378526060c51b86a314820afa4dcc4470c6626e251bc1551d0628da4a4c44d082e25241af48ef8a3225c434989e5037600dc12a88ee953b159c7374a8f873e100a4d5c6370e22134c4d54a89887239fa542c385078529a601c86a693770bd44dd48fb8b4a1caa346c32d11f517ee26085fb0a6916ee2dd868d0ab1295e2048277060129460508126948b0e141e34a1d8b26249250dc431083a099a50cc4eb14cd285e00c823504760a34546472989361ca2509c52712e1282e5058a1316c607ec62d4a13840a07e45b04a0b98aa2d7c0ff8c5288af35f422b8c38940b08b418f826691a3168c468803f0d8127f650c8a1b143927c62ee8e568d5f178435749e38bf6353a4e9c5dd1bf11e8e1318269063e1e8c21149cf9cee109a4e2c1a90dad26f652b8300935f0a446e7499d887226724ccc31d06d5262e307861d05d91dae192876a930f0a841b449518b2625424c2c18309e525fe116843092ef006c293823312e3105c21848ef80ca01bc6c3823691d7006c6a088789193186c30682ea91033564153486f9d3a35647504823864a0db234bc2fd0ca603da0f7c06f03dd0f9e0dc83e687d3150c21341c5838a07c2162c3e90ada25fc1e4428788760a1c16246938a3210021bbc37906ed1a3e25b84f48c0310d420d45658ae234922a6c21b14da0c5a0cac299084502a615980a90329115e28f85c50af510f616f861f06fe02a46a0845687cf0dfc4c343e3887e17b21c3c439070d0f2e2b189c486ef0f8c2b243679a4e0f445cd41e380ca109a0f0cbb513a5070648788ef065a23220dac8c712160cb4475418b90061fdc19687fc81ab208c40b849b1019020e041818a80cf0c7c7664025804a019c06a8977038203c406b899512e211ec23c898b036a26620e0c02501aa26120b8c5ab0bd903560338629054205c417e8a4501aa03bc50240d5854218a40b882fd00ce291406a89fd08f611e45688add036b05dc0da417180ce070407680f302e229520e0c067148a07040778ada8383019c52280d500ce2914300860913fa0bb423d847902ea2b4456e81b5887a1d1a033c025132231c4033407d8a1212d2033c18702e22c7a020c43f0081011e3158482808338942bb80190795009631482a106ee2b5c17e802505a207ec54a40258382294456b802501be282c56b802501d6278c0af808306ee01043048601054218a456b82fd004a037c17982bb004618ac04c80670ad21a4c02383cd03c616ac2f5856d15da2cac58284330d2d010603e82531559009603e8253155a18a41508ad706ee0bf41b383e715da0ddc0da807d008218a41508ad7038203dc3168025085a051417e82bb047e15345078a3303c211fa2a6c1c102e10f9e06882d707cd0d9e0e082a10c522b5c17e8377008202bc07b82d702e207ec54c41c1854218a456b82fd00fa094c01286010c120a8c14d80f101ae07040cc81a106ce0c646f482f311aa141421e8881163d0d9e0938e6d06cd070656b80f101c6070443389e687cf07ec4e741e18d5638ac54241c195ae18a415080d701e20bf415d807d04a60ddc151823f10ce2ac450781b50132284c06186ab1c56018c54e8b1502ea28cc5428af080fb01f433a8377039a099c012862b0c520f340f185ab137a07ec54a856d03820a2458282bb07a20f5457c8b1f0846078401e89e315ae0b5c0788a0b0dd229421bbc54d14ee0f9c1bb454d87ce01f64de823f00f910b601a80be87cf096c53b4377879a2e342134097807a02fa012cad7004a03ac071809702e31434433409795ae00940758b1e804b21bc3158aaf012e272c0108024812f21bc0118025804a182430380c5015a0a84314886f008205c407a82fd057605f40ad89f1012e) (ReplayFast.packedGroup 6 0x7b40ce89e900f203240c28113103a161c2318a31015e2832518c585146127a602c8db908460e4c20d454d9ac63ae2028c0c103d607b450e82af00a227a44a183c10a9927a62c28e3880a303040f581ed143a161402889e91c7317742f649e98c662ae432587570e12250c20f88a7871a27a21e0c5e30782110a028c50b0c82161415488a71c7201442ee8a8d00f22d1c6244e39928622dc385450b8b0a142a704c1171c452ae62c289c50a173aac28540c1943a18cc320858516e615f428589c50182211432587570e1220744a8844709b6271c2308a538a5e2222060ca1d0b0a15f428589c501820cac75c8a530ec216c471c49e9945620762c989388183161432082af0cd228742be850b138a18cc55c82f3103a036c32583fb1bba1d543888b1f018215ba4e2c4910b2627a21a9c3531d71142e2c284af138a17b42858e089d7f0d041a180789d73164c4854eb79d4611b41c5839719253a8e2278d4119260ea41f24e9989e605f42034e978c3202d42364e938856045c749454d928615340908e9380f23a3e211840500ae35a2534c41f14d2108a50ec59714393a260bd8cb89ceb35cc4474e399bca0d4a714c5850f8138262f280788afb178c1e0857c91d702e44754be789be382209ac4d502692666157833717ce352a244c3371331030632084450c3218740b782f3076203042444e0f89be135c3df4db5856636d2056c11b01592fa632f895c937b0cfc03c48df9d6a137c3e348cf863e38e244fc4dd10b51dae19c89328a5b1124296468d892224622f3c1a717d21dac4b981830a1114de2e7853682ab018c0aa4245851209121ddc8df113e237c34688ce80a3179c02884370775237e46f832d115d042e08583ba837f09940df89bc8477269c11d4e01855e06040be854d05e537b605382f29aff0a942f84d6789ba2bb209ac4950269355e19486769a53193433b49238b1a248a455cd4108d91e5e3cb84dd11551c1610c8704983b01bc6b34b55983a305c1028b5491d71d3c4754a8581fe03ec0c880ca941b0c9c0318e268e4f0c9c75b42b985722a1225dc6190c3a37b2183c17b1afd0b2e2528a92852f18cc576420d839e2ad414b87370b5e08320d2c187034904d6272872682170a642c1409d8da210aa005c2ab060e0cb41658a0d06aa027409a810b001612ea691c3250cf134262588a9299833304032464d8a0a143457a808b0c9a207c660c0131ae120162e985cf100932d601c864c8a5b2b842968a7e940f18ac65a860f140d32d620b8519086208cc7388c8b1b0e0c3c1d583991d6525de2268d87072e0ea44bb4c838242320c3574c8b9ce2048c3b4841706222ab419986a31907015c2114701845a1c044bf4c67960a361a61dc44109e5281e50385190cee23bc4b883ab04660c2c73b49779ce2048c4bb4c2f8256187a616c6611aad10b6216801b1a822ce61cb838a84cf018c1338a1f05360a8c4ba815715d622dc2088439081e2ce44a189d6967300541148b38984307ac6944c1b87a232d22aaccf5195615546844be9864a38a25dfc44715c12de664e8ba103f63302525c3d118d527360d58272860b07ec60d4241865a09041824721987630ba345c4950e4d19f61c688e489031204610465d89221a2c21ec4df0879185e26f84628af315e464145db8c7a0c6a2bcc5551915120e2238a4a887b1244515439b840a2de21b8cc3b18590b7e30d86110c2e18742bf8e0f0af108362c4820c858b14740dc847283df07bc4e6423d847a04dc0998be8847b2eb40988bbe83df197409c8131176102ae6c5888280fb19d41b84047806206e4241804d00de01c44d28047058a19f46334047890600c4026806f134a06e40f78e01006206e4023848303de013403789a50bb615c413f80710e4207742b38c670736190416f81d71a4600b41cc8c27003600bc3898e77015601f4701823c80fb03e415f807c847b086c11e439b87360b9a11ece2104790b7e16f8e770879176e0188483009a01bc4d281b903de176c0188483009a01bc4d281b91ce93a1618f83009a2f12841f24d159a820d7a66dc47b08f2336a61dcc3b090211e468a4c3b9a2e11ec68f4483890630ec0dc8c6703722a0a241c5a5090539fe22588fc9cef199c30f8d6988aa114c00d4c678062077428b8c669973186465c4a83950638d42f945db8372176c0ee4c3b837200c41cf81dc890700c42414c118a1a05dc2824c0d88d235a24a2c9450a192a7e54f80970801301e4bf843b0e6526f601b81dc82cf149c115847082bf059c0b2815f02d630ea0b3c9bd02ba059c60849bd981a301a44ec31f045a09923d2c9bd062d1e8609180ad88aa02b2243c7a10f4911d6272844b08ea22742438101030e03040c241ef83de0132017c02f1d1d39b60e787ec9cd70a2c7514e67892221c2730c4410be1377e6138dde9caf0e4c6d94e258bea108c046881e985708b472d4a3d88ee11e4615495b8c22186c2bd481f884628f420f4819903e20642e8895a9c43375c2cc8df584b217d26f6ca850b0537a672786190ee50b1e15982c69b9f0c9c3eb4dad89522442164c2c906a9041e08383068d930cb43648be48e8718943a14d5984ae097c200841d0861354607b804d0122337a692c7a30be1348e047837290bf16342cb885e9a37164c3e74cdd9bda0d22666c1f113620a0c1314cbb802e)) (q (ReplayFast.packedGroup 6 0x182416f41979752392c5dd8c36818303040cb8bf90b0a2a3c52c8b351125030606081ec901324ec24d8954900322fc24d88b4832f03045fc85850bea17f42f681ed0876065a3d0c2b70f410f0601b83c0832f2a3c1cf8e9d0841030606081971c222fe20cbcbf90b3a2fe40608765032e254426d881c832f065c5fc876501811a76461849b1171068e037806d00e2068c1a68ad0832f03043858bf90b3a37e42ea8197108a254440e849b1cea1a720cbc845008220040cb87cf1382231a3fac19b08ad1fc62e788208f9f1f3c3f885cf0fe91f3e2e885d311891dae0208593036908662e8895c832f1dac4008219032d1dae0208593112d1d9e18e876a89c312a447243f3901620242e8893681832fe42ce80c117f2164c1f9878f09be137443484a110f90fce2c282a91c523ad446f8930818339d406081970c6a2fe42c288430e1e122c71482a91389065e02085930fe1030606086231086133c3798197091638a42c9885119463ac2154c39d129a23c41f941978e1e18d40208593105d0306060858510862fe46fc85e30bea0a94154819704e61a744e2839d1b5a396421340c19002210c5fc8df90baa0104311876709c2030442e894d07fe1f3a421c59317d103065fc8df90bc616142fa82a50552065c13980411086030424d85931179210e020859311650306400865f01812006020859311891f3e4fd85c10432225a3ddc1891d611d8e48685d110011cfe5c483d719e51c6e44785d10fc11b961a281b519d1188610c86e486d30da41b581971b29175e07280eb06d515f61d384028aef0e646c243bf93620efa2b8c05b084515360ce81588a93145c5088379176d14be5f387ba8a170e7c21344fd874e361223ac0e50a090fce6be83f287ef01cc38d43bf83e20a0c130435b86b619da020c0410b0a0bac020858507ee17b44b285f5077e0a9c2ce80070a32224a1dfc58500820efc1fb446386ca142222bc4eb0a110fde020858505d60fda1fcc19901e90bae31585ed0bea0bac1fc843b0bfa1cac12c889487f30a842118dbf0d650bae2fa82a10bda18ac4468dd70bc638841cc867705d6050a1fbc0410c8a001442f8dd71b8a22346eb803f0a2e19043158585176e309c0f585ed0bea389473b85dd0bc63a74778433f97a631440998c6e81930bd419f80c905d10fb624a849111fd0f060328e9d0bad0efe449860d0c2618641cf86c1151e16743158e450bda17f4583843f167506f630d81bc877b0e9c4798e4e874b100c1cc8762837b06f423943958b0a39121a9c07100ea06ba175c66911b633742fa842304b619fa170c5ed071e3892159c4af1c51010602081ed8b2607b2156c325055907b62c689588387164c2cb892282eb397c1994041808216140ba833f06a505d62c280411c7239142fa89bb054a070c0d585ed0a1211046b684eb02ea273a0e1c64100820bd42c281ed0bea0a9414e89bb0c8a0acc7568079032e03241b58d6f05da0ba4339867503860b8465d802f17450b86064864516490ace02081ed1d5a0bd42c285f51b2a065c6ee80c905d215dc32082ed05620acc1b586750ce635bc4dd82e11976025c01783f685c316140208ead05ea17d46ca8197019239144dd83ed0e7e03d20f6c04105ea0bac036833f032e03241b58ddd05d2262c6b786730aee0e5405d81ed009a0b820f6c4a903d90e5607a80f906be12a476a43539d5616146ca85f485d701042c285f51d563652173c49512390b862c285ed0bc617d415282a9067e391417084271cb2058c6de42e18c5a190401e8469072e328461383630aca0baa154c5851b2a367c03c417599823892060c6330e1d01460368dd480932a2c26e8ea6808328741548041030603046fc40418552287402884a90b0a37e402481eb00820b8416882e707e605d41ca8c9301f1012650e8051055237e42f285e3095216141a9804907f605bc55285210096031c0598e8900f10d4e50e8051055219042c282e702f62a6c22b894c83d301a40f442e7943a01441548df90bba17941a4894312990aa650e8051095216146ee85e305ce0324154862107e638fc1ca8ca103d615c40c242e7943a01446ee85e30bca12a42c2807900960e741fe4049895201241d283f885530efc0208e910c3a0ef461341ed8c5a16141f98621072a1c4a0c2c62d05cd03062f182a880a306140f6805109c628746ee85e301820a144e286330c961d7c40e89510a9e136c27e4285895e30420c2c051143a16142be818503060a14154c5e501810a1602881850306161450e857d0be60a1406041858b0a28742be805109c617b42f280c1030205dc74882b3154a0ec41df8c27009206144e285491039061625787651756025c07b40c189e6316c03c4051943a18cc55c864b0ec216c4028832b0b0a37941a94051830a014428f85dd147d01460c28051143a03040f581ed07820aa450e88451572142c2c285f5052a20744a884db08c50aa615484748783103c1e04475908601e47498b470826006a231c6330c961d5c3848eb912a21534515870f031214bc3e742a9819238220c2ca1d13a628740c285e31bf1061650e850b030a0aa406081ed1572118c03c86330c961d7c2a787550e221d5c38c895108ea21ea231c6331572192c3ab87090b0a012c6fc8041114e0fda0c2cead00a2030450e86331572142c32587570e12) (ReplayFast.packedGroup 6 0xa546b1818704e621c45de89a10f0d0696444813d001608543b28635018217343ab8741123a003443189a10fc2188441d413d801618d410a80c10b9a1d7c2a787570e12069429787510f1e21f46518869087a13fc5a2838d09c6210409e841e834b069400580c110fa21a422382b30e9635ca159c87d09b628320d2c00b0c6a0854060865f0b9e2bb431a80c10b9a1d5c3a087550cbe247459b81a50556188422d87e0834b20ec26d883e809302e418f870f1925002e31a8215018217343b085b10016012424582b305961f740d242b38c6a03042e687610b62197c15983930ba23ac457c84fb10f90ace31a85cf0a26353c24a8ea68093002c31a8215018217343b085b1009212941658837034b1f9c721850c8093002c31a8215018217343ab865f0c4606940248e7510fa3aa43c740498cbe18d42e7871700922be20d2c0c10e1606943f386211081069632f85cf0c9a2be2005c62d042a0304005848b0566288422c88410a1a0cb40d24459891618d42e687570e5e1d5431185cf13b212f41c682ab092e0f9435288388567030432282fd00161164245867d1b5a2c8c4a686e3073a35f41c3894307ea1e34070875105651166245863501721cec1f28451071a2a144ec876307de340a005c64505fa18b410a80c1001612941658a210f521b9432f8af90c6a17343ab872f0eaa188c0a084bd071a0aac472878309b220f2005c21501822124005862d19462d1451088408017030410a88490ea21e3429d84b70c5a116431a80c10b9a1d842d887570dce002c425ca21107d212649888888fbb1294316863501821f744ec4837894a18b431a80c102821f761c6838b11ca185469447a98c5a288425285cf108214340c38b448f0b227c3c3467d8c6a122c3b189d90cfa1d423b1c49712491d4632f85cf15f1193605c86350b9a1d5c311851302820e343bc8899088a2b8441f84d51079117e1c6889887db135c3d443ad9d5e3a8c727421588be0fb410a865f0c6a03042e68757075a19343ee85d110962ef43c2464d842a03041f6845f075a12943b18615089a19346dd43ad8c8a0bf41d6884b092220dc3a884df0f0920de25785a51a0d0eb63b18619075a3abc6a04763894a393a39cc38107e9185e2238e7e88bf1d8c10a80c10cbe18d42e6875710a2185c4ec85cf1096117c39c46178e121e1430b884a8f570c7c387476387da08543b144bd8cbe144c29a891f09791a96252838b089e14344a28abd01c21a942d08baa8ec7030425286350b9a1d5c32f862310a2173c4ec8785099e0e3426c88e510990fb61f68215018223e43b188370f561d4631a86470eaa1c443ae84ef0eae1c24424884b0ea2360a41bc763018218d447c86470eba13bc42483a7111a27144294763818218d432f8785109e214426e8762903b39640a48e5d15410fb610a8ec7042a197c31a80c1103a0fb432387570f0a2144486884a903b03042548b230dc625341548445089e35c42d0813d106e298448747638b9e2bb2387c2b5045235e40338a50842b1c3c39482148ea30e34160888d10a51ca63b28728842b085432f86350182188c2e687570ec6214424884470a26003441b87508ec718d43a088510922247210ac0c10e1e1d943b182cb04291d8e31a8763103a191c3ab872f12a120760d089748ff3003c06547638172212a387c70f11661ca632280048e1f213c45980c10c6a1c3c1f686470eae197c311859d10961ca46b285d10ec61c2c40e87f891671c3c45980c10c6a0fb432387570e821cbc31188ff120a241c223851313d62924570838d039a234c2e1800c91671c3c459474b80c61d2a459c0c110a218d432f85cf0e52212a387c70f1c2223e2387c70f109e030431a86470eae1c6405c83a70ef22264222884d09ca22ca387c84f018202e4485865f0c6a173c4ec870f071a135446f4a0d818218d44fdc65f15d927be2e687570e82173c28989d9122e353a4f6c1d3080127a61cc8db291e7172c3ac865f0c4623ca4f1cd65000919c60ae8670939f35c44a149c58a2a079c1da855a93831694547495d83fe33424a8c851149224de0e787dc926318d432387570e8224723e7c6230f9e23ca491c4db105920de1558836923b173c48e42c1888e18d4160491d8e2e144c0a08917839a0e342e1490d8b9e2ef2160c51514c20ed42ad82c113d923ce3c08b2b1059237e44c884c91b70f1c1c1838a918b0d0c7004267864e099a242c49509091c9e2fb8726917f148c6104701863e1c021bec37d181922d60388e9a8aef146c2bb4879889e21e2459c4d513dd1d2e26d874a8bf718942fd45bb8c7216ea394c4db0e51229e2cd8b328f670a0c5af47278cd6278a2e1c7270b861eca33ec67d0f19217e6768843836a174c0c5445b8c46144c4ec845b09791a3624b868c8f7f135426e87be8ed724f45de87d48727125440942b3868a06d46518c60818303045fc858509520aa2089c4a908da12a45898c9281832fe415980c114720e841c98d65116e16147228041022601042c28e45068a1dac32282fd159e2b346ae4113864e35d44a18b8d10bd031608980c51c45207628a8bbe8cbb124448b42b38182161417582b28857048432e842b0c3a151a32ec121080d093e3a3824f00cd0ace5fc82b3108618cc4e2864b0eae346c40e8bbd14a6197244bc9430855217e2a388ec85bf))) (q (q (ReplayFast.packedGroup 6 0x21fe1dd83b5038105ce0cc81a90d5d03ee07f80fb02e6032a43ec3ed093a218a439c3eb096921ae6f6821a90cb1b545be8ed490b7366c5be48599716321c0fd82051956335c2f589fe90a7127453f48159276205449c484b8cca30ba40acab51019204e40a85cf102504264708109066521265138b7503f22dfa085c51f021521062088078907316842f946318c622bca31cc63903ce16244b68ab48c6318c457642c985560b223fdc61b1971112e2258e188a771fec29d41f383e61c5c16247bf876a2c220a0c7bf028120de2f88e9d132e109c01f870e86ff0dfc200482f852610d21bfc37f14e520a671e8064904f19bc58847c78d5e11c2095c12b0f8e006a23ac4750a1110d657d84990869106600d841915591ede248893c8f4f17e43db450f8a1e1e9a39cc739083d20061f58d868c6318c431a88008fcb35e43f28a50903b2d9c5258c68900f0e7421347ef80e608dc3f247e7943201e21a5c30106961f96180817b1af11966470865906611f7e4cd85ec8f73123c3dc47dd822214323e8c0771b311f3e29287c7942e1e5a196c8e912120cb446147858f0a25521f6c661125d0ace15983ec8f6f18946e947a9878a0424470807702e91e9e71b83308f333af44a3416d82da313a3cbc41508611e3e21c83328f1b365c21a478589ca252a3bbc95709ca253a39fcca1084d1ca60c1834c85070a0c0014197832e28d21efc73f0e520f7c1ec8b948edf343c5c883d11a251db647081090ed91d2e5fe83d117fd1cfe3948d2b07b62e7a39dc017075d1ca66938b9b07ba34da122c5dd1d16091461c471b8a3a10020cbc1ef03f6065a38bc289153a396a33ecc310cfa2d5a388cc391cb616aa11ac28d04691c3e095847087370e6c5128b6f03fe31fa1cdcca5073631da376c03d075d1b965bb83d5196d09ee3528ceb18520b0c656427584ea09f413d8cc88d7b00845bb46a5923613944904021983632da00fc021003e2eb233ec3d11865193639f8d028b6733cc2d98b888c43166c4ee45fb80ee39022dec183130a01dc1a645b999f632c42a98d0c8ab70e4457f8b108aaf199c4e4453b9d820e9c65f8427006e3454757806500e2106c6c4452d8a0a107c6088dee868f0f9455e894518220d1a28ac79509f7136443d445f88be1e2c26b878888bf137c26c886488b71e5426f887087db1e9c26c88fc877b1cbc3a089eb1aaa16f2121ce0f125a13643db41a5855e3224613413d8236006a09ac6330aad002e09a800b119504d609a81a50016116c31980c10016197c14b85d10fb2002c0d280c10b9a1d5c384813d0c8a0bf417588b90b4a18ac2488a2b071a109c01680cd0cee1a0412e85f1153a1b1209ac1350e5204f20d2c645026a12940d2813d827a002c0608243104a1d5c3978e871491090e1de8243001603041f6845b9052137c3c043ed8c6627ba1dec633018204d425289d9071a0e2c472844f115a1412121c0c10cbe0a5c2e7813d8016231a09ac135001604f41f6800b048620b426e878085833b043b980b301761d32121c3a7017222641de882a827b04d40058243027a04d4005865f0182172c3ab87590f9e0ef416083ed924620a2160c0b905810ef626a882c858320bc39789eb08be20aa09ec1350016030409e82438d3a20b424f84d509ba090c3cc8b230f2d090e7088d3c827b19bc479866f0c66090c4174135826a13ec00580c1105a1a742e5875f0a9e209c22c88290f0206241f64135801613ec09a848b1a7a16941de4135801620b4060800b0b961d7c2a7865f09f62bcc2e88645026a1fbc3e8845b0eed04d6060800b0b961d7c2a787570b720e9c75783ad0a2a14b409a82c114c504d605784670f02062409e8135105514b600588268a2b0e9c51c44fb8016197c06084fb092a22f42e7829689f7002c32f80c115e6173c46344ef8b9a1d5c3ac872f0bf512f6384852c887b00b413443ed8936201a160c1d51a29002e005888e8567137c1f642438b9a1d5c3a0872f0a26276448b8a48842b124449c4141928213643e3400b842a191400581410916090c0d286ed056506961d682cb074e0bf40d283e48487122c32e8497077a169456d4141801608540a08243056718d406085cd0eaa1b843ab87090a7612f4159888d071a1e5421e8870856718d406085cd0eba13bc3ab865f09f60acc1608bbc89f721ac27d85010a2a156a29dc62b14420bac423859917ca222a285c7650009090e32282430eca001400544bd9126270428e8e070a15090e0a0800b0c8a12f4121450183ce21aa27dc859076a21aa25ec0c10c8a169417e8d0288b7062428042b385661e1a22cc645088f111c00242c18c6a03042e687550e221d7427785d10e361fa416087de888f224c4e0851d14b2278c0eb4393805a1b5413441a5903a109a0a0c141094a002c1d3850d084e0f941d681488283002c31a8215018217343af854f0eba13bc3ab85b90c8a0e9c44687d1034a1e34591878502820ace4e28790834b197c31a879515da17441d3888d0c5618d42e6875f0a9e1d7427787570b72188c0a081a50fca21fc439851508962b8442541a589fe06242728b450fc6288441e4141874e2234591844d113202bc09e885b138a21fa09ec4ff0ede1af2005c00b1cce002c10a80c1027a069444486350b9a1d5c0a0838d0b9e1d0432f8635083e0ffc2de85d50be2) (ReplayFast.packedGroup 6 0x101c4be84b5028a03da08dc1071ab60da404a870b064a191429583390492288c08d807d06d625cc2de8a668237288c192812b03b20a2c4118ab3023638b407385d70cd50ce629581930ba6204c24d880a851717ec1ae82770be1046e0ec882315a229d4559811a849320c432387570e5e0924277411b9ab6103c08d84050b5622d2124c1070e1614ac7538e87097a384c318411b9ab6103c2038a231cae046c304847c832714ac4188993101105ee54684710466006a095c0b71c39045620b89f8818b105c51f8acb085630ea04ac107018a067c6c68325022a0cec095807100b20a9404a898d01ce0562095c33b06721abc36f4115864a225430488231ca60a9408a869c818b041c6c681a3018a0ef4411829d025626746f183308257041c1b48d8d018a0ef40d18d5b0d3a05f473884ec818b041c192889515ae03140838d8d03460a2c1a6817b064a0da444a87310cba2c7a062c1071b1a068c411871f020e36340c9836910463b3c14a805f009e068c29581d9064a22543048d5b0d3a031409581cb0426092427c8ea714ed09262e5875715ce1da4473852b03b209244e984830156073c53e42498e12171c431850f0ba6092234ecd8d0d5e1b7c5684193820e36340d1869d05160d340c9817b1d051a760838d8d03460c9444a88231d9e1a7438fc1930d5e1b7c6ca469d8a5607641b48107064a05641b580e70bae1974335ca7b153207ec4ca43bd830639ac1a64369820e069c28483bd06d1179e413880a877b018c6e18a370e3d0da608381a70a1a122c57386470eae1cbc28483250a560da4006888f0bce0ef44f587310baa0e340be85f110a6107a1b4c1a70a1a356c6c68509064a191444a88f70c1219ac2a3876506d20afc27a86af193605c21b4ce5506d119ae19281a30bce1f9c398817d17aa1f1a32fc01918e918e631c8c488a6f1cbc277ca49111d12f631a86250ba6191c3f087db0fc612f43ab44df892a230a225ce5d0e710da64fb86050c0e0c746458769147e11041b442218f06137c41d411389523a8c08941078b26041a0cdc31f045a2a1c502852500c235d449987d10fb1041e277819b00160d2c418822104ae17343ab86e7106221ec42b844b106a041c423434b8cca177461c85f1004a094433b4221863e08b451082210c120d2a29ac22d06950a7e3ab870910f621c42fc886284af105c14f8d87084600e402d825d04ae17c456f8aad023e1aba287c7e10bf21f8a277c19b00162b9c27787ed0b9a1d5c39785d30a6e25dc28744ef83362b9c29a800b0cbe361c1c687ed0ba621c45f384ee8c7308cc49945358336002c29a8797065225dc3f685378b9a1d5c28a86388a6b066c00586450a5614d429b865f88be17343ab87ed0c731ef42f0c66110f514de4e988ac8a6b066c00588630a6a177428f8e8b0be223dc51f84110cfe366c66545358336002c29a845f0b9a1d5c29b887d093a15c63de880c8a6f1fb42e9889b10e114d6322852b1159066e2c9819a8a5f274c0f642ab8b9a1d5c322862511ce2bb43de880d01aa1fdc3fe84bd102105261ce8abd0942274468b850d070e0524210419b8556066c2e7865f11061e545738d6685570aac0cd8ae70b9e197c4ec8aed071a145425288e4855719ac155819b0a5e1d4434e85cb0a6e1d72155c87103362b9c15584df0b9e27ea184c5d507790aae3c489a1139a1e1a0cdc639033618b473e8d76853f105c46e86070c0a10142038a3f02fa15c4357419b8c72223c19182a108b62b9c41a88710336220c24d85cd0eae0aac423822d113a149414f80610ece177c2f842ab8dce18944df82ab097a21ec46e86070c0a39c44b8810104260c220cdc323112a1c7c3048605033617843bd8dc30e521422287c44d082e252475d838d002a143c29a444b91ce18943c187810f161e44155844a8c7319ac44788ff11061e5457387ed0c7213742e98aec91ff2b9c3f685d30c72217457685150fea25242ee838d03be222a335c8ff0a5e220c438849b0b961d5c48287ed0cd61ef2482c883093621ba47fcae70fda174c733887108b6191c3ab889b139a218a47ec625101f239c267453786460a8429b4347873a0d1a3fac7f51afe17c440f840f1b291df603083a113c91c0620b897f0e021864645477b845a1c8c603829f067113663bd84d509b21df23bdc80f09ba1dea456c4170846361c712881f0116231c2d54853887236522fcc39110a5066e0cd88ac868f12841a345f78a3e1c4a277c62309de17e42fb89c290df39b44da428b80e60a2c3e346398c5a198c4fb88468ab3144431c45238b121562158c52305611e5e31688948a4b14943cb444f889e2ce2216c035085920563328a068fd314646ac473d8e7a21ba3ecc08d15ed120e3ec87db0fd21f8415585110c46124424147e7967a1f9a29bc71f0baa14da244c2f509111e9e2a384f28e4f1c9c3d38aec868f23941a3480990123a9c24d8814901325bc4044823833e208a2abc3270aad23e63068db50e990b9e24b82e691e7250c19448e9944e21245b542ef8c32184c17744bb92f2352c4d884ba91bf125424b8920817b003c05e8e268147028c54f44bb814e0ba2158c2b1140108ee3208a6d0472354c11d80770975234e73084f2919706ac17a836e918f0fac28648b387d61412318c88f0cbe18c2456c1ad0d5d227e18f822d1435)) (q (ReplayFast.packedGroup 6 0x29944bd81ff14bd08665f48af30432206a16fc519113e1a4a16cc5170b3618f45db8dcb00ee0a441e1886c85a3293456088a684772db464a41ed811e1b4a0edc95d170907560ea81d3003506de5c28ca7040633b20a9cd75062d053e1948a79062d053619c8cd8821732145c481fb195103160cb8792816b169405a84010daa17c205ac27f0be102b6559856b050501a614882d90aca159c16682de80bb24dc42840178b2601740348641002d01a6041800a802f017431680170cce113458a874f0016053c00b805d162a002c226874f0c36148405a80ac802f005c30c8e97016a0d7c1c6805d091629744f5888e802f042c3a7805d0a560164062815303da06dc00b85a1001222dc6e481db019a0534168806883db042c3a780590c5a053e389839710f2109c0a78676802f1d3c29580c502a6005c0db85670be219cc3bc841d0daa296c06641b7836e03cc57140179afa14ac06285830bc6106c00b88ea818b18b400c887503d6031420d8d7d0bc6160a062c009116e376c062410b80ba18b429586150c3a2e0c02c8d4103d606144a6810a830b280c4b5410b9706350430a862d116e368c11d80c583b20ac202ec05d0c5a0c8444a405d80b2147c2ee8e8b187228fc20a818500ba2b4c06285a102150316316874f0189017628f866502ce01720c2ce8b082a147c2ee8a3f0cca07b445f805d864e01740c2410b8c1e042a21bc9d3048b166412243bd8ee2186c4bf43a58532371c20f4293863e1464615822d167e14944998d75052614d2184c5f50be2161418442b985720f0a1c1c4a11221020634680808703338419cccdb184611dc60f4305860a0ce41c081f9109211ec5a8438196d611ec5a74339944e08140ff8a28860b0ce423d8c15060a2d4a1beca3d0e410dae5598369953a17c21aec98104350d36007873a867732cc5c982031a41049e3f781270819087e10f8df28673212463e432588ce0df41fa43018b8a17a2177c60d05dd08f611e8c3d047a26dc5f0424d93620934180430794de006c0ea83a4860714744f6416d8a120b8441480130756107c0b68d708293128455e81491822064c27a42ad882e2362064c5eb019105b63fa816d0bd609dc1b7412b8d420e041e383830809032614e89ff025603246ca42ab9d9234ea150ca451b8e361214fc1f11bc20712145c3990756309a0dcc62710d102560dc809484930cdc11cc4bb0c8226620f6c64118722b4c5b941c18e962d320d1c4e9081e02720c9c0710822207a0bace0b15020ba4551882f12b505b6274850882cb0abc39141458f8e1abc11888410661031e3b48a3f12e239c4028817d158902b606380ac825710440ba411b9106136c4384115895e1ce206ac5e71009031633285f6817b00b421340ab84523a3202ec05d0179025671a89ad0be1017e03980750bd101660418059020e002c332852b012a018c1938a1f00be3b5a04ac0251ab9016602c80830a56002c2c28e3903d90166041800b020e14ac04a80590a561914041800b0156041c04a82fd10c6045457382cb03421434245829f0c8d02ae04a8765020d025604a81070106002c062864505fa13b40558add1b45025629580d510c6020c00583450c8a0bf40ec8115012a127c753832d190104563e7841708463a2c01685ab02350256041810700162b9c32282fd01aa025408a851f18721774745824505121044085860f025602e43bc841d11ee17c40ce86d51ad504ae2c382aa81ab041c70880830c8a0bf40a2812b0326174c06a4145810602543ab800b0a3e17742d08a3f02c904ae322808305fa002c04a87570e5e04541a2852b1b0e0e340958ced0382210c521412b8a56076440083ef10b10456041834509da02ac08a8cea80b3304c0d082cb0eca0c846d181450256068c304860502f6016411c411591ce020c2958843031604540b68af2848300cc1d74165810614ac1a2885f02c908e62a386ae80bf017c5ac4227844e27820d1c423084e056420a86ec833f105c633411595e638342e440c58642045430c80c482db1d842d887570dce05b426a882b107a0904426416d8ec216c43ab86e7109e20b4120883e82d319941908d49022905962c388fc8107020c06085910a5614bc4314153889e35120a2c1190162054a096cd8f0259046e3d4864c8107046c0418107064a36ec6ad800901720ab420e835e82873504425411b810621740838325010602e4183834d12e6373208bc11702da302a08bc16502d230a2041c107033e020a04ac5cb0b9a18d426f4083820e020c0318e830542370c37f89e08107041c04a8d8d010502560cf810681070da408380950e16356c0a280830306299c41a85870c6a0aaa041c107064a045c1b480950e160514039823900ea046c09588230106068c2f5828b0afe3a5400c814304910a2e6be800904932c9c33b41a3822e14ac6fc81a31d2a006420d83af083d068e2bd828b0b05045e3058c4a8107041c192836b02b60d3c09784b7144638b408b865d01a2039c2eb8a33141e29544ca8af115620c0c0868e7901050516083809506d21c2c08d852b034605141a682931bf2379c41a8e6d0c6a14dc5964145864a04ac6ad864506d6208c56885e30bda37e433d8863028a0a2c1248e95002a006409683af0e620d9a124c24916010a2e6be8657083d09263058009086e160a0a2c40f0846) (ReplayFast.packedGroup 6 0x21dc3534003805e000403e81c70072250c2098b8d01aa27dc0d682ff096e109c01a8649062e054c15b801d007a00cc00186f11ada07bc03d805718862fb402ec09b021e1adc34d80531782080c5a0405797de31646228bc518aa01ac53540038016000c02b82fd0f2631045e1813717d5015e1bb85eb0b3e001c06580570609000e0658002806b17c403e81c70072250c2098b8d01aa27dc11480350e4a263a01ac02f084e01f40e380391286104c5c680d513ee054c1d085ed084e17c436a803480af140c0d74035990a0bf42cf86531d8608ec431402f800201f40e380391286104c5c680d5045200d401780570be202343fc8a0880af03544fb864902f20c5a01ac03900fa071c4a18413171a035420782af13e63afc71e8057011a0ac43208e770bea15742f8402f845201f40e381ad1cba00e4000894308262e3406a89f7005e02343e58d6d0bd61e840018e5d083a06bc28180fb05fa368414c836710c500be114807d038e06b472e8039083a00044a18413171a03544fb840f0bea17c4324815300ae00d403c85e5000606bc2818115078e0c12001c69701e9000603e81c70072199c4a18413171a03544fb8387081e08a40d6807309d6060c0bb867f13e60c5c00586110c360ad400185f50be217a42cf82fd110e000472e86f4800332a4091802f151631046408c7918f600045e1402f83c2017401786f48247315c0fc8c5e80bb3a9c0c4805c8073108c114807d038e06b440f808d0be217d40dc85670072101435c8e8e8073108c20f803900fa08a40e381ad103e02342f885f50372159c09e81230ac6397433384c703922bbc33b421383fe2a520e4c675061a2a5a0e3c41715be284c1998c83083106e62118e3d103d06b608e8da301ab19d43048d7880fb01f418e830b0cea095420b81c7128606e4114840f01aa06b4140899f0cfe39ec27941ad8cce105c20783870be20f2c20440d580fa0c741908255082e071c0dc82290826103c06a807300da19fc11b801100ca2c3c00883af084d035603e867504aa105c0e38943070e06e41148413081e03541408ae881ab199c11b8011134e31cc03c85f1133e023421383af118e13ca03ec6671b76095420b8229038e19dc304840d045e250c2a38ac9081e0c544c48679037229b420983ff0426072406a8d4b1b2a06b403e850d01e60e5c20a888881ab182420680110b0a0a1c2138217011a20a428685f10b42122c2ea80d5110e29da06ac5cb0eae1c243a080d50cde19b42e0876a81ab086406a886e850f0ebc2d0885b118d072630487a6838f13244a141b98452095420b8265039229b42078943037217b427585f508122b1414386f11b2a023428684270df215fc0b7863d05fa2da20dcc22904aa105c2098943070e09940e3801114da103c10986670bda17f42ea830f0f1a26142a38181176a19d474889a7001618f440c8d7b1b6e046c0dc84cd0a62258c2df895e861f07240e3822914da13cc2a3818303020c747488bb7001618f44484265846e35845904255884608a412a8da3103e09543338677061e101c226845508a6183c1858071011a015c2fa85f1003629a41198b0c84ab108c30389f9080e048c1148629103e107c0378071011a015c2fa82551d1608cc26f801a84ab17d42f8862d046e006458683ae8453199c18f84bd045210ac33b802504aa09a4130805b158a17c212ac229063e199c33b84bd04ca09542114265804a182418f82651d0a016c35185f089bf395c2d544db85c6071226ac91312ae06243eb4229897a0c7c33384c9081e135433b831f0c1200942a3821b1af2262402d822889ab12f4209840f09920c7c00a800f056e3acc2a38d7913121d1c02d82690cce272455744bd8e02250c333831f1a921012114c31f04ca09a421382291cc9052625088f1029112ee68e8d1307ae2e4224dc0c113b10eb629d83a7094a02ec22783ad084e01946d5841e891312b4714448383ce32a223ec5171b0a1be44534465876a1eba223c2cf0cfe259a212ce4d171d0a5e060829687d32fac5f9820516950c1e4b088cd060d0c4635a85b8860f339467642c58a0222e213bc44104ed099e1888e16843b3a6427641e98bea09fc23941d58b4637cc27884410c4217f20e9c77700b21e6202ac23f00a907461628db0832316940024157815e11920aac1690e1504f620386b91ad104b62088422823302c431586b3084502c63098b3f014202c42bb84731b0a0e7c76286730232013476c806f043a099208cc6670cca074400481e91c060332058c0b10232150c6c941198ce6184c200839f0726058a058c6130ce602c420082610daa058a058c3e90c26058c449802c814318ac1938063016225d40aa80a11b4635742ab8a2f0d6201d439f40b19b22018c193819114b228e421183990162055c13381d303aa0464096843b1be6111a058ca39073202c423e8306825b04b4212813c88fb168c223441982461062152cd19054a2e421bec56705222692182c30507350dc61be8370837318940dc433198d62d9c1ea8c6c854b0f5468942398dca32f2118c4b709d904866a58979046204842e282390be20a94575848884731044090c33713760c744bc8233055e3a2c126833702420bd44644121863a25e41188d4b066e0cc42ef8239024236541b686fd084508e619b82f5047110560838886872f)))) (q (q (q (ReplayFast.packedGroup 6 0x288414d874704ba33740d1842702520e3401782e9053e18bc01a85cb1ac61d5c15986170e1211844804035806a373a029c8f3103d014601b81ab033206a40d080230a0a11d425780ef01e20364028881f1286033419489c880a3375c011862b14420bac66e85eb00a2002c15d82ef05d22cfc4d789b11c6a108c3688ce70362045c5aa83e90132030c3558e2b1bee014c1788c4c80a72dec662820518f101464cd89610d8a2d541f489af052226c473780990da217a415d8117085224a406183b50ad2334c5c38085198d00de0d081990356140c01b81a9158a378c37885a5088201e41488050807b18ac01e40518c560b04028803d807a1a42028c263005a02041cd403d80a2237201bc1ab0be206640d0862b006e2374274803d00a30004194403d83321d1a01bc4f5059e10e408c4035979e313409b8bf6805f2acc0854023804600bc0b985f0805f00dc01186650c560d9428c88f71b35008e011851911ee18ac44a8665005e097439e808d110210041d58064805f008c28c88f70c562254332802f006e0a9c18e8363003e00d40fa80c90f6500de31588950a320bac12885eb08e100d6284812d0a3223dc01780790302060c21383a70046224c76c86650c5607541748b03086e190c05183f8805f108c20b82bf0a11008e2f8802f006a108c20b87a30b8a14642008399075617d42d181911126142428688a90d4239a4271862b112a0afc27a86d30d4605f40a9802306522e5c62980eb03e6065c3d840238baa16142458329172e314c07581f3047a008a01ac62b112a146401788930fd217d42d181910802107440f85090cca143421882bf000217c411a8015024a12dc03d88a9136200b435085ad09ee0ca41a786c501be0d6c0af88e91416063c361896911160ee41db840b1481008e3e980230c66191c4d58754805f17d42d181910a1218ac44a85431b0e109c12f8037057e0192011c46511d1007e47a88a8803b01d4036807302ee2bac30040018452199c000802f03b2132c31589c9102a3b1c00e8943112e101420f830d0c1e150c1f38549037100760008229005e076400e841f0a86240c2fa401d806a199c0008229005e07644e4862b13ee20546e2840f171a00742cc85a3003e014427983f70045007e0058aa705fa2584241801e803b00744c2814e806b08a4000802f03b220546e28035007a2e344a1403d84520004017866703b200d44e48ec70c5627dc40a8dc5112e13a427583c3070e00e453c801d0bfa053c4c187148073150c2cc8427006e20a201ace250a86107a017c667023a0c840b486770c121762011cebf13e500760dd82648003000440a80011636375c114801d0046250c0dc40239bae13240dc401f801620ca00ec0010c5627dc00e800b1382375c3338897005e0bf44b0801f006a1864306851b0046398c6f88039195100d66eb862b13ee002c44b802f12c20bf44e0847308020e641d58df1006a00e465481f716c6054a01cc1fb0af100d654e85eb142a32a200fc0011bae007431589f70016199c44b802f12c20bf44e489c10452007c4f486f11be20dac01a8401075607b465a84250c92054c211840f081100d631589f7004614fc05e8424805f18ac4fb8bcd004637ca00fc897000218ac4fb801d0016270458d8dd705fa258400f812b006a000431589f7003a0bf44e08dd7005e11cc4328400806b2d945ad8b43170e04cc232402f9382375c761862b13ee002c4b086670c3218340118e6319520c4429f8426803f00046eb862b13ee002c4b08b1b0452397400f8b5a80471924554401f8452000458d8e5d16ca27046eb812b170e11940988b4b1c7a374200ec0011636375c11481b9000200bc1d583a713d2007415786670c5627dc4e08b1b1bae08a425b840f128623845c6841d070e17f429f88650c3e007c13b82d505ca17c46548361171207ec1368c4118ae2f0c0f28c16803f0bfc0a984090be235842238093002a01ec028809709ee065c01a82db02be007c0c686c31bee04346218b5d004607ec3548bb2803f0aec0cb8b670072007c61a826d00a500e60fd8c5c806b32a40358c6303f62d2c5ad803d168500be00089e91bae107c2008427081e250c5c6860d118a38f475f8079155216d44f9401d8002199c6eb8229003a000458d8dd7045206e200ec9b10c560e244a18b8d070e27cc1a084da8003199c03e81c70072104c4a18b8d070e0354000801d055e27cc171834109b6187c2b285610bd9007606a8943070e00742f785f5050615d42f6401d815a0da2000c2290002000e736888880030004333807d038e00e44a18413171a03544fb8387081e0bfc25b802f00060abc4f98ebf00f600d42fa85ed0de217f4048856f02de13cc27b850d003a05d4069806a803b13dc15d82d301d607bc02b87fb1886007402e8b4917c61b1c5eb4035800200bc114807d038e000c01c894308262e344f98341084e103c75f80d513ee00d44038b47050e13ca01ac66700fa071c1148039081e104c4a18b8d070e0354000800313e600bc21380351d7e01ec157855f0b5619041e582dd0be20d84279826d057613dc286846b03de01ac16987fb003a014c5d88c3517b61ba460440538136014c5e38bc1177209f4338409b8d321b7423f8c1880d7315c6208bc317d600f60ae8334806b0abc33385a90c7e24ac2cf85290022) (ReplayFast.packedGroup 6 0x28400d831f003a0eac1cc8d7500fe02342d285a306320c5408a8225010a0bf40bf80f4810b060c71d407f863e30741a98aeb035e0d741a18314803b0a8c74f401b8b32026c00d871b0152007436a85a5003600642cc83c70b46026c160800903061c6c054801d030217ac28e80150142108c54f807f00ea0d4c20780f701fe043416b80ca80ff245414a838d02361d1c718818700fe25843198d63121d01fe31b885706b2358c37989291b4a24fa00ec263044617c41ab84228037026c21385a301360b042d28009122a060c2cc8ccd023606042c2823f0a7e0e641d58dc70152275c08180b502ae0a6c1288423003604342078d69086a1d1c0ad801d023e38cc17e82c7015e01fc4948085123101fe5e8823b066208e4014807f03f609d45cc8ba5086609ba086c9151ae22de4086878482af026c05481030be102a62d285a30846105c2b98d250bd60944388409b8582026c18185a5005a02c42d18599001202a40c1809d922a0272054c62b0d6502761cd8e350be1026e2d2818f031a00b402d80a10162168c2cc8585030200241c6828b0a7e0e9c20e803704ba17c40c18dc7122a017c4698cdd035e02740c8815719fe18ac16d80a90135055e48a886319be0cc41a880f71202185c0ab89128323347c15286a4831f02c431587e90ced06362d2802d016218ac35985990b6e168c00485a5030637a448a839a83070b0425a407992c201e40f388a503121e7a081c5eb02050606191803682fb0a345ef830082f3168c2fa41758cc21afa0b7c3210c7105b60b0827104f105a61b98ed50801057e13f8ed9080504ce099836682bb188c56a84c082ab03343ab86230bc2133a09ec13d10e1053e24f8934827b135c43d40cd8c66033209bc6830e7d04d66788543190904ce07585b2825f387c31485a3065e3914511860f0c1a2f3401784cb03ae3b4450980011d76103c2fe412d895601ca095c12b128e252c55a872d09a604b45b088ba825b04ac4a385d3039e252c2c789db10ee24bc08d855a8257252c1e685a31bfe17bc45d82a10f7d04a6685855319ed049675d8619086102e63838d3f02020ffc1de4017824a01640208129017238444418863002e222c0ef83b5071a121444c887a824b04943ca4129847e046c09285d311061e544e386610cc621ec0aa8846824b073c09781070082174c39384dd1105048e19e89bc823b06fc1304119847608e40fc81fb1701045e3818268822b006c6ba8c8e815702ac385410f87ca00cc45540e581ca1f32039c2fb00e5042e1358dc707bd01ce32d85a90b46042c2ed8daf10c620d444483b503ce156403987ec821b34b42c08d388217176c445407d835601f2040c6a306d901ee040807b15aa0a5a03dc497021a042c08785cf068e01ea087c10b021a0d1c493410d8f6e04342488c990102173c14b410d842a0024085c65d11be042c24586e30c2a23c41ce844f129a36ec15488070836168439c86cf17bd042e24580810182042c6d682e70ec61d0c1c683e48217122c1d383e48103042c2458a93021a0204085848b0c6613ec3ea849b071a14b2086c0810216125c08683ad068e2492086c009048502060868927021a043c2458645010223941c686330935043e086810b00121d8a086c48b11e2116a085c495110503ee2d0844a81cb13943e240df949e2e2206ac88f01822922069c0151d6e0d32066c0410b99032620b821d0ed1031631e865105421932061c51909f902b61b1864c81472a740e8409b8c560dfa046c3ef0725021624889b880fb12c4286407b8012249203cc953118101ce4c38b63195101ae75f8164803f27c400f40698c7a369a032c31f0a6901762cf8e3880af2fdc3298c0080a7166c15e888d114e0f841bc82d9148d00e600089ce806b14641d1402f916211ca011c2af10d50026004850d0a12008c315802f0b462b946f981d50bea15dc4b284410ca20f0c2f48a111ce6293423e8e03059a014c2658ca107cd00be28580090a12008c315802f1bae00d446e86770c2602c42008a89037100d601180090a1200bc6eb803903720e1c01a8e3d08720194009841b138214341d5800107fe0b842c28e5d0ce61a84245862b065205b43fa82f506b6037c034875310c21dbc35e867d007b0b0c4194039804600bc6eb8035138209742f885d51122222c447813510c500d60178dd700121424011842315ea10e422b80350e8e32bc2f84035805e270421380090a1a14240118af51bae108c21c85fd10ca1614000845706f62e341ff848b007217c45be89af0d4600f41b788cb01d6031441886fb0c8d00be0048509004600d40178423084e2bd421c854308ae00042fa805300733654194402f806a008c12f802e806b002428480230c56237433b8af5016200be74e80390be90026011862b005e00d400485a50a86109c32a8677000a02c401c405186ce03c42d9400980a217b44b285f50a0600bc31580531b36069c2318e9d0012109a029c259006f02c44e440358b4600d46c28df30bea002401b80518de21412004cdeb001210ec65040378b46140c2fa80931be600bc315867908c6096435d40358b4600bc309860d065e17d44b2867904b2268a017c02f0b4612c446b402f806e14140d58051006e06640d481a1030e122c07780f101b2129407280cd139217b42c285f1052a375c011862b00a6)) (q (ReplayFast.packedGroup 6 0x14640028181003601fc6c2824505fa0d14052865919da21fc67c4005818a00142cc803b0d2637143b68007039a218c00480790b0a20c4323875d0d9a1c5c445883503ce0084107403b90c60314004800700f200142cc85851062191c3ab8709071a391c06280050b32146432c85430e2e1914003800910c6105c51f842310e617ac0168118800b03141228025018a1b0428c86650c8a001c0028863001201e432c803b0bea07a4056403b90621b041c6803d19c6192a003c0c5000e030c2cc80f50a321dcc6e2876d0a8620c42c28645000a218c47780bd0c8600ec1f2835f0916111432387570e3201447698cce80a30024276887b0d3e0ffc0288aab0382207407281310276130a01dc02509963714332803b08ce0d9a003c0c501ea191400280070a7637446674007801603140618599000e35fa061c025018a367432280f5000a15f426580c301fa1864309860d007614ea07ec4fd018903d60628645009e006c06140c580b2222205bc321016b009444a40b1804a3572054c0251a990296431858f10c6165c4b040a38b66218a050cb0b0e09027e0128da280f701ec75b409d8722218a03dc0250cd2288433b8d290a1a05cc03d409b8376132c0934097804a2882040c5a51382224c2ce839f0a320f04213407b8a4e0054008816702f60ca2025c2bb020e2222012c09d009601ec012808107e217d2040cb1f00962b5c03d80ed04e6219a025c07b004a19d4040843d00950206752807a809701ec016807b15ae039c079808110c6012c33a86290c5a056404b809b013e28ec4d48a7b02721ee204fc04b0c5618a4443409b804a272c4ea82471759025e31487ea81032b5c076807a80972b5c03d80ed012e026c057809f01022b5c17a807b009603cc31686a310ae399c0128af115860d4452a408180f6012c56b80db01e6009433a862901022c5a04fc62b013e03042ee81c2813f218c24b8ad700f60094315862901e62b0c59885ab1d4a159c53d81f91531026e56b807b0c5a026c43180f301ce279c28680788137026c56b80a313ce18b4286865c813701ec1f8809a812f2b5c03d80f315ae027c04b80a1014a2c7c316845d09f224d2052c0a30c5a19744f340a18c5a028427c84911269028e073807a814301ec0128afd07de17d204fc0970c5a2b5c4318079163e03cc03d409795ae01ec079850680f7264403d8213012d027601285f080f701ec01286750bea17c42d0837d1362098453b862b0005026e01285f480f7264403d886314e218ac316809b160a027c04e8a76813f18ac32f409d804a081455f409b804a2afc315862d06f60c4c1028a76812f009455f408d887e1a1203dc299032a180c20f40258c5600940ec800314ed003603d800c810b04442824063864e018c6238085004a181450f81171cd2153405b86da810b0a6c113407f83020a4c0274079893a053a02fc0cd0eae188c40740538cc2392201ec6670c5600046ab40378e92014c2d184f1006e18f401e403780be168c02984f1006e11bc168821e80bf0bec0298009025e13b2029c07900e6017c06c82f70b4625f46af803715760bec197860d179a132c6c2860b0aee348c04b8179053a1cf40978053078e17bc0048ca903c20394094879080bf01e42d18d5f006e2aec17d832f0c1a2f342658d850c16348c04b812f05ee014c2f7817902be01cc00480f506c2017a03cc5a31bfe05e401b82cf0b46014c2fe8179006e168c02985a70fbe057c2f7867f1a62002403c84bb06760ab435240798b4605e401b88d100a6169c3ef815f0cfe34c4004872b037a132c76882ad0f4a0eec196818b05561394095405f818a09ec457403780be006c2d385f502be00dc5378517150627f201bc05f0a82184c28c862b0c36183401b8df31406006c2fa825b084100de02f86130c5619dc02f85190c3200dc202805f0a2e146400d838f1be5017e00d84731bea02c433c404f803629bc02780a31d2a17ca027c1811bb20bf4005801b0c560d14466804f0b3a145c00d818105fa017c0b481b680bf0bf46768ca905460804668404f868a233456783070c860e146548961068a23341838ced13ea15446774037803600dc6eb803d916a17f201bcdf5003700dc00d854304be109a011cea10841006e00d831f0b32017c18183bf05be16942d181810012008c00582fd12c200f42458de90906051a01ec009030216642d180a10046006c16f800b063e017c18183bf05fa32a403c801d0802186c03f851b0c32000405885a5009e086c0538c0f007a3182027c00b12c218ac3e88a570abe060c2aa402380120604050801b063e007402f84010c3601fc16f851b0072183430c859906060efc2d180010b4a16140118d890842013c01680610e9a0214195831f1c760b1c245810104ce098414a808d0d12215a046c11b0fae135409f85450dee0d5442a408580be100400d831f05be146c01c80010b320c0c1df80a1084201842d2802d1b12186c2d180090fca23e412980eb0139017e00d831f003a0b7c00080a1016216942d1859903020024315853f07320e9c1d5808d1aea01fc04287ab153e029458c809f049a0c5402f8ddf030603f202fc31500160bf447687d112c232a402f86cb0af207ec212408580120604050801b063e00741d583991aea01fc04680010b4a168c04280a7030603da042c0090302) (ReplayFast.packedGroup 6 0x1e6003846c80d70ecc431406387a2218a030c3d510c5010e0218862808b0114431405f87ae218a02dc3db10c501661e9886280a7163c43140418b2a218a01ec3dd10c500ce1e78862805f0f644314021876a218a00fc49310c5007620b887a8037199c43d400f90c621fc471875b03690036085886280170c7c00e800f033500262f8843f014900060008890800f113443d400180b20002002c08702d90006019800703020004003800b00120014380807a800b002c002800911060004003801b14de146459f80cd0eae1c6402d807f10f5002e0028001000e00cc0f98645106a222c0f38ca903020bf2003c00d1112001c0008519001220943ab870900161a4c47d877318c9002e3f68009110600840008007104a1d842d8800b02421e543dd88568017001c0008009104a1d5c38c88831b82105c029887a800f001400680410b1a008444240058066000428f8dd70b3230e4017801f1da1000601984590016001c000803d10f6001406687570e32014c4414001800200cc0c080050016000401982af12f20c746a58337049237f405382f30c1a026c3b9400b801600160008033030200140108d8d1125002e0008033030203343ab803d0236188c4478ad50f6a1fb2000c03d0066000402c805f0016006c44180cd0ec216c43ca885703122b1a02fc105111d016622c80328003002c06687570c4601640aa84cf0002211202cc03d001603343ac86230236220c0ba800710f500fe0388669026d00f60048032800f00cc01a844d0fe60e9c05e80068067003444440218102001200bc6191c09003e4f8822d00d6008429281090822177c221400d807a005c031805f00b20104006852b0c8a020c20b800100f23a2c03f800f00c21df409289e50b5626c401f80330752191432e84b5165101fe33281a51ad239c43b480c701921b646d4860d00ee01fc179408380b2017c0318017001a01ee43d8883019a1d5c38c805b8172014a00bc05f0cca00342958645069600ec00b805b04ba17d42f885ab050a1aba00bc6450a56003402f806300b200f404b807b0696095c00b866f019a109c2118411010605c42f885ed07d630443a3408388460ffc43d87610b621e8c14a808309c614240c3835910ad020e3ab87190e8901ee04b86650076095c1a58aaf04be096441b84270bea177c2d583eb0fba22ca03cc22b1425018e006806300bd00f602f8665007a003202fc05f00b203343ab872f01aa07343a0888f0b9e0034289804113d60e342e18079012e005a02fc059008203343ab872f111e27ac1c6800d084e097418440538f2a3944423400d8fda00340418053008203343ab85d30b8e1cbc2958003111e25bc29e888b071a109c1258c3880a7003404180cd0eae1cbc020852b00062922027c40510f5003602787ed00a60164020800d0e5e1314447400d81661fb4165805300be198c3de800d0f9e1d94295819f0279017e006884680a71d5c0668058809f0034194804f0b9e174c05a8820809f00341948107019a1d5c3978041009e27ac05a888e809f00341948107019a1d5c3a08623071a013c447807910f6014c3c180a10ee9013e6c380178a2a017a006c085001a041c0668757002e00041f6845f0ae1005e006804f00f600d40008017020e03343af854f1c5e205c46f877f09fe200a03dc4a51d6e08cc293897100f5013e056800d0cd2000405b84a5009d02de43d8661020e03343ab8623002e13643f884ce815b003408380cd0eb2021429583f302ba000422f4085801a02cc0838085015a12dc26b8154810b041c06687570e1214ac73a8193000221ec2fc8863095e0214139400d816e0032059c0170fd902c62478862815b000443d407b894a01ea054c7ed106a215c106888a814b0d9c1fa8862813f21ec33380b0804b009408e408d804a0ae203fc025038901e601288dc80a30094141404f804a34a2025c0250ddd01260128e62807b00946bb403b804a19da01ac71d1c2200d42548807009e39744e9803a806b00f45918347073a044c18181d3163a12a41c58615088a384401a8807083e0ffc02580a900a201640244051804a0d14276887b0f8623344af8c2d1a2214cc3408c8c80970e7420f8807164612a41c5844f083618546dd825d17bd00d604f8b23073a00d425083830292274421387ab08a210b201acb2310f619841ce80350f861ddc02584a91b5a044c1c587ab088a107c1ff84bf0a96014458e84d080a30e7440c8233100e30e4225404b807a01fc0404035804a2c8c01e805913ee002c01a8049809605043cc879d117a228c0c4868a807b00941ce84a91a8e36b4059838b0176183c30e803d0286201c20f80490b8a08ac72e87cb10721ce2024c03d100e36b405d84a9089e0e741c580b309c2351c38780491cba0c9404683fc809300f46d6839d083e104440384a90716183c30e844f09c2012402d8c390e72039c06780e105da0a3c09184990dae220c6c58d00807b00f4027c39d1a8e12a440380fb055100f6254839d0716113c6d684e1009200f420f87390836039c06780e100ee01d44c58a2d069100f6012839d0952138475b838b0c3a186430a860f03d606144a6403b873a1ce2010c165045a01ac351878e800f0e9c4318d89053204ca002c0c510c60024003807902360014060888f15aa2bcc2e88645009e1fb2002c0c50c8a))) (q (q (ReplayFast.packedGroup 6 0x36c073802900fa00641e28089003a01b400a846d1cf601e40a884f31d0208f421185f102fa054c0558370801f029c038802b012201bc01481f500fa00641e28083011200740368015006e1844306800f004639ec27984230be205f42f481cb009e076474080970042028465489b30f35003e01580a700e2007400a806d0052032c07c807d00320f140418241004e003a014c05700ee00da013c015003a004428680bf00fa00640088026800b0074002803318d900160158089012200145e48bd117962ebc1618351009a123401840058052004400e8139006634b46a8806b000900ce058801f1269003e007802f9a32344c0198d0e8057029c0388019078a00ac0418ecb014900ae056806d002a032c00e80f7001302bc004402181561434347802d067e007c062401d803201c41e1801d011e021200ec08f014a00740418eca803b020c053808b007e024c038806f002a36ec21185f10bd2171400e802b08da183c01b8077004100b627288828043029c00a808b007e36ec211806f00e2024c2f885e90b8a0074015846d0c1e00dc036868f00fa07d406b86b9033a076404b8371004202aa015c06d011e024c03780e3029600dc740861100ae2a4418b81f501850026009802b01c603ac2868883001200bc00f4009802600bc01580e701d6021402c807702c62e6c0048d27005a11a40218c95040a07ec66f80511979010e2a1804a801300ac00980eb071a0022016c02d192a08140fd8cdf197a3a5455980431d950026017802b00b6020c004405b8026039c05280a7016d002601780130056039c05280a70792004c03b80e700b6002404b808080b7011c02d8d271a1e025424680c480b7011c0518d1900b62e42051c095013a028a017c0cd00ca026c01740cd8056006e0738012801f006c007400b8036002a01fc01b007d02a600d80a880bb006c43f400180ba0002064c01b1a61031e00d87d0818b006c19640b59a120002056c877000102ae00d84868147006c0da40999a86000204ac01b11c5020600d82ce80fb006c392407b9b4e000203bc2f9000101a600d832880cb12cc0004063895a000202fc46f00010166327800080af18fc00040558c7a0002026c01b1201011e00d8344808b006c42b40438b36000201ec653000100de18d80008063006c450402f87fa0fec1bc800107c617fa015c001005216a40008c05005600dc0178b4d041200c2017c001003600ac602802f17ea0b3c33f8037012223545f881fd006307645f6402b800200a42f6802b116a10fc6018bff08ee12cc600402b8002301401484890002006c01e85fd12ca00ac014801305f212cc6d385b7180218445f88065058a1234018403d800201a4014403180360d141968bfa805f0804105820717e22d340238bec8057000425380298002004c0148c0500ae00ac5ff8061169a036c23d8bd8805b150c343402b8056371c00080290b3e3012015c001002600a460280570ca62ff402d8033169a2ffc01682bd11c21082014c013005616140148379174e17b2014c58500262ffc0408059005100ae5fe803d005e2d34014c0f31801009e0b780aa80472adc00040138002162c009802b19e5004e00d8001015a0a6401880291952004c255802700ee01c41b98b891bfe1eb40ff802319a900c600d80291952004c013807700e20dcc5c4802b19e60a6421f8cfd1a0a09f43e88ce7009a1ffc022804319aa10bc75082a70d2a01545e7402b8002004c013807106e62e240e680ad09560ec402f8063014604d43434027800200dc0008013015a12ac343865f03b233c41e1823f19e6028c1ba80dd01d200b40778031184a2fdc5e78c6303ba02640158027036201ea026c0ad02d6058403e8c24805300040098e1f0129004e0008037190a000c64280ad047e004c66a8029179e098c1028b8901ba03a40778c2517ee318c37582bb051207e46544029805a08145c4401380262f3c000825d15b219e2009c001047e321405680291c3e0a8c14d80b501ba03a40778ed9009a30945fb8c6319e200440098099004e07c41e38695195233cc1ba81b2816b000405684ab01be32a40f880191d9602d2056c001057a33fc06380ad018a2e22056c001018e196c05683c700e22f72063ccf3000233fc02c8d0300c22e240198cf1006e0c6c06986d303da18fc03680710a1a13cc0658d0108f23092062c05b1b8e33c205dc0bb00421e52061c00100360d143278ca903b6008424340c1993e2dc40308c90817b12ac00040bb8002001c70a40b79b8e236a010c001003600dc42b88890042220c0c484ab10ee0af441a80a9111618ec0f38097108e30fc16440218002128c15e888b006a00841d289db0b6e20d40f38cb680fb036463140738106222200dc001003600dc444401b800201f405b811b017602f404e8073091603041ca8c711b02223c00d84490e690306000809d00e6122c515870d09ce1fb404e804113bd02f605b88708177386c00040b98e86223a05bc12d0001014e0298000816b0f1c05140b38b3e0002056c0010b3e0f22053c2bd0001028600080730f9221fc00f8cf4801b039c006409b8b520002043cd2f1a6a01845ce4085800211bc31e800c810700dc000404f803a001c027405f9a06017c5c44081969a301402f8bfe80ff207c009837b03c501ee25c869480a700dc029804112b1) (ReplayFast.packedGroup 4 0xc02a80088007003400180bd003611b2001c035000e00140418011012e000a008c0070fbd000e05e805300060764060400d800e183c004c0bd00bd001e0048005000e009c041809703b201e41188003005a325a003c005004e025c334850d0032008c00b40058056001c0088004800f004c27b8005003a00d402e801f017a008c05b8079046200b46994005806a02f4002805f0c1e0154006846c800b02ec009800709ee08c42728021002a3b54002810e802b004c00f84e509ee08c40038021165e00a407b86ad00ea0052010c013003e2cbc0148031003611a45d0804316f232740248051040a15b40104007802613dc1c580070462007c2728d348027003c0198011808e02f400e8013016e00bc00840339cf6220a012c665119e1ccc18f822d0066031c30c861b0c1a093c0124033950e233c399822d0192186c033401380462442006c00d002500c60688012805f03b4009402b80ee004a014c0590025009e01e80128047038c0094021829a0e0419c8480803b004c07880a6802b023400a4019816a143401d850502ee06a40348145103e01fc01c4015805a021a008cb911a26018468c400f987e0112002c01900de01c400e802b0106029c1e2802900fa07d400780e701b60044120802f0a1a0012008c02b0022029c0388091001e)) (q (ReplayFast.packedGroup 3 0xc396873709a616bc29180110421000e0018835001a00044458511000e21c404e8041008a27ac29c888f039a002c00788470d920014008c2951bf50026001800d0002222c288800710e202740208045005620d400489eb0a72223c0e6820500161b244234009800600044458007005620d40068871013a010429580450e5a1b842698be50a46211c00485d5004a02e2006c001005602a2004c003012e20ec11084d7013d001e04d800700c61f02003c00301360004441802b00ca17bc43888351116079c24685891985000602a807b0166015404c800302360104000888f0e86027443840058b1214442dd4003800e) (ReplayFast.packedGroup 0 0xe600ac00480070002222c020883503ce))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29062 : (runProg 6 (evenMask 217) (s29062,get4 s29062 0) p29062).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h63 h64 h76 h84 h90 h102 h104 h107 h110 h120 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4309 u26 26) u63 63) u90 90) u127 127)
  have u67 := (R (R (R (R Z4310 u26 26) u63 63) u90 90) u127 127)
  have u5 := (R (R (R (R Z4311 u26 26) u63 63) u90 90) u127 127)
  have u69 := (R (R (R (R Z4312 u26 26) u63 63) u90 90) u127 127)
  have u20 := (R (R (R (R (R Z5087 u26 26) u63 63) u84 84) u90 90) u127 127)
  have u43 := (R (R (R (R (R Z5389 u26 26) u63 63) u90 90) u107 107) u127 127)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s29062 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5242,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z977 20),Z6200,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1885,(R (R Z7163 u40 40) u104 104),Z1885,Z1885⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z337 7),(R (R Z5401 u26 26) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1158 71),Z6396,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2207 43),(R Z7522 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3321⟩,⟨⟨Z599,(R (R Z5616 u63 63) u127 127),Z599,Z599⟩,⟨Z1459,Z6620,Z1459,Z1459⟩,⟨(R (R Z2480 u40 40) u64 64),(R (R (R Z7760 u28 28) u40 40) u104 104),(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3645⟩,⟨⟨(R u71 Z749 71),Z5984,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1698 65),(R (R Z6834 u40 40) u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2664,(R (R Z4937 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5309 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1049 u5 5),Z6244,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z7244,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,Z2965⟩,⟨⟨(R u65 Z418 65),Z5436,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u120 Z1223 120),Z6452,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2279,(R Z7578 u28 28),Z2279,Z2279⟩,Z3384⟩,⟨⟨Z641,(R (R Z5692 u63 63) u127 127),Z641,Z641⟩,⟨(R u126 Z1536 126),(R (R Z6676 u40 40) u104 104),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2547 121),Z7794,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3754⟩,⟨⟨(R u76 Z797 76),Z6032,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u102 Z1751 102),Z6878,(R u102 Z1751 102),(R u102 Z1751 102)⟩,(R u120 Z2698 120),(R (R Z4965 u63 63) u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5334 u26 26) u90 90),Z141,Z141⟩,⟨Z1077,Z6304,Z1077,Z1077⟩,⟨(R u71 Z2023 71),(R Z7310 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z3059 121)⟩,⟨⟨Z493,Z5492,Z493,Z493⟩,⟨Z1355,(R (R Z6516 u40 40) u104 104),Z1355,Z1355⟩,⟨Z2318,Z7627,Z2318,Z2318⟩,Z3469⟩,⟨⟨(R Z677 u30 30),Z5817,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1590,Z6717,Z1590,Z1590⟩,Z2596,Z3803⟩,⟨⟨(R u65 Z849 65),Z6092,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z6946,Z1797,Z1797⟩,Z2743,Z5031⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5361 u26 26) u90 90),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1124 u118 118),Z6352,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2157,(R Z7444 u28 28),Z2157,Z2157⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z583 76),Z5547,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1384,(R Z6562 u28 28),Z1384,Z1384⟩,⟨(R Z2370 u38 38),Z7727,(R Z2370 u38 38),(R Z2370 u38 38)⟩,Z3572⟩,⟨⟨(R u7 Z713 7),(R (R Z5868 u63 63) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1640,Z6780,Z1640,Z1640⟩,Z2643,Z3864⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z6148,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1846,(R (R Z7063 u40 40) u104 104),Z1846,Z1846⟩,(R u120 Z2855 120),(R (R Z5198 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5271,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u20 Z986 20),Z6212,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R (R Z1895 u5 5) u38 38),Z7174,(R (R Z1895 u5 5) u38 38),(R (R Z1895 u5 5) u38 38)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z361 71),(R (R (R (R Z5407 u26 26) u63 63) u90 90) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1167 71),(R Z6410 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2213 43),(R Z7529 u28 28),(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z3333⟩,⟨⟨(R Z620 u5 5),(R (R Z5637 u63 63) u127 127),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R Z1472 u30 30),Z6638,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z7765 u28 28),(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3708⟩,⟨⟨Z774,Z5996,Z774,Z774⟩,⟨(R u65 Z1704 65),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u20 Z2670 20),(R (R Z4942 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5317 u26 26) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1054,Z6260,Z1054,Z1054⟩,⟨Z1977,(R Z7254 u28 28),Z1977,Z1977⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u65 Z428 65),Z5444,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z6468,Z1235,Z1235⟩,⟨(R u76 Z2283 76),(R (R (R Z7592 u28 28) u40 40) u104 104),(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3422⟩,⟨⟨(R Z649 u69 69),(R (R Z5707 u63 63) u127 127),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1547 u90 90),(R (R Z6684 u40 40) u104 104),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2556,(R (R Z7809 u40 40) u104 104),Z2556,Z2556⟩,Z3762⟩,⟨⟨(R u76 Z802 76),Z6046,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u102 Z1756 102),Z6888,(R u102 Z1756 102),(R u102 Z1756 102)⟩,(R u120 Z2709 120),Z4983⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z5340 u26 26) u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R Z1100 u30 30),Z6316,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u57 Z2089 57),Z7349,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R Z3093 u28 28) u64 64)⟩,⟨⟨(R u76 Z525 76),(R (R Z5502 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1363 u28 28),Z6528,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2336,Z7659,Z2336,Z2336⟩,Z3501⟩,⟨⟨Z689,Z5828,Z689,Z689⟩,⟨(R Z1603 u127 127),Z6734,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R Z2611 u118 118),Z3823⟩,⟨⟨(R u65 Z856 65),Z6112,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1816 u67 67) u107 107),(R (R Z6966 u40 40) u104 104),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,(R Z2767 u118 118),Z5037⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5376 u26 26) u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1128 u118 118),(R Z6362 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2171,(R (R Z7463 u40 40) u104 104),Z2171,Z2171⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨(R u76 Z587 76),(R (R Z5571 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1388,Z6576,Z1388,Z1388⟩,⟨Z2429,(R Z7737 u28 28),Z2429,Z2429⟩,Z3609⟩,⟨⟨(R u7 Z720 7),(R (R Z5934 u40 40) u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1654 u128 128),(R Z6796 u28 28),(R Z1654 u128 128),(R Z1654 u128 128)⟩,Z2647,Z3874⟩,⟨⟨(R Z943 u3 3),Z6160,(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z1854,(R (R Z7077 u40 40) u104 104),Z1854,Z1854⟩,(R Z2877 u127 127),(R (R Z5203 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5291 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u20 Z995 20) u28 28),Z6220,(R (R u20 Z995 20) u28 28),(R (R u20 Z995 20) u28 28)⟩,⟨(R u102 Z1900 102),Z7193,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z366 71),(R (R (R (R Z5417 u26 26) u63 63) u90 90) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1174 71),Z6424,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2245 43),Z7550,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3353⟩,⟨⟨(R Z625 u5 5),(R (R Z5649 u63 63) u127 127),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨Z1487,Z6652,Z1487,Z1487⟩,⟨(R u57 Z2509 57),Z7773,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3716⟩,⟨⟨(R u76 Z785 76),(R (R Z6010 u40 40) u104 104),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1726,(R (R Z6851 u40 40) u104 104),Z1726,Z1726⟩,Z2680,(R (R Z4947 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5322 u26 26) u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1064,(R (R Z6276 u40 40) u104 104),Z1064,Z1064⟩,⟨(R u7 Z1995 7),(R (R Z7267 u40 40) u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z467 76),Z5466,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1276 121),Z6478,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u76 Z2287 76),(R Z7596 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3441⟩,⟨⟨Z653,Z5768,Z653,Z653⟩,⟨(R Z1577 u63 63),Z6694,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2576,(R (R Z7825 u40 40) u104 104),Z2576,Z2576⟩,Z3778⟩,⟨⟨Z811,Z6060,Z811,Z811⟩,⟨Z1765,Z6918,Z1765,Z1765⟩,Z2723,(R (R Z5001 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R (R Z5346 u26 26) u90 90),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1104,(R (R Z6330 u40 40) u104 104),Z1104,Z1104⟩,⟨(R u121 Z2119 121),Z7392,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3107⟩,⟨⟨(R u76 Z575 76),Z5513,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1372,(R Z6542 u28 28),Z1372,Z1372⟩,⟨(R Z2345 u110 110),(R Z7688 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3519⟩,⟨⟨(R Z700 u110 110),(R (R Z5842 u63 63) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1614,Z6751,Z1614,Z1614⟩,Z2620,Z3835⟩,⟨⟨Z883,Z6120,Z883,Z883⟩,⟨Z1822,(R (R Z7027 u40 40) u104 104),Z1822,Z1822⟩,(R u62 Z2781 62),Z5047⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R (R (R Z5381 u26 26) u63 63) u90 90) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1137 7),Z6374,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2186,(R Z7491 u28 28),Z2186,Z2186⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u76 Z591 76),Z5582,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1392,Z6586,Z1392,Z1392⟩,⟨(R Z2451 u127 127),(R (R (R Z7743 u28 28) u40 40) u104 104),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3614⟩,⟨⟨(R u71 Z733 71),Z5962,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1658 u128 128),Z6804,(R Z1658 u128 128),(R Z1658 u128 128)⟩,Z2652,Z3878⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z6178,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z1864,(R (R Z7102 u40 40) u104 104),Z1864,Z1864⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),Z5216⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5301,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1032,Z6228,Z1032,Z1032⟩,⟨Z1914,(R (R Z7210 u40 40) u104 104),Z1914,Z1914⟩,(R u121 Z2961 121)⟩,⟨⟨(R u1 Z389 1),Z5426,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1206 u56 56),Z6434,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2253,(R (R Z7559 u40 40) u104 104),Z2253,Z2253⟩,Z3375⟩,⟨⟨Z631,(R (R Z5671 u63 63) u127 127),Z631,Z631⟩,⟨Z1498,Z6664,Z1498,Z1498⟩,⟨(R u121 Z2538 121),(R (R Z7787 u40 40) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3735⟩,⟨⟨(R u76 Z791 76),Z6018,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u102 Z1744 102),Z6865,(R u102 Z1744 102),(R u102 Z1744 102)⟩,(R u120 Z2693 120),Z4958⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5328 u26 26) u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1073 u69 69),Z6292,(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u71 Z2018 71),(R Z7297 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z479 76),(R (R Z5472 u63 63) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1282 u90 90),Z6500,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2299,Z7616,Z2299,Z2299⟩,Z3447⟩,⟨⟨Z663,(R (R Z5778 u63 63) u127 127),Z663,Z663⟩,⟨Z1581,Z6712,Z1581,Z1581⟩,⟨Z2584,(R (R Z7845 u40 40) u104 104),Z2584,Z2584⟩,Z3784⟩,⟨⟨(R u65 Z840 65),Z6076,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u43 Z1782 43),Z6932,(R u43 Z1782 43),(R u43 Z1782 43)⟩,Z2735,Z5019⟩⟩,⟨⟨⟨(R u102 Z288 102),(R (R Z5353 u26 26) u90 90),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1113,Z6340,Z1113,Z1113⟩,⟨Z2136,Z7409,Z2136,Z2136⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z579 76),Z5526,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1376,(R (R (R Z6552 u28 28) u40 40) u104 104),Z1376,Z1376⟩,⟨(R u62 Z2358 62),Z7714,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3525⟩,⟨⟨(R Z704 u110 110),(R (R Z5856 u63 63) u127 127),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6764,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2635,Z3860⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z6132 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1832,(R (R Z7048 u40 40) u104 104),Z1832,Z1832⟩,(R Z2848 u56 56),(R (R Z5193 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5395 u26 26) u90 90),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u7 Z1145 7),(R (R Z6384 u40 40) u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2196 43),(R Z7502 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3317⟩,⟨⟨(R u76 Z595 76),Z5591,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1430 76),(R (R Z6610 u40 40) u104 104),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2461,(R Z7752 u28 28),Z2461,Z2461⟩,Z3619⟩,⟨⟨(R u71 Z742 71),Z5972,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1689 65),Z6814,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2660,Z4924⟩,⟨⟨(R u20 Z971 20),Z6188,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1868,(R Z7133 u28 28),Z1868,Z1868⟩,(R u57 Z2939 57),Z5222⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5246 u63 63) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u20 Z980 20),Z6204,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1888,(R (R Z7164 u40 40) u104 104),Z1888,Z1888⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z5402 u26 26) u63 63) u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1161 71),Z6400,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2208 43),(R Z7524 u28 28),(R u43 Z2208 43),(R u43 Z2208 43)⟩,Z3323⟩,⟨⟨Z605,(R (R Z5631 u63 63) u127 127),Z605,Z605⟩,⟨Z1461,Z6632,Z1461,Z1461⟩,⟨Z2487,(R (R (R Z7761 u28 28) u40 40) u104 104),Z2487,Z2487⟩,Z3651⟩,⟨⟨(R u71 Z751 71),Z5988,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1700 65),Z6835,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2665,(R (R Z4938 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5312 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1050,Z6248,Z1050,Z1050⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z7245,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u62 (R u57 Z2966 57) 62)⟩,⟨⟨(R u65 Z421 65),Z5437,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u120 Z1224 120),(R Z6456 u28 28),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2280,Z7581,Z2280,Z2280⟩,Z3385⟩,⟨⟨Z644,Z5693,Z644,Z644⟩,⟨(R u126 Z1541 126),(R (R Z6678 u40 40) u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2548 121),(R (R Z7798 u40 40) u104 104),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3756⟩,⟨⟨Z798,Z6036,Z798,Z798⟩,⟨Z1752,Z6879,Z1752,Z1752⟩,(R u120 Z2703 120),Z4971⟩⟩,⟨⟨⟨(R u20 Z157 20),(R (R Z5335 u26 26) u90 90),(R u20 Z157 20),(R u20 Z157 20)⟩,⟨Z1079,Z6308,Z1079,Z1079⟩,⟨(R Z2024 u104 104),(R (R Z7315 u40 40) u104 104),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5493 u63 63) u127 127),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨Z1358,Z6518,Z1358,Z1358⟩,⟨Z2320,Z7628,Z2320,Z2320⟩,Z3470⟩,⟨⟨Z680,Z5821,Z680,Z680⟩,⟨Z1591,(R Z6721 u28 28),Z1591,Z1591⟩,Z2602,Z3805⟩,⟨⟨(R u65 Z851 65),Z6100,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z6949 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,Z2744,Z5034⟩⟩,⟨⟨⟨(R u102 Z293 102),(R (R (R (R Z5362 u26 26) u63 63) u90 90) u127 127),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1125 u118 118),Z6356,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2159,(R (R (R Z7448 u28 28) u40 40) u104 104),Z2159,Z2159⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u76 Z584 76),(R (R Z5550 u63 63) u127 127),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1385,(R Z6564 u28 28),Z1385,Z1385⟩,⟨Z2401,Z7728,Z2401,Z2401⟩,Z3579⟩,⟨⟨(R u7 Z714 7),(R (R Z5871 u63 63) u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1643,Z6782,Z1643,Z1643⟩,Z2644,Z3866⟩,⟨⟨Z917,(R (R Z6150 u40 40) u104 104),Z917,Z917⟩,⟨Z1847,Z7068,Z1847,Z1847⟩,(R u120 Z2857 120),(R (R Z5200 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5273,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u20 Z989 20),(R (R Z6214 u40 40) u104 104),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R Z1897 u5 5),(R Z7178 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z362 71),(R (R (R (R Z5411 u26 26) u63 63) u90 90) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1169 71),(R Z6412 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2242,(R Z7530 u28 28),Z2242,Z2242⟩,Z3337⟩,⟨⟨(R Z621 u5 5),(R (R Z5642 u63 63) u127 127),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1478,Z6642,Z1478,Z1478⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7766 u28 28),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3710⟩,⟨⟨(R Z779 u12 12),Z6002,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1706,(R Z6844 u28 28),Z1706,Z1706⟩,Z2674,(R (R Z4944 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5319 u26 26) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1056,Z6264,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z7258,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u65 Z431 65),Z5447,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1248 57),Z6472,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2284 76),(R Z7593 u28 28),(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3424⟩,⟨⟨(R Z650 u69 69),Z5761,(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1553,(R (R Z6686 u40 40) u104 104),Z1553,Z1553⟩,⟨Z2560,(R (R Z7810 u40 40) u104 104),Z2560,Z2560⟩,Z3763⟩,⟨⟨(R u76 Z803 76),Z6048,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u102 Z1757 102),(R Z6891 u28 28),(R u102 Z1757 102),(R u102 Z1757 102)⟩,(R Z2716 u84 84),Z4984⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5342 u26 26) u90 90),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R Z1101 u30 30),Z6320,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z7353 u28 28),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,(R (R Z3094 u28 28) u64 64)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5505 u63 63) u127 127),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R Z1364 u28 28),Z6532,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2339,Z7669,Z2339,Z2339⟩,Z3503⟩,⟨⟨Z690,(R (R Z5831 u63 63) u127 127),Z690,Z690⟩,⟨(R Z1604 u127 127),(R Z6738 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R Z2612 u118 118),Z3824⟩,⟨⟨Z859,Z6114,Z859,Z859⟩,⟨(R (R Z1817 u67 67) u107 107),(R (R Z6987 u40 40) u104 104),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,(R Z2769 u118 118),Z5040⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5377 u26 26) u90 90),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨Z1129,(R Z6364 u28 28),Z1129,Z1129⟩,⟨Z2177,(R (R Z7469 u40 40) u104 104),Z2177,Z2177⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z588 76),(R (R Z5576 u63 63) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1389,Z6580,Z1389,Z1389⟩,⟨Z2431,(R Z7738 u28 28),Z2431,Z2431⟩,Z3610⟩,⟨⟨(R u7 Z722 7),Z5950,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1655 u128 128),Z6799,(R Z1655 u128 128),(R Z1655 u128 128)⟩,Z2648,Z3875⟩,⟨⟨Z958,Z6168,Z958,Z958⟩,⟨Z1858,(R Z7085 u28 28),Z1858,Z1858⟩,(R u120 Z2911 120),(R (R Z5206 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5292,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1023,Z6222,Z1023,Z1023⟩,⟨(R u102 Z1902 102),Z7202,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z368 71),Z5418,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1175 71),Z6428,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u43 Z2247 43),(R (R Z7552 u40 40) u104 104),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3355⟩,⟨⟨Z626,(R (R Z5652 u63 63) u127 127),Z626,Z626⟩,⟨Z1495,(R (R Z6654 u40 40) u104 104),Z1495,Z1495⟩,⟨(R u57 Z2512 57),(R (R Z7777 u40 40) u104 104),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3718⟩,⟨⟨Z787,(R (R Z6012 u40 40) u104 104),Z787,Z787⟩,⟨(R u102 Z1739 102),Z6853,(R u102 Z1739 102),(R u102 Z1739 102)⟩,(R u20 Z2681 20),(R (R Z4950 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5325 u26 26) u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1067,Z6278,Z1067,Z1067⟩,⟨(R u7 Z1996 7),(R (R Z7273 u40 40) u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u76 Z470 76),Z5467,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u121 Z1277 121),Z6484,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2288 76),Z7602,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3443⟩,⟨⟨Z654,Z5772,Z654,Z654⟩,⟨(R Z1578 u63 63),Z6702,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨Z2579,Z7827,Z2579,Z2579⟩,Z3780⟩,⟨⟨(R u1 Z814 1),(R Z6064 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u43 Z1770 43),Z6919,(R u43 Z1770 43),(R u43 Z1770 43)⟩,Z2729,Z5013⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),(R (R Z5347 u26 26) u90 90),(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,⟨Z1105,(R (R Z6332 u40 40) u104 104),Z1105,Z1105⟩,⟨(R u121 Z2126 121),Z7398,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3117⟩,⟨⟨(R u76 Z576 76),Z5514,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1373,(R Z6544 u28 28),Z1373,Z1373⟩,⟨(R Z2346 u110 110),(R Z7690 u28 28),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3521⟩,⟨⟨(R Z701 u110 110),Z5845,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6753,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2623,Z3854⟩,⟨⟨Z897,Z6124,Z897,Z897⟩,⟨Z1826,Z7031,Z1826,Z1826⟩,(R u62 Z2790 62),(R (R Z5050 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5390 u26 26) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1139 7),Z6376,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2187 u110 110),Z7494,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u126 Z3199 126)⟩,⟨⟨(R u76 Z592 76),(R (R Z5583 u63 63) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1393,Z6592,Z1393,Z1393⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R (R Z7749 u28 28) u40 40) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3615⟩,⟨⟨(R u71 Z736 71),Z5964,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,(R Z6808 u28 28),Z1659,Z1659⟩,Z2656,Z3881⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z6180,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1865 u104 104),(R Z7118 u28 28),(R Z1865 u104 104),(R Z1865 u104 104)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),Z5217⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5302 u63 63) u127 127),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R Z1044 u5 5),Z6232,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R Z1923 u69 69),Z7216,(R Z1923 u69 69),(R Z1923 u69 69)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u1 Z392 1),Z5427,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u120 Z1212 120),Z6436,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2254,(R (R Z7560 u40 40) u104 104),Z2254,Z2254⟩,Z3376⟩,⟨⟨Z632,(R (R Z5686 u63 63) u127 127),Z632,Z632⟩,⟨Z1499,Z6668,Z1499,Z1499⟩,⟨(R u121 Z2541 121),(R (R Z7788 u40 40) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3737⟩,⟨⟨Z794,Z6020,Z794,Z794⟩,⟨Z1746,(R (R Z6874 u40 40) u104 104),Z1746,Z1746⟩,Z2694,Z4959⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5330 u26 26) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1074 u69 69),Z6294,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u71 Z2019 71),Z7298,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u76 Z481 76),(R (R Z5487 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1341,Z6508,Z1341,Z1341⟩,⟨Z2308,(R (R Z7618 u40 40) u104 104),Z2308,Z2308⟩,Z3452⟩,⟨⟨Z665,(R (R Z5782 u63 63) u127 127),Z665,Z665⟩,⟨Z1582,Z6713,Z1582,Z1582⟩,⟨Z2585,(R (R Z7846 u40 40) u104 104),Z2585,Z2585⟩,Z3789⟩,⟨⟨(R u65 Z843 65),Z6080,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1788 u3 3),Z6933,(R Z1788 u3 3),(R Z1788 u3 3)⟩,Z2738,(R (R Z5020 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z5356 u26 26) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1114,Z6344,Z1114,Z1114⟩,⟨Z2141,Z7412,Z2141,Z2141⟩,(R Z3123 u128 128)⟩,⟨⟨(R u76 Z580 76),Z5527,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1377,(R Z6554 u28 28),Z1377,Z1377⟩,⟨(R u62 Z2360 62),Z7715,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3528⟩,⟨⟨Z705,Z5858,Z705,Z705⟩,⟨Z1633,(R Z6769 u28 28),Z1633,Z1633⟩,Z2637,Z3861⟩,⟨⟨(R Z913 u84 84),Z6136,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1833,Z7054,Z1833,Z1833⟩,(R (R Z2850 u56 56) u63 63),(R (R Z5194 u26 26) u90 90)⟩⟩,⟨⟨⟨Z334,(R (R (R (R Z5396 u26 26) u63 63) u90 90) u127 127),Z334,Z334⟩,⟨(R u7 Z1146 7),Z6386,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2198 43),(R Z7512 u28 28),(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3318⟩,⟨⟨(R u76 Z596 76),(R (R Z5597 u63 63) u127 127),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u76 Z1439 76),(R (R Z6612 u40 40) u104 104),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2467,(R Z7753 u28 28),Z2467,Z2467⟩,Z3620⟩,⟨⟨(R u71 Z745 71),Z5974,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1692 65),(R Z6819 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2661,Z4929⟩,⟨⟨(R u20 Z973 20),Z6192,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z1869 u104 104),(R (R Z7140 u40 40) u104 104),(R Z1869 u104 104),(R Z1869 u104 104)⟩,(R u57 Z2942 57),Z5227⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5254,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z982 20),Z6206,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1893 u5 5) u38 38),(R (R Z7165 u40 40) u104 104),(R (R Z1893 u5 5) u38 38),(R (R Z1893 u5 5) u38 38)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z340 7),(R (R Z5403 u26 26) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),Z6404,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2210 43),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z3324⟩,⟨⟨Z606,Z5632,Z606,Z606⟩,⟨(R Z1469 u30 30),(R (R Z6634 u40 40) u104 104),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z7762 u28 28) u40 40) u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3663⟩,⟨⟨Z754,(R Z5990 u28 28),Z754,Z754⟩,⟨(R u65 Z1701 65),(R Z6839 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2666,(R (R Z4939 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5313 u26 26) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1051,Z6252,Z1051,Z1051⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R Z7252 u28 28) u40 40) u104 104),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨(R u65 Z422 65),Z5441,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u120 Z1228 120),Z6460,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u76 Z2281 76),Z7584,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3386⟩,⟨⟨(R Z646 u69 69),(R (R Z5697 u63 63) u127 127),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R u126 Z1542 126),(R (R Z6680 u40 40) u104 104),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2550 121),Z7799,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3759⟩,⟨⟨Z799,Z6040,Z799,Z799⟩,⟨Z1753,Z6880,Z1753,Z1753⟩,(R u120 Z2704 120),(R (R Z4978 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R (R Z5336 u26 26) u90 90),(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1082,(R Z6310 u28 28),Z1082,Z1082⟩,⟨Z2083,Z7318,Z2083,Z2083⟩,Z3071⟩,⟨⟨(R u76 Z520 76),Z5495,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1359,Z6520,Z1359,Z1359⟩,⟨Z2332,(R Z7633 u28 28),Z2332,Z2332⟩,Z3471⟩,⟨⟨Z683,(R (R Z5822 u63 63) u127 127),Z683,Z683⟩,⟨(R Z1601 u127 127),Z6732,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R Z2607 u118 118),Z3806⟩,⟨⟨(R u65 Z853 65),Z6104,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1814 u67 67),Z6957,(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2761,(R (R Z5035 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5374 u26 26) u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1126 u118 118),Z6358,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2160,(R Z7449 u28 28),Z2160,Z2160⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u76 Z585 76),Z5562,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1386,(R Z6568 u28 28),Z1386,Z1386⟩,⟨(R u43 Z2402 43),(R Z7734 u28 28),(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3589⟩,⟨⟨(R u7 Z716 7),Z5906,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1646,(R Z6783 u28 28),Z1646,Z1646⟩,Z2645,Z3868⟩,⟨⟨(R u20 Z922 20),(R (R Z6152 u40 40) u104 104),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1848,Z7069,Z1848,Z1848⟩,(R u120 Z2858 120),(R (R Z5201 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R (R Z5276 u63 63) u127 127),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R (R u20 Z992 20) u28 28),(R (R Z6216 u40 40) u104 104),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1898 102),Z7179,(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z363 71),(R (R Z5413 u26 26) u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1171 71),Z6416,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2243 43),Z7536,(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3339⟩,⟨⟨(R Z623 u5 5),Z5643,(R Z623 u5 5),(R Z623 u5 5)⟩,⟨Z1479,Z6644,Z1479,Z1479⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),(R Z7768 u28 28),(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3712⟩,⟨⟨(R Z780 u12 12),Z6004,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1712,(R Z6846 u28 28),Z1712,Z1712⟩,(R u20 Z2675 20),(R (R Z4945 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5320 u26 26) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1058,Z6268,Z1058,Z1058⟩,⟨(R u7 Z1992 7),Z7261,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z436,Z5452,Z436,Z436⟩,⟨(R Z1256 u26 26),(R (R Z6474 u40 40) u104 104),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2285,(R Z7594 u28 28),Z2285,Z2285⟩,Z3425⟩,⟨⟨(R Z651 u69 69),Z5762,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1554,(R (R Z6688 u40 40) u104 104),Z1554,Z1554⟩,⟨Z2566,(R (R Z7823 u40 40) u104 104),Z2566,Z2566⟩,Z3775⟩,⟨⟨Z804,Z6052,Z804,Z804⟩,⟨Z1758,(R (R Z6896 u40 40) u104 104),Z1758,Z1758⟩,Z2719,(R (R Z4990 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R (R Z5344 u26 26) u90 90),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,⟨(R Z1102 u30 30),Z6324,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u121 Z2115 121),(R (R (R Z7357 u28 28) u40 40) u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R (R Z3097 u28 28) u64 64)⟩,⟨⟨(R u76 Z573 76),(R (R Z5508 u63 63) u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1369,(R Z6534 u28 28),Z1369,Z1369⟩,⟨(R Z2342 u110 110),(R (R Z7678 u40 40) u104 104),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3512⟩,⟨⟨Z692,(R (R Z5834 u63 63) u127 127),Z692,Z692⟩,⟨(R Z1605 u127 127),(R (R Z6743 u40 40) u104 104),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2613,Z3830⟩,⟨⟨Z864,Z6116,Z864,Z864⟩,⟨Z1818,(R Z6992 u28 28),Z1818,Z1818⟩,(R Z2770 u118 118),(R (R Z5041 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5378 u26 26) u90 90),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1132 7),Z6368,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2183 u110 110),(R (R Z7479 u40 40) u104 104),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u62 Z3182 62)⟩,⟨⟨(R u76 Z589 76),Z5577,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1390,(R (R Z6582 u40 40) u104 104),Z1390,Z1390⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z7739 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3611⟩,⟨⟨(R u7 Z723 7),Z5956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1656 u128 128),(R (R Z6801 u40 40) u104 104),(R Z1656 u128 128),(R Z1656 u128 128)⟩,Z2649,Z3876⟩,⟨⟨Z961,Z6172,Z961,Z961⟩,⟨Z1859,(R (R Z7090 u40 40) u104 104),Z1859,Z1859⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R (R (R (R Z5207 u26 26) u63 63) u90 90) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5294,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1027,Z6224,Z1027,Z1027⟩,⟨(R u102 Z1903 102),Z7204,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u121 Z2959 121)⟩,⟨⟨(R Z386 u104 104),Z5423,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1182,(R (R Z6430 u40 40) u104 104),Z1182,Z1182⟩,⟨(R u43 Z2248 43),(R (R Z7557 u40 40) u104 104),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3372⟩,⟨⟨Z628,Z5665,Z628,Z628⟩,⟨Z1496,(R (R Z6656 u40 40) u104 104),Z1496,Z1496⟩,⟨(R u57 Z2518 57),Z7778,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3722⟩,⟨⟨Z788,Z6014,Z788,Z788⟩,⟨Z1740,(R (R Z6858 u40 40) u104 104),Z1740,Z1740⟩,(R u20 Z2682 20),(R (R (R (R Z4951 u26 26) u63 63) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5326 u26 26) u63 63) u90 90) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1070 u69 69),Z6284,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1997 7),Z7293,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3022 57)⟩,⟨⟨Z473,Z5468,Z473,Z473⟩,⟨(R u121 Z1279 121),Z6488,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2289 u107 107),(R (R Z7607 u40 40) u104 104),(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3445⟩,⟨⟨Z656,(R (R Z5773 u63 63) u127 127),Z656,Z656⟩,⟨(R Z1579 u63 63),Z6704,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2581,(R (R Z7843 u40 40) u104 104),Z2581,Z2581⟩,Z3782⟩,⟨⟨(R u1 Z817 1),Z6068,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u43 Z1773 43),(R Z6922 u28 28),(R u43 Z1773 43),(R u43 Z1773 43)⟩,Z2731,Z5014⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),(R (R Z5350 u26 26) u90 90),(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,⟨Z1108,Z6334,Z1108,Z1108⟩,⟨(R u121 Z2128 121),Z7400,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3118 u128 128)⟩,⟨⟨(R u76 Z577 76),Z5517,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1374,(R Z6548 u28 28),Z1374,Z1374⟩,⟨(R u62 Z2351 62),(R (R (R Z7692 u28 28) u40 40) u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3522⟩,⟨⟨(R Z702 u110 110),(R (R Z5846 u63 63) u127 127),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6754 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2632,Z3858⟩,⟨⟨Z909,Z6126,Z909,Z909⟩,⟨Z1827,Z7032,Z1827,Z1827⟩,Z2825,(R (R Z5053 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R (R Z5391 u26 26) u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1141 7),Z6380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2188 u110 110),(R (R Z7496 u40 40) u104 104),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u126 Z3206 126)⟩,⟨⟨(R u76 Z593 76),(R (R Z5586 u63 63) u127 127),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u76 Z1426 76),Z6596,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z7750 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3616⟩,⟨⟨(R u71 Z739 71),Z5968,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z6811,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2657,(R (R Z4921 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),Z6182,(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R Z1866 u104 104),(R (R Z7123 u40 40) u104 104),(R Z1866 u104 104),(R Z1866 u104 104)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),Z5218⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5306 u63 63) u127 127),Z35,Z35⟩,⟨(R Z1046 u5 5),Z6236,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u102 Z1957 102),(R Z7238 u28 28),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5430 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u120 Z1217 120),Z6440,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2256,Z7561,Z2256,Z2256⟩,Z3378⟩,⟨⟨Z635,Z5689,Z635,Z635⟩,⟨(R u126 Z1530 126),Z6672,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2542 121),(R (R Z7789 u40 40) u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3739⟩,⟨⟨(R u76 Z795 76),Z6024,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u102 Z1749 102),(R (R Z6875 u40 40) u104 104),(R u102 Z1749 102),(R u102 Z1749 102)⟩,Z2695,Z4960⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5332 u26 26) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1075 u69 69),Z6296,(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u71 Z2021 71),(R (R Z7302 u40 40) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3046 121)⟩,⟨⟨Z484,Z5488,Z484,Z484⟩,⟨Z1352,Z6512,Z1352,Z1352⟩,⟨Z2310,(R (R Z7623 u40 40) u104 104),Z2310,Z2310⟩,Z3454⟩,⟨⟨(R Z675 u30 30),(R (R Z5785 u63 63) u127 127),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1584,Z6715,Z1584,Z1584⟩,Z2586,Z3792⟩,⟨⟨(R u65 Z845 65),(R (R Z6082 u40 40) u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R Z6936 u28 28),Z1792,Z1792⟩,Z2740,Z5029⟩⟩,⟨⟨⟨Z290,(R (R Z5357 u26 26) u90 90),Z290,Z290⟩,⟨Z1116,Z6348,Z1116,Z1116⟩,⟨Z2151,(R (R Z7418 u40 40) u104 104),Z2151,Z2151⟩,Z3124⟩,⟨⟨(R u76 Z581 76),Z5528,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1378,(R Z6558 u28 28),Z1378,Z1378⟩,⟨(R u62 Z2364 62),(R (R Z7718 u40 40) u104 104),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3550⟩,⟨⟨(R u7 Z707 7),(R (R Z5859 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1637,(R (R Z6774 u40 40) u104 104),Z1637,Z1637⟩,Z2640,Z3862⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z6140,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1834,Z7055,Z1834,Z1834⟩,(R u120 Z2852 120),(R (R Z5195 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5397 u26 26) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1148 7),Z6390,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2202 43),Z7515,(R u43 Z2202 43),(R u43 Z2202 43)⟩,Z3319⟩,⟨⟨(R u76 Z597 76),Z5609,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z6614,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2475 u40 40) u64 64),(R (R (R Z7754 u28 28) u40 40) u104 104),(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3642⟩,⟨⟨(R u71 Z746 71),Z5976,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1694 65),(R Z6829 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2662,Z4930⟩,⟨⟨(R u20 Z974 20),(R Z6194 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z1870 u104 104),(R (R Z7147 u40 40) u104 104),(R Z1870 u104 104),(R Z1870 u104 104)⟩,(R u57 Z2945 57),(R (R Z5234 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5257 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z983 20),Z6208,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R (R Z1894 u5 5) u38 38),Z7173,(R (R Z1894 u5 5) u38 38),(R (R Z1894 u5 5) u38 38)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z342 7),(R (R Z5406 u26 26) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1165 71),Z6408,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2212 43),(R Z7527 u28 28),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3326⟩,⟨⟨Z609,Z5634,Z609,Z609⟩,⟨(R Z1470 u30 30),(R (R Z6636 u40 40) u104 104),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7764 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3668⟩,⟨⟨Z758,(R Z5992 u28 28),Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z6841 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2668,(R (R Z4940 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5314 u26 26) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1053,(R Z6256 u28 28),Z1053,Z1053⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z7253 u28 28),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨(R u65 Z424 65),(R (R Z5442 u63 63) u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),Z6464,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2282,(R Z7588 u28 28),Z2282,Z2282⟩,Z3388⟩,⟨⟨(R Z647 u69 69),(R (R Z5704 u63 63) u127 127),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u126 Z1546 126),(R (R Z6682 u40 40) u104 104),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2551 121),(R (R Z7808 u40 40) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3760⟩,⟨⟨Z800,Z6044,Z800,Z800⟩,⟨(R u102 Z1755 102),Z6887,(R u102 Z1755 102),(R u102 Z1755 102)⟩,Z2706,Z4981⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R (R (R Z5339 u26 26) u63 63) u90 90) u127 127),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1088,(R Z6312 u28 28),Z1088,Z1088⟩,⟨(R u57 (R u43 Z2086 43) 57),(R Z7343 u28 28),(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z2086 43) 57)⟩,(R Z3092 u64 64)⟩,⟨⟨(R u76 Z522 76),(R (R Z5498 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1360,Z6524,Z1360,Z1360⟩,⟨Z2334,(R Z7645 u28 28),Z2334,Z2334⟩,Z3472⟩,⟨⟨Z686,(R (R Z5827 u63 63) u127 127),Z686,Z686⟩,⟨(R Z1602 u127 127),Z6733,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R Z2608 u118 118),Z3820⟩,⟨⟨(R u65 Z854 65),Z6108,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1815 u67 67) u107 107),Z6958,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,(R Z2766 u118 118),Z5036⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z5375 u26 26) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1127 u118 118),Z6360,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2166,(R (R Z7456 u40 40) u104 104),Z2166,Z2166⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u76 Z586 76),(R (R Z5565 u63 63) u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1387,Z6572,Z1387,Z1387⟩,⟨(R Z2425 u63 63),(R (R (R Z7736 u28 28) u40 40) u104 104),(R Z2425 u63 63),(R Z2425 u63 63)⟩,Z3591⟩,⟨⟨(R u7 Z719 7),Z5930,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1649,(R (R Z6788 u40 40) u104 104),Z1649,Z1649⟩,Z2646,Z3873⟩,⟨⟨(R u20 Z926 20),Z6154,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1852,(R Z7072 u28 28),Z1852,Z1852⟩,Z2863,(R (R Z5202 u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5285,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u20 Z994 20) u28 28),Z6218,(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R u102 Z1899 102),(R Z7192 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z5414 u26 26) u63 63) u90 90) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1172 71),Z6422,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 Z2244 43),(R (R Z7547 u40 40) u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3351⟩,⟨⟨(R Z624 u5 5),(R (R Z5646 u63 63) u127 127),(R Z624 u5 5),(R Z624 u5 5)⟩,⟨Z1481,Z6648,Z1481,Z1481⟩,⟨Z2507,(R (R Z7771 u40 40) u104 104),Z2507,Z2507⟩,Z3713⟩,⟨⟨(R Z783 u12 12),Z6008,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1720,(R Z6847 u28 28),Z1720,Z1720⟩,(R u20 Z2676 20),(R (R Z4946 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5321 u26 26) u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1060,Z6272,Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z7262,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3018⟩,⟨⟨Z440,(R (R Z5453 u63 63) u127 127),Z440,Z440⟩,⟨(R u121 Z1274 121),(R (R Z6476 u40 40) u104 104),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u76 Z2286 76),(R Z7595 u28 28),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3427⟩,⟨⟨Z652,(R (R Z5767 u63 63) u127 127),Z652,Z652⟩,⟨Z1574,Z6692,Z1574,Z1574⟩,⟨Z2572,(R (R Z7824 u40 40) u104 104),Z2572,Z2572⟩,Z3776⟩,⟨⟨Z808,Z6056,Z808,Z808⟩,⟨Z1762,(R (R Z6912 u40 40) u104 104),Z1762,Z1762⟩,Z2722,Z5000⟩⟩,⟨⟨⟨Z247,(R (R Z5345 u26 26) u90 90),Z247,Z247⟩,⟨Z1103,Z6328,Z1103,Z1103⟩,⟨(R u121 Z2117 121),(R Z7359 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3106⟩,⟨⟨(R u76 Z574 76),Z5509,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1370,(R Z6536 u28 28),Z1370,Z1370⟩,⟨(R Z2344 u110 110),Z7683,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3515⟩,⟨⟨Z695,(R (R Z5837 u63 63) u127 127),Z695,Z695⟩,⟨Z1606,Z6750,Z1606,Z1606⟩,Z2619,Z3833⟩,⟨⟨(R u20 Z877 20),Z6118,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1820,(R (R (R Z6996 u28 28) u40 40) u104 104),Z1820,Z1820⟩,(R u62 Z2777 62),(R (R Z5046 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5380 u26 26) u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1135 7),Z6372,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2185 u110 110),Z7483,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u62 Z3191 62)⟩,⟨⟨(R u76 Z590 76),(R (R Z5580 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1391,(R (R Z6584 u40 40) u104 104),Z1391,Z1391⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z7740 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),Z5960,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1657 u128 128),Z6802,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2651,Z3877⟩,⟨⟨(R (R Z964 u67 67) u84 84),Z6176,(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨Z1860,Z7093,Z1860,Z1860⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),Z5209⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5297 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1030,Z6226,Z1030,Z1030⟩,⟨(R u102 Z1905 102),(R Z7205 u28 28),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u121 Z2960 121)⟩,⟨⟨Z387,Z5425,Z387,Z387⟩,⟨(R u20 Z1193 20),(R (R Z6432 u40 40) u104 104),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R u43 Z2250 43),(R (R Z7558 u40 40) u104 104),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3373⟩,⟨⟨Z629,Z5670,Z629,Z629⟩,⟨Z1497,Z6660,Z1497,Z1497⟩,⟨(R u121 Z2535 121),Z7779,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3733⟩,⟨⟨(R u76 Z790 76),Z6016,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u102 Z1743 102),(R (R Z6864 u40 40) u104 104),(R u102 Z1743 102),(R u102 Z1743 102)⟩,(R u20 Z2686 20),Z4954⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5327 u26 26) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1072 u69 69),Z6288,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u71 Z2016 71),Z7294,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u76 Z477 76),Z5471,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u121 Z1280 121),Z6492,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2295,(R (R Z7613 u40 40) u104 104),Z2295,Z2295⟩,Z3446⟩,⟨⟨Z657,Z5775,Z657,Z657⟩,⟨Z1580,Z6708,Z1580,Z1580⟩,⟨Z2582,(R (R Z7844 u40 40) u104 104),Z2582,Z2582⟩,Z3783⟩,⟨⟨(R u1 Z823 1),Z6072,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u43 Z1779 43),(R (R Z6927 u40 40) u104 104),(R u43 Z1779 43),(R u43 Z1779 43)⟩,Z2732,Z5015⟩⟩,⟨⟨⟨(R u102 Z286 102),(R (R (R (R Z5351 u26 26) u63 63) u90 90) u127 127),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1110,Z6336,Z1110,Z1110⟩,⟨(R Z2131 u107 107),(R Z7401 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z578 76),(R (R Z5520 u63 63) u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1375,(R (R (R Z6550 u28 28) u40 40) u104 104),Z1375,Z1375⟩,⟨(R u62 Z2354 62),(R Z7693 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3524⟩,⟨⟨(R Z703 u110 110),(R (R Z5852 u63 63) u127 127),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z6759 u40 40) u104 104),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2634,Z3859⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6128,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1828,Z7039,Z1828,Z1828⟩,Z2837,(R (R Z5056 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5392 u26 26) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1143 7),(R (R Z6382 u40 40) u104 104),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2194 43),Z7497,(R u43 Z2194 43),(R u43 Z2194 43)⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u76 Z594 76),Z5588,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1427,Z6600,Z1427,Z1427⟩,⟨Z2454,(R Z7751 u28 28),Z2454,Z2454⟩,Z3618⟩,⟨⟨(R u71 Z740 71),Z5970,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1672 1),(R (R Z6813 u40 40) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2658,Z4922⟩,⟨⟨(R Z969 u67 67),Z6184,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1867 u104 104),(R (R (R Z7132 u28 28) u40 40) u104 104),(R Z1867 u104 104),(R Z1867 u104 104)⟩,(R u57 Z2938 57),(R (R Z5221 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5308,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1047 u5 5),Z6240,(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z7241,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R u121 Z2964 121)⟩,⟨⟨(R u65 Z415 65),Z5431,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1222,Z6448,Z1222,Z1222⟩,⟨Z2259,Z7562,Z2259,Z2259⟩,Z3382⟩,⟨⟨Z638,Z5691,Z638,Z638⟩,⟨(R u126 Z1535 126),(R (R Z6674 u40 40) u104 104),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2544 121),Z7791,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3742⟩,⟨⟨(R u76 Z796 76),Z6028,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u102 Z1750 102),(R (R Z6876 u40 40) u104 104),(R u102 Z1750 102),(R u102 Z1750 102)⟩,(R u120 Z2697 120),Z4964⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5333 u26 26) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,Z6300,Z1076,Z1076⟩,⟨(R u71 Z2022 71),Z7303,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z491 u90 90),Z5489,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1353,(R (R Z6514 u40 40) u104 104),Z1353,Z1353⟩,⟨Z2316,(R (R Z7625 u40 40) u104 104),Z2316,Z2316⟩,Z3456⟩,⟨⟨(R Z676 u30 30),(R (R Z5788 u63 63) u127 127),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1585,Z6716,Z1585,Z1585⟩,Z2589,Z3801⟩,⟨⟨(R u65 Z847 65),(R (R Z6084 u40 40) u104 104),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,(R (R Z6941 u40 40) u104 104),Z1794,Z1794⟩,Z2741,Z5030⟩⟩,⟨⟨⟨(R u102 Z291 102),(R (R Z5358 u26 26) u90 90),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1119,Z6350,Z1119,Z1119⟩,⟨Z2154,(R Z7434 u28 28),Z2154,Z2154⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u76 Z582 76),(R (R Z5531 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1381,(R Z6560 u28 28),Z1381,Z1381⟩,⟨(R u62 Z2367 62),(R (R Z7723 u40 40) u104 104),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3559⟩,⟨⟨(R u7 Z710 7),(R (R Z5862 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1638,Z6779,Z1638,Z1638⟩,Z2642,Z3863⟩,⟨⟨(R Z915 u90 90),Z6144,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1838,(R Z7058 u28 28),Z1838,Z1838⟩,(R u120 Z2854 120),(R (R Z5196 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5398 u26 26) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1149 7),Z6392,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2204 43),Z7518,(R u43 Z2204 43),(R u43 Z2204 43)⟩,Z3320⟩,⟨⟨(R u76 Z598 76),Z5610,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1447,Z6616,Z1447,Z1447⟩,⟨(R Z2477 u64 64),(R (R (R Z7759 u28 28) u40 40) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3644⟩,⟨⟨(R u71 Z748 71),Z5980,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1695 65),Z6832,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2663,(R (R Z4936 u63 63) u127 127)⟩,⟨⟨(R u20 Z976 20),(R Z6196 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1871,(R (R Z7153 u40 40) u104 104),Z1871,Z1871⟩,(R u57 Z2948 57),Z5235⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29062 ok29062)
