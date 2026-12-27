import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34480 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 900803497418096664) (lf 57349) (lf 57349)) (node (lf 11208532131) (lf 1080958476085526572) (lf 11208532131) (lf 11208532131)) (node (lf 129207314800843) (lf 8412679180088710447180) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 8191210140623480274976) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 900803498022609030) (lf 94568200896536) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 128655344124076) (lf 963882476215304244) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295908500) (lf 9150639026026098540640) (lf 14295908500) (lf 14295908500)) (node (lf 8121147495) (lf 999910180299456586) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161207443) (lf 8264916049926136627228) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 8855464076158700388406) (lf 101717107957911) (lf 101717107957911)) (node (lf 120410617757850) (lf 7010429357724455305228) (lf 120410617757850) (lf 120410617757850)) (lf 3195163)) (node (node (lf 828746454143238280) (lf 1008906378532012072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 97926681079912863791333380) (lf 123159932829786) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 65428391780423) (lf 8781541973183208931348) (lf 65428391780423) (lf 65428391780423)) (lf 3277145))) (node (node (node (lf 1335429) (lf 11543830572) (lf 1335429) (lf 1335429)) (node (lf 125905692565637) (lf 131952938975276) (lf 125905692565637) (lf 125905692565637)) (node (lf 1679500) (lf 8486466160781729382484) (lf 1679500) (lf 1679500)) (node (lf 62129856897071) (lf 855785095276511268) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 774704907479523460) (lf 109961363914776) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 4228243495) (lf 1053959967663112244) (lf 4228243495) (lf 4228243495)) (node (lf 122609976533143) (lf 1117019159881777254) (lf 122609976533143) (lf 122609976533143)) (node (lf 206716307161192) (lf 8781650087062056714310) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235077) (lf 116558702215196) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076626847213796245654) (lf 7527172404258653405242) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123710025195727) (lf 6493974566855176880140) (lf 123710025195727) (lf 123710025195727)) (lf 3375401)) (node (node (lf 119859250946194) (lf 918844280247222312) (lf 119859250946194) (lf 119859250946194)) (node (lf 127007486173379) (lf 128658296356966) (lf 127007486173379) (lf 127007486173379)) (node (lf 127008828350631) (lf 792716002353086486) (lf 127008828350631) (lf 127008828350631)) (lf 3424613))) (node (node (node (lf 4630618117) (lf 14630469639) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 8855464070661142249516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 16040714439) (lf 1053958869493825620) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913796782) (lf 1071957877524906022) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1433735) (lf 8633977029991542095896) (lf 1433735) (lf 1433735)) (node (lf 62125695672361) (lf 1117018059967332404) (lf 62125695672361) (lf 62125695672361)) (node (lf 8120885321) (lf 828750301493461000) (lf 8120885321) (lf 8120885321)) (lf 3318163)) (node (node (lf 100615582834835) (lf 8412670146501176623132) (lf 100615582834835) (lf 100615582834835)) (node (lf 483357) (lf 126457259802696) (lf 483357) (lf 483357)) (node (lf 6913040483) (lf 891789696731480076) (lf 6913040483) (lf 6913040483)) (lf 3244351)) (node (node (lf 2214846491) (lf 1080980466318344232) (lf 2214846491) (lf 2214846491)) (node (lf 4899528713) (lf 918844283602698312) (lf 4899528713) (lf 4899528713)) (node (lf 62129454243913) (lf 1044917583901917206) (lf 62129454243913) (lf 62129454243913)) (lf 3162479))) (node (node (node (lf 1368199) (lf 1008922873824018516) (lf 1368199) (lf 1368199)) (node (lf 57727649128485) (lf 15435874356) (lf 57727649128485) (lf 57727649128485)) (node (lf 6107619411) (lf 1035945570495938646) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 8781695110963702595632) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 963853891597418520) (lf 10805715085) (lf 10805715085)) (node (lf 12550856883) (lf 123157516910646) (lf 12550856883) (lf 12550856883)) (node (lf 12691900407449651839000) (lf 1044936277747367944) (lf 12691900407449651839000) (lf 12691900407449651839000)) (lf 3244303)) (node (node (lf 18143619751945) (lf 963864884028997672) (lf 18143619751945) (lf 18143619751945)) (node (lf 4765294659) (lf 119860995244116) (lf 4765294659) (lf 4765294659)) (node (lf 1603338648727339076) (lf 828753600833699860) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3162443)) (node (node (lf 10625756950164884652048) (lf 125352782102568) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 127556839325832) (lf 8634085142770878251080) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751488355205353373736) (lf 101165405077530) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3424633)))) (node (node (node (node (lf 548869) (lf 1008889888475185176) (lf 548869) (lf 548869)) (node (lf 1368227) (lf 7822257251347178405932) (lf 1368227) (lf 1368227)) (node (lf 1053962173398221003) (lf 9150566957436944203852) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 1630363545429098570) (lf 1044923081460056096) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 80999653353768227677749252) (lf 8264916047727113371672) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288703013) (lf 1117004865827602484) (lf 3288703013) (lf 3288703013)) (node (lf 1761367) (lf 8855473108646722584676) (lf 1761367) (lf 1761367)) (node (lf 8523800663) (lf 1071978769453793374) (lf 8523800663) (lf 8523800663))) (node (node (lf 1220629) (lf 954848888547082268) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1116992771602710582) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825498701915) (lf 8191020978444014092300) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 50031738724379) (lf 1116994970222805032) (lf 50031738724379) (lf 50031738724379)) (node (lf 56630687899719) (lf 14630764634) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214755541699262988326) (lf 828747003898052630) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3391835))) (node (node (node (lf 1597575) (lf 112159246352436) (lf 1597575) (lf 1597575)) (node (lf 125355399856260) (lf 7896107278036934131756) (lf 125355399856260) (lf 125355399856260)) (node (lf 778319) (lf 8486511196778003169364) (lf 778319) (lf 778319)) (node (lf 69826438291503) (lf 1044936279626416164) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453707908) (lf 119856968712216) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702695) (lf 1053962166686400564) (lf 11879702695) (lf 11879702695)) (node (lf 999917328870719638) (lf 5460866824533992112136) (lf 999917328870719638) (lf 999917328870719638)) (lf 69826438225983)) (node (node (lf 954848893111279762) (lf 125354795368476) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 12416630936) (lf 7896161328929044070458) (lf 12416630936) (lf 12416630936)) (node (lf 123160269373654) (lf 8191075021639542636556) (lf 123160269373654) (lf 123160269373654)) (lf 3522861)) (node (node (lf 15944730714125) (lf 1080973869248479272) (lf 15944730714125) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 131957099724906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 135805189808295) (lf 855785094336987158) (lf 135805189808295) (lf 135805189808295)) (lf 3359079))) (node (node (node (lf 10000343173) (lf 15435874315) (lf 10000343173) (lf 10000343173)) (node (lf 819750800901554310) (lf 12482723892) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7583932489) (lf 8412697199984778100822) (lf 7583932489) (lf 7583932489)) (node (lf 1076488969238724782) (lf 8781650069469870669862) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1187857) (lf 8412634115505134338072) (lf 1187857) (lf 1187857)) (node (lf 11216124826914795126800) (lf 1117019159478976564) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8120967253) (lf 8560027915313891016712) (lf 8120967253) (lf 8120967253)) (lf 3211529)) (node (node (lf 819738705199775878) (lf 954848891365916700) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1564735) (lf 13422805064) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 8560289126291302236172) (lf 15504023779) (lf 15504023779)) (lf 3547567)) (node (node (lf 2080595991) (lf 1026938369496236072) (lf 2080595991) (lf 2080595991)) (node (lf 4899512329) (lf 9150539933640156676168) (lf 4899512329) (lf 4899512329)) (node (lf 62129454227529) (lf 8781559988681230073878) (lf 62129454227529) (lf 62129454227529)) (lf 3309935))) (node (node (node (lf 79790579942186610048679940) (lf 1008923970718318603) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10920940888539839889416) (lf 1032244) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 14295916691) (lf 8412724223781565628506) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 999903583229689918) (lf 811059) (lf 811059))) (node (node (lf 11879587985) (lf 8486511163792654336024) (lf 11879587985) (lf 11879587985)) (node (lf 12550824083) (lf 131953610063926) (lf 12550824083) (lf 12550824083)) (node (lf 1558297154224275530) (lf 999873890375729160) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178773)) (node (node (lf 88520954929301) (lf 1080958476085461032) (lf 88520954929301) (lf 88520954929301)) (node (lf 13624729795) (lf 128657088397396) (lf 13624729795) (lf 13624729795)) (node (lf 1603338648727093284) (lf 8191147083631627206676) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3178833)) (node (node (lf 123705863938201) (lf 126452293746728) (lf 123705863938201) (lf 123705863938201)) (node (lf 58829979623499) (lf 9150611991234194735176) (lf 58829979623499) (lf 58829979623499)) (node (lf 132506789404873) (lf 828753601639006240) (lf 132506789404873) (lf 132506789404873)) (lf 3219847)))) (node (node (node (node (lf 286731) (lf 327687) (lf 286731) (lf 286731)) (node (lf 1859747) (lf 112161729380396) (lf 1859747) (lf 1859747)) (node (lf 5167996997) (lf 9150593979034708475980) (lf 5167996997) (lf 5167996997)) (node (lf 15772442827) (lf 8781695102167609573408) (lf 15772442827) (lf 15772442827))) (node (node (lf 86321394720901) (lf 900803493190074392) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879686285) (lf 1008922871206674484) (lf 11879686285) (lf 11879686285)) (node (lf 5839052823) (lf 1053967665586847844) (lf 5839052823) (lf 5839052823)) (node (lf 7986667575) (lf 8191246185913173721150) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 1080949679992504348) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015642841239) (lf 117660227125306) (lf 105015642841239) (lf 105015642841239)) (node (lf 69825364451407) (lf 6493929530858903093260) (lf 69825364451407) (lf 69825364451407)) (lf 3326241)) (node (node (lf 85232590957989897410068490) (lf 14362001448) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 98531217821735768226848774) (lf 131956428636256) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805726957799) (lf 720658408315027478) (lf 135805726957799) (lf 135805726957799)) (lf 3162463))) (node (node (node (lf 873787397950718084) (lf 128651921014836) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239724216359) (lf 8412670155297269645356) (lf 30239724216359) (lf 30239724216359)) (node (lf 7449731147) (lf 8634103163766457532500) (lf 7449731147) (lf 7449731147)) (node (lf 132507192090855) (lf 828759099599880230) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 647179) (lf 128653061865496) (lf 647179) (lf 647179)) (node (lf 1564847) (lf 1026943867054456884) (lf 1564847) (lf 1564847)) (node (lf 9076798001593970114710) (lf 5682263782215928414216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1720444884026638398)) (node (node (lf 1237015) (lf 136349911810076) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 8855464078357723643962) (lf 1531963) (lf 1531963)) (node (lf 1843297) (lf 828759097855049740) (lf 1843297) (lf 1843297)) (lf 3326257)) (node (node (lf 88521223397517) (lf 1026932871938015272) (lf 88521223397517) (lf 88521223397517)) (node (lf 1646665) (lf 16107159664) (lf 1646665) (lf 1646665)) (node (lf 9076843046387410583718) (lf 1071957876451164182) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3228009))) (node (node (node (lf 11074183301) (lf 1032203) (lf 11074183301) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1035930175722176564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12396644405983100600336) (lf 8634085150467459645526) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 7584210993) (lf 891813893100847152) (lf 7584210993) (lf 7584210993))) (node (node (lf 139277) (lf 8486457120597125791768) (lf 139277) (lf 139277)) (node (lf 97318457409680) (lf 1117024657037197364) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868889) (lf 8560036922513145774088) (lf 8120868889) (lf 8120868889)) (lf 3326217)) (node (node (lf 963870385950048390) (lf 8855419025868775440412) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 96114251522628260181950494) (lf 123158993305676) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15772475619) (lf 828747003763834900) (lf 15772475619) (lf 15772475619)) (lf 3260741)) (node (node (lf 6375596055) (lf 1035951066443415592) (lf 6375596055) (lf 6375596055)) (node (lf 860233) (lf 9150548940839411433544) (lf 860233) (lf 860233)) (node (lf 57731139051561) (lf 7010483408616565243930) (lf 57731139051561) (lf 57731139051561)) (lf 3457393))) (node (node (node (lf 84122371432581) (lf 7895909108658213191704) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772016813) (lf 981894675969933364) (lf 15772016813) (lf 15772016813)) (node (lf 14698569923) (lf 8486529217773582450784) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 111063023042628) (lf 2023635) (lf 2023635))) (node (node (lf 1812111379) (lf 8855464059666025971736) (lf 1812111379) (lf 1812111379)) (node (lf 3557072917) (lf 8412634131997808754742) (lf 3557072917) (lf 3557072917)) (node (lf 12765570287405265141786) (lf 8560289124092278980616) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3326229)) (node (node (lf 101715631349911) (lf 123151745187880) (lf 101715631349911) (lf 101715631349911)) (node (lf 15235375299) (lf 119861129461846) (lf 15235375299) (lf 15235375299)) (node (lf 127558718603428) (lf 999900282278887444) (lf 127558718603428) (lf 127558718603428)) (lf 3293521)) (node (node (lf 1008894837687255184) (lf 131949851967528) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 99740291233317385788735498) (lf 9150666034429723279432) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835899593) (lf 7305703374689027883040) (lf 136904835899593) (lf 136904835899593)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 123154362794024) (lf 548899) (lf 548899)) (node (lf 55528894308389) (lf 123156845821996) (lf 55528894308389) (lf 55528894308389)) (node (lf 1679562) (lf 1080976069211586636) (lf 1679562) (lf 1679562)) (node (lf 69826572574827) (lf 828759099465662500) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 95118293049477) (lf 1080947480969248792) (lf 95118293049477) (lf 95118293049477)) (node (lf 1433647) (lf 1117009263874179124) (lf 1433647) (lf 1433647)) (node (lf 122609976631495) (lf 9150639029324633423974) (lf 122609976631495) (lf 122609976631495)) (node (lf 16577781975) (lf 1044946171204288580) (lf 16577781975) (lf 16577781975))) (node (node (lf 117108257235091) (lf 102265050841116) (lf 117108257235091) (lf 117108257235091)) (node (lf 135801968320663) (lf 126456320278586) (lf 135801968320663) (lf 135801968320663)) (node (lf 105784551419033653416149022) (lf 7453160222693544607756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3227943)) (node (node (lf 120409073868947) (lf 15704342568) (lf 120409073868947) (lf 120409073868947)) (node (lf 127007083520195) (lf 128658162139236) (lf 127007083520195) (lf 127007083520195)) (node (lf 135805324288167) (lf 6493992586751244533782) (lf 135805324288167) (lf 135805324288167)) (lf 3342687))) (node (node (node (lf 2483101701) (lf 13422878792) (lf 2483101701) (lf 2483101701)) (node (lf 88858040197222780681601030) (lf 8265105209906579554348) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893198023) (lf 8855473099850629562452) (lf 13893198023) (lf 13893198023)) (node (lf 132507192058031) (lf 891813892429758502) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 81605370723245044590002182) (lf 7527172385566955733016) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16040583343) (lf 1117015860944044084) (lf 16040583343) (lf 16040583343)) (node (lf 5839167513) (lf 828744803935240200) (lf 5839167513) (lf 5839167513)) (lf 16644964576)) (node (node (lf 84023517438318590189256710) (lf 8265060165114212745244) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824091) (lf 116561655005256) (lf 12550824091) (lf 12550824091)) (node (lf 794657) (lf 101164465553420) (lf 794657) (lf 794657)) (lf 3522869)) (node (node (lf 87971467575444) (lf 963886874261880872) (lf 87971467575444) (lf 87971467575444)) (node (lf 598087) (lf 8265060189303468556360) (lf 598087) (lf 598087)) (node (lf 62129454243941) (lf 8781505945485701529622) (lf 62129454243941) (lf 62129454243941)) (lf 3391851))) (node (node (node (lf 319495) (lf 1008916274136809479) (lf 319495) (lf 319495)) (node (lf 26940786663433) (lf 14362001460) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396716473472743178256) (lf 8486529212276024311894) (lf 12396716473472743178256) (lf 12396716473472743178256)) (node (lf 132507192074417) (lf 1071957878195994672) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 3288604689) (lf 8265105198911463276568) (lf 3288604689) (lf 3288604689)) (node (lf 131953275011216) (lf 112162400469046) (lf 131953275011216) (lf 131953275011216)) (node (lf 8120770585) (lf 855785093397463048) (lf 8120770585) (lf 8120770585)) (lf 3260685)) (node (node (lf 1677910037) (lf 8855464061865049227292) (lf 1677910037) (lf 1677910037)) (node (lf 12819316910) (lf 131955086458956) (lf 12819316910) (lf 12819316910)) (node (lf 15772442787) (lf 8191075026037589147668) (lf 15772442787) (lf 15772442787)) (lf 3227975)) (node (node (lf 53328528777241) (lf 123153758814248) (lf 53328528777241) (lf 53328528777241)) (node (lf 128106595147913) (lf 9150566955237920948296) (lf 128106595147913) (lf 128106595147913)) (node (lf 66527500509225) (lf 828753601236353050) (lf 66527500509225) (lf 66527500509225)) (lf 3424627))) (node (node (node (lf 684626317392527492) (lf 954846689523728408) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15772115119) (lf 1080973869248479284) (lf 15772115119) (lf 15772115119)) (node (lf 5704933445) (lf 8634112177562782056544) (lf 5704933445) (lf 5704933445)) (node (lf 1728691) (lf 909835988728627270) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 10469310492) (lf 12013707411) (lf 12013707411)) (node (lf 34638307581975) (lf 8486457137089800208438) (lf 34638307581975) (lf 34638307581975)) (node (lf 120410684874907) (lf 6051198665889813790732) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 101715094446217) (lf 8456142888) (lf 101715094446217) (lf 101715094446217)) (node (lf 55530505183301) (lf 128657222615126) (lf 55530505183301) (lf 55530505183301)) (node (lf 61029942616135) (lf 891794094777991188) (lf 61029942616135) (lf 61029942616135)) (lf 3490133)) (node (node (lf 1335331) (lf 1008900880973856812) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 8265096220299510841420) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117020816129425608) (lf 999900283084193824) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 9060024331))))) (node (node (node (node (node (lf 90117) (lf 954846692946640920) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 94566456131628) (lf 1351843) (lf 1351843)) (node (lf 129207314768067) (lf 8855401037858544992332) (lf 129207314768067) (lf 129207314768067)) (node (lf 199018987479138) (lf 8560145022098342395936) (lf 199018987479138) (lf 199018987479138))) (node (node (lf 106507) (lf 7822194189957278826520) (lf 106507) (lf 106507)) (node (lf 128655344107682) (lf 1008918473160097844) (lf 128655344107682) (lf 128655344107682)) (node (lf 14295908500) (lf 1080987064327864416) (lf 14295908500) (lf 14295908500)) (node (lf 8121147479) (lf 1044946176573243466) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 8412490002516081475612) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 1035927978309894198) (lf 105015777091751) (lf 105015777091751)) (node (lf 999919527894007962) (lf 666609715228344332) (lf 999919527894007962) (lf 999919527894007962)) (lf 3244315)) (node (node (lf 828750302635278472) (lf 1035927976698888232) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 97926681115941660810297348) (lf 128657491050586) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 61029808136231) (lf 8191264177221939052564) (lf 61029808136231) (lf 61029808136231)) (lf 3293529))) (node (node (node (lf 1597573) (lf 11543085067) (lf 1597573) (lf 1597573)) (node (lf 94569074278532) (lf 136350985551916) (lf 94569074278532) (lf 94569074278532)) (node (lf 1695823) (lf 9150548947436481200212) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 101166076166180) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 918820095555379332) (lf 112160387203096) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7449468967) (lf 1117010363385823284) (lf 7449468967) (lf 7449468967)) (node (lf 135804653068439) (lf 9150666053121420951658) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130793) (lf 8781650089261079969866) (lf 16712130793) (lf 16712130793))) (node (node (lf 117108525670533) (lf 117658213859356) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651826838) (lf 8855337977568157040698) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123710025162959) (lf 828750301761896460) (lf 123710025162959) (lf 123710025162959)) (lf 3408169)) (node (node (lf 1286173) (lf 954873077803057192) (lf 1286173) (lf 1286173)) (node (lf 127008023044291) (lf 131956831289446) (lf 127008023044291) (lf 127008023044291)) (node (lf 135805726941383) (lf 7305703369191469744150) (lf 135805726941383) (lf 135805726941383)) (lf 3457381))) (node (node (node (lf 4630683653) (lf 15033171979) (lf 4630683653) (lf 4630683653)) (node (lf 100617059360931) (lf 1026915281496997932) (lf 100617059360931) (lf 100617059360931)) (node (lf 16040845519) (lf 9150666041026793046100) (lf 16040845519) (lf 16040845519)) (node (lf 8855513644349823500462) (lf 1071947978161815590) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1695879) (lf 8855337958876459368472) (lf 1695879) (lf 1695879)) (node (lf 62125695639569) (lf 125352782102580) (lf 62125695639569) (lf 62125695639569)) (node (lf 5839069209) (lf 6125057697579801018376) (lf 5839069209) (lf 5839069209)) (lf 3350935)) (node (node (lf 118207768879251) (lf 8634031075386093895708) (lf 118207768879251) (lf 118207768879251)) (node (lf 434221) (lf 128656283091016) (lf 434221) (lf 434221)) (node (lf 7181475939) (lf 999876089398984716) (lf 7181475939) (lf 7181475939)) (lf 3277119)) (node (node (lf 2214846487) (lf 1117009263874179112) (lf 2214846487) (lf 2214846487)) (node (lf 57729259986953) (lf 7896161336625625464904) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129454243881) (lf 1071939182068793366) (lf 62129454243881) (lf 62129454243881)) (lf 3244399))) (node (node (node (lf 1630343) (lf 1008922871206674443) (lf 1630343) (lf 1630343)) (node (lf 57727112224777) (lf 15704342580) (lf 57727112224777) (lf 57727112224777)) (node (lf 14430150867) (lf 9150639020528540401750) (lf 14430150867) (lf 14430150867)) (node (lf 974931) (lf 104465953226814) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 8265123213309972791320) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 125356540198966) (lf 12282388643) (lf 12282388643)) (node (lf 1794139) (lf 1071957875511640072) (lf 1794139) (lf 1794139)) (lf 3260687)) (node (node (lf 2214797333) (lf 1008900880973791272) (lf 2214797333) (lf 2214797333)) (node (lf 5033730115) (lf 123159530176596) (lf 5033730115) (lf 5033730115)) (node (lf 1603338648727339044) (lf 828759098391920660) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3195211)) (node (node (lf 10625756950164884619280) (lf 1053968763756265512) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 127556839325832) (lf 9150593976835685220424) (lf 127556839325832) (lf 127556839325832)) (node (lf 132506789404901) (lf 1044936278955327514) (lf 132506789404901) (lf 132506789404901)) (lf 3449251)))) (node (node (node (node (lf 155655) (lf 10470088732) (lf 155655) (lf 155655)) (node (lf 12013854883) (lf 8412553061706957799468) (lf 12013854883) (lf 12013854883)) (node (lf 1053962173263995074) (lf 8412724216084984234060) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 131407411962059) (lf 1071944679626932256) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 81000833945388945089052676) (lf 9150359763266782461976) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 112158642372660) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839151175) (lf 9150621013826612281444) (lf 5839151175) (lf 5839151175)) (node (lf 8523800631) (lf 1071984267011932264) (lf 8523800631) (lf 8523800631))) (node (node (lf 29139004497941) (lf 963856087936040988) (lf 29139004497941) (lf 29139004497941)) (node (lf 135802102669479) (lf 109963645616186) (lf 135802102669479) (lf 135802102669479)) (node (lf 69825498701911) (lf 8559955859918876213260) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 85231410240267290920763402) (lf 13422362664) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 98530627489893313900199942) (lf 125359358771296) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407277777123) (lf 8781343815899115896854) (lf 131407277777123) (lf 131407277777123)) (lf 3440987))) (node (node (node (lf 1335443) (lf 119855827861556) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 8412634126500250615852) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 909391) (lf 9150593983432754987092) (lf 909391) (lf 909391)) (node (lf 110620845065368920025317422) (lf 1071957877390688292) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 253969) (lf 123155503644696) (lf 253969) (lf 253969)) (node (lf 12819243183) (lf 1080983764853276724) (lf 12819243183) (lf 12819243183)) (node (lf 1108007568553951382) (lf 5682227753418909384712) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 1720444884563640414)) (node (node (lf 954846693886673028) (lf 126454307012636) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16644513974) (lf 8265096210403906191418) (lf 16644513974) (lf 16644513974)) (node (lf 123160269373646) (lf 8781370831999322030092) (lf 123160269373646) (lf 123160269373646)) (lf 3178801)) (node (node (lf 18143888187405) (lf 1117002666804314152) (lf 18143888187405) (lf 18143888187405)) (node (lf 8486466154191170060422) (lf 136355146301546) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 891813891356016662) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3408231))) (node (node (node (lf 11074084997) (lf 15704342539) (lf 11074084997) (lf 11074084997)) (node (lf 1035923583015338118) (lf 954865381221548084) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7584096333) (lf 9150566962934502342742) (lf 7584096333) (lf 7584096333)) (node (lf 1974385) (lf 8781695105466144456742) (lf 1974385) (lf 1974385))) (node (node (lf 1140957193) (lf 8855355973274968883224) (lf 1140957193) (lf 1140957193)) (node (lf 11216124826914795094032) (lf 126452293746740) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 6510256153) (lf 6494001586253917896712) (lf 6510256153) (lf 6510256153)) (lf 3227913)) (node (node (lf 963853893275631750) (lf 8265105201110486532124) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 69823216705591) (lf 116561923440716) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772459235) (lf 5903633724897170210836) (lf 15772459235) (lf 15772459235)) (lf 3178821)) (node (node (lf 4228112411) (lf 1035945568885194792) (lf 4228112411) (lf 4228112411)) (node (lf 7047028805) (lf 954873080621727816) (lf 7047028805) (lf 7047028805)) (node (lf 62129454227497) (lf 8560289131788860375062) (lf 62129454227497) (lf 62129454227497)) (lf 3342703))) (node (node (node (lf 79791760533807327459983364) (lf 1117015860944044039) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10920940892388331913224) (lf 918844280247222324) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 14698602707) (lf 9150593986731289870426) (lf 14698602707) (lf 14698602707)) (node (lf 679987) (lf 1044939579503476798) (lf 679987) (lf 679987))) (node (node (lf 792721505079361672) (lf 8855446045267516456984) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 837769598262853778) (lf 136351656640566) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1558297154224275482) (lf 1044909887320522760) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195157)) (node (node (lf 84122774184073) (lf 94566456066088) (lf 84122774184073) (lf 84122774184073)) (node (lf 14161600707) (lf 131955623329876) (lf 14161600707) (lf 14161600707)) (node (lf 128108474425509) (lf 8781442893991406600212) (lf 128108474425509) (lf 128108474425509)) (lf 3211601)) (node (node (lf 123705863938193) (lf 1080992560946429992) (lf 123705863938193) (lf 123705863938193)) (node (lf 99739700883462732043010058) (lf 8855473093253559795784) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835915977) (lf 828759099197227040) (lf 136904835915977) (lf 136904835915977)) (lf 3416479)))) (node (node (node (node (lf 548875) (lf 109960223064104) (lf 548875) (lf 548875)) (node (lf 1351717) (lf 116559775957036) (lf 1351717) (lf 1351717)) (node (lf 5167996941) (lf 9150611993433217990732) (lf 5167996941) (lf 5167996941)) (node (lf 130857656139978) (lf 6494001601647080685604) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 95118293082253) (lf 954846689523826712) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185293) (lf 1026937269984591924) (lf 11611185293) (lf 11611185293)) (node (lf 47834326425623) (lf 9150666049822886068324) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130791) (lf 8560289153779092930622) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980732527781374738436) (lf 100066027552796) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 100617327796375) (lf 119859250413626) (lf 100617327796375) (lf 100617327796375)) (node (lf 69825364451359) (lf 828744804203675660) (lf 69825364451359) (lf 69825364451359)) (lf 3227941)) (node (node (lf 102814874558611) (lf 15033172008) (lf 102814874558611) (lf 102814874558611)) (node (lf 98531217821735768159698950) (lf 136354475212896) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407277777095) (lf 7305631311597431685142) (lf 131407277777095) (lf 131407277777095)) (lf 3244383))) (node (node (node (lf 1089541) (lf 9060728884) (lf 1089541) (lf 1089541)) (node (lf 56628003282983) (lf 9150539918246993887276) (lf 56628003282983) (lf 56628003282983)) (node (lf 6375989319) (lf 8855464092651374805076) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090831) (lf 8560081975002093977638) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 385055) (lf 131951596797976) (lf 385055) (lf 385055)) (node (lf 1958063) (lf 1035951066443415604) (lf 1958063) (lf 1958063)) (node (lf 6510272597) (lf 5903624711100845686792) (lf 6510272597) (lf 6510272597)) (lf 2040049)) (node (node (lf 30238650343447) (lf 10470015004) (lf 30238650343447) (lf 30238650343447)) (node (lf 12819325107) (lf 9150611983537613340730) (lf 12819325107) (lf 12819325107)) (node (lf 794719) (lf 7010555458514021908492) (lf 794719) (lf 794719)) (lf 3391797)) (node (node (lf 86322065875085) (lf 1053954470104891432) (lf 86322065875085) (lf 86322065875085)) (node (lf 4899528773) (lf 16644030584) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266164902) (lf 855766397136388118) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3309929))) (node (node (node (lf 738671712145571973) (lf 918844280247222279) (lf 738671712145571973) (lf 738671712145571973)) (node (lf 26940786663461) (lf 13422362676) (lf 26940786663461) (lf 26940786663461)) (node (lf 12396716463577138528272) (lf 8855446079352376918102) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 7584161841) (lf 909828291610361904) (lf 7584161841) (lf 7584161841))) (node (node (lf 2214731785) (lf 8855392002071987912728) (lf 2214731785) (lf 2214731785)) (node (lf 131953275027628) (lf 136347898544180) (lf 131953275027628) (lf 131953275027628)) (node (lf 8120967241) (lf 828759097586614280) (lf 8120967241) (lf 8120967241)) (lf 3178765)) (node (node (lf 1253401) (lf 8855446047466539712540) (lf 1253401) (lf 1253401)) (node (lf 105015911309487) (lf 125358016593996) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 7010456383720266088468) (lf 15504007363) (lf 15504007363)) (lf 3342661)) (node (node (lf 6375858207) (lf 1053965465221333032) (lf 6375858207) (lf 6375858207)) (node (lf 598025) (lf 963880279876485192) (lf 598025) (lf 598025)) (node (lf 66528037642313) (lf 7305631313796454940698) (lf 66528037642313) (lf 66528037642313)) (lf 3482023))) (node (node (node (lf 110510650499205) (lf 8264843990133075312664) (lf 110510650499205) (lf 110510650499205)) (node (lf 12550774947) (lf 1008916274136809524) (lf 12550774947) (lf 12550774947)) (node (lf 14698569875) (lf 8855464099248444571744) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 122058139484228) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 1026904286380720152) (lf 1812127763) (lf 1812127763)) (node (lf 1387137825643986964) (lf 8486421108292781178934) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610245066955) (lf 5534689831825006821388) (lf 122610245066955) (lf 122610245066955)) (lf 3162391)) (node (node (lf 101715094462601) (lf 125351036878888) (lf 101715094462601) (lf 101715094462601)) (node (lf 1017928978064261315) (lf 123159664394326) (lf 1017928978064261315) (lf 1017928978064261315)) (node (lf 15369781412) (lf 1044936278552674324) (lf 15369781412) (lf 15369781412)) (lf 3342673)) (node (node (lf 123156108116120) (lf 136347898544168) (lf 123156108116120) (lf 123156108116120)) (node (lf 113813212455107) (lf 1080973870188331080) (lf 113813212455107) (lf 113813212455107)) (node (lf 136905372803273) (lf 855785095008075808) (lf 136905372803273) (lf 136905372803273)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131948911853575) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758972044) (lf 1117004866230616140) (lf 13758972044) (lf 13758972044)) (node (lf 62129856929839) (lf 792723698934480932) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 112710479093893) (lf 100065759117336) (lf 112710479093893) (lf 112710479093893)) (node (lf 3288719399) (lf 116556688949300) (lf 3288719399) (lf 3288719399)) (node (lf 122609976631447) (lf 1053968765098475622) (lf 122609976631447) (lf 122609976631447)) (node (lf 16577781943) (lf 1071967769371164740) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670547) (lf 7896044218846057807900) (lf 117108525670547) (lf 117108525670547)) (node (lf 7010591510958326464662) (lf 131953878499386) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658228184424664121374) (lf 8781325796003048243212) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3260711)) (node (node (lf 102265051635858) (lf 16107044904) (lf 102265051635858) (lf 102265051635858)) (node (lf 118211393167559) (lf 131956697071716) (lf 118211393167559) (lf 118211393167559)) (node (lf 128108608413863) (lf 8560027923010472411158) (lf 128108608413863) (lf 128108608413863)) (lf 3514795))) (node (node (node (lf 4630585349) (lf 13690830859) (lf 4630585349) (lf 4630585349)) (node (lf 88859811084653856798556166) (lf 8412724198492798189612) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14966972619) (lf 1035944470984310868) (lf 14966972619) (lf 14966972619)) (node (lf 131407411994831) (lf 909828290939273254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 1187975) (lf 7822320290746845429784) (lf 1187975) (lf 1187975)) (node (lf 1450033) (lf 123153758814260) (lf 1450033) (lf 1450033)) (node (lf 6510272585) (lf 5903651732698609958920) (lf 6510272585) (lf 6510272585)) (lf 3162371)) (node (node (lf 84023517546404981246148614) (lf 8855355975473992138780) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 104466155454618) (lf 117661166649416) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101321377) (lf 909828289194442764) (lf 15101321377) (lf 15101321377)) (lf 3359031)) (node (node (lf 87971467575436) (lf 1008922871206674472) (lf 87971467575436) (lf 87971467575436)) (node (lf 7047028807) (lf 8412634141893413404744) (lf 7047028807) (lf 7047028807)) (node (lf 66527500755045) (lf 891795194289618966) (lf 66527500755045) (lf 66527500755045)) (lf 3441003))) (node (node (node (lf 581639) (lf 1008916276754251848) (lf 581639) (lf 581639)) (node (lf 57727649128487) (lf 14630469684) (lf 57727649128487) (lf 57727649128487)) (node (lf 1728595) (lf 8634103164865969160278) (lf 1728595) (lf 1728595)) (node (lf 16175194289) (lf 7305766433879904206896) (lf 16175194289) (lf 16175194289))) (node (node (lf 270353) (lf 8412679151501408124952) (lf 270353) (lf 270353)) (node (lf 1466419) (lf 116560447045686) (lf 1466419) (lf 1466419)) (node (lf 12691792315561036808216) (lf 101164197117960) (lf 12691792315561036808216) (lf 12691792315561036808216)) (lf 3326221)) (node (node (lf 18143619768329) (lf 11543085096) (lf 18143619768329) (lf 18143619768329)) (node (lf 12819284142) (lf 136353133035596) (lf 12819284142) (lf 12819284142)) (node (lf 8634112179769926238370) (lf 8560009907512451268628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3260743)) (node (node (lf 10625473221738958618640) (lf 1035953265466703912) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15570903238) (lf 981894678385999944) (lf 15570903238) (lf 15570903238)) (node (lf 108807751488355205487820872) (lf 828759098794573850) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3252619))) (node (node (node (lf 7379382255801213173892) (lf 1008889885857480728) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15772115107) (lf 1117002666804314164) (lf 15772115107) (lf 15772115107)) (node (lf 5704818709) (lf 8855473106447699329120) (lf 5704818709) (lf 5704818709)) (node (lf 135255098540210) (lf 999907981276201030) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14161191059) (lf 954848888546983964) (lf 14161191059) (lf 14161191059)) (node (lf 11437512784544503578662) (lf 8265105215404137693238) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122060489244874) (lf 6124985642184786214924) (lf 122060489244874) (lf 122060489244874)) (lf 3293463)) (node (node (lf 101715631349897) (lf 12214255656) (lf 101715631349897) (lf 101715631349897)) (node (lf 55531042054213) (lf 131955757547606) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029942616103) (lf 999880487445495828) (lf 61029942616103) (lf 61029942616103)) (lf 3178841)) (node (node (lf 2617548835) (lf 1026915279751774252) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 8412670172889455689804) (lf 129206375243971) (lf 129206375243971)) (node (lf 1117024664621465800) (lf 1044936279357980704) (lf 1117024664621465800) (lf 1117024664621465800)) (lf 83571943735320))))) (node (node (node (node (node (lf 155653) (lf 963853892201398296) (lf 155653) (lf 155653)) (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300482) (lf 9150548943038434689100) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 199018987479114) (lf 891800691847757856) (lf 199018987479114) (lf 199018987479114))) (node (node (lf 221195) (lf 7895981166252251250712) (lf 221195) (lf 221195)) (node (lf 128655344124066) (lf 1035940071326974004) (lf 128655344124066) (lf 128655344124066)) (node (lf 14295908500) (lf 1117015861346893920) (lf 14295908500) (lf 14295908500)) (node (lf 8121147447) (lf 1071967774337515594) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 8486276978811053899804) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 8855491097756464660534) (lf 105015777091735) (lf 105015777091735)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (lf 3277083)) (node (node (lf 828750302635262088) (lf 1116992771199516712) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 97926681115943860034904068) (lf 131956025983066) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563847118798918) (lf 8781559987581718446100) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3342681))) (node (node (node (lf 1204359) (lf 1105972) (lf 1204359) (lf 1204359)) (node (lf 125355869642914) (lf 11543756844) (lf 125355869642914) (lf 125355869642914)) (node (lf 647243) (lf 8412697198885266473044) (lf 647243) (lf 647243)) (node (lf 69826438324327) (lf 891813892295540772) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 918828891648401540) (lf 116558433779736) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7449600047) (lf 117656200593460) (lf 7449600047) (lf 7449600047)) (node (lf 135804116066455) (lf 1117021358905032810) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712016057) (lf 8781695125257353756746) (lf 16712016057) (lf 16712016057))) (node (node (lf 702645114753925252) (lf 119857237147676) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 9076653868811560468630) (lf 8855355991966666555450) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245099727) (lf 7010483400919983849484) (lf 122610245099727) (lf 122610245099727)) (lf 3457321)) (node (node (lf 18143888236565) (lf 1008916274136809512) (lf 18143888236565) (lf 18143888236565)) (node (lf 127008023109831) (lf 136354877866086) (lf 127008023109831) (lf 127008023109831)) (node (lf 135805726941351) (lf 8191147084731138834454) (lf 135805726941351) (lf 135805726941351)) (lf 3506533))) (node (node (node (lf 4630814725) (lf 15301640199) (lf 4630814725) (lf 4630814725)) (node (lf 127005875298467) (lf 12214255668) (lf 127005875298467) (lf 127005875298467)) (node (lf 1071978770998051014) (lf 1080980467258097748) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1080995317913600174) (lf 8191246172719034187814) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 1695919) (lf 9150485864056349065240) (lf 1695919) (lf 1695919)) (node (lf 11215841098488869093392) (lf 1053968763756265524) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8120885273) (lf 6493992579054663139336) (lf 8120885273) (lf 8120885273)) (lf 3482023)) (node (node (lf 118209782161559) (lf 8855392004271011168284) (lf 118209782161559) (lf 118209782161559)) (node (lf 434205) (lf 131954818023496) (lf 434205) (lf 434205)) (node (lf 6778806307) (lf 1044912086343778316) (lf 6778806307) (lf 6778806307)) (lf 3309887)) (node (node (lf 4228128799) (lf 116556688949288) (lf 4228128799) (lf 4228128799)) (node (lf 598085) (lf 8265096218100487585864) (lf 598085) (lf 598085)) (node (lf 66527500754985) (lf 7453376400973216923670) (lf 66527500754985) (lf 66527500754985)) (lf 3260783))) (node (node (node (lf 1122313) (lf 1008923970718318599) (lf 1122313) (lf 1122313)) (node (lf 57727649128457) (lf 16107044916) (lf 57727649128457) (lf 57727649128457)) (node (lf 14698586323) (lf 1080981566769725526) (lf 14698586323) (lf 14698586323)) (node (lf 974899) (lf 891817192172601406) (lf 974899) (lf 974899))) (node (node (lf 10805715081) (lf 8412697165899917639704) (lf 10805715081) (lf 10805715081)) (node (lf 12282388627) (lf 126456051843126) (lf 12282388627) (lf 12282388627)) (node (lf 52232909905995) (lf 891787497708224520) (lf 52232909905995) (lf 52232909905995)) (lf 3293455)) (node (node (lf 1677893641) (lf 1026915279751708712) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 125358553464916) (lf 5033746499) (lf 5033746499)) (node (lf 13134550210374361710628) (lf 7010555462912068419604) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3244363)) (node (node (lf 10625756950164750401552) (lf 1080990361923141672) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 15570903176) (lf 1008916276150272072) (lf 15570903176) (lf 15570903176)) (node (lf 136904835916005) (lf 1044919782925172762) (lf 136904835916005) (lf 136904835916005)) (lf 3473785)))) (node (node (node (node (lf 548871) (lf 10469212171) (lf 548871) (lf 548871)) (node (lf 15235080355) (lf 8486340038001930223660) (lf 15235080355) (lf 15235080355)) (node (lf 1053962173398212802) (lf 8486511192379956658252) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16040943843) (lf 8781541979780278698016) (lf 16040943843) (lf 16040943843))) (node (node (lf 81000834017446539126980612) (lf 774702707247513624) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351106279510409228) (lf 963886874261880884) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 6376054855) (lf 1035953267077333092) (lf 6376054855) (lf 6376054855)) (node (lf 7986798679) (lf 891817184522174526) (lf 7986798679) (lf 7986798679))) (node (node (lf 46731190542357) (lf 1026906483658752028) (lf 46731190542357) (lf 46731190542357)) (node (lf 135802102669463) (lf 112162668904506) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701855) (lf 8781316788803793485836) (lf 69825498701855) (lf 69825498701855)) (lf 3244321)) (node (node (lf 85232590831888008332066826) (lf 13690830888) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 98531217785703672605851654) (lf 126458870415456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608643271) (lf 6493974572352735019030) (lf 128108608643271) (lf 128108608643271)) (lf 3473755))) (node (node (node (lf 1597587) (lf 123154362794036) (lf 1597587) (lf 1597587)) (node (lf 125355869642884) (lf 7896161321232462676012) (lf 125355869642884) (lf 125355869642884)) (node (lf 5302214727) (lf 1008922873220038740) (lf 5302214727) (lf 5302214727)) (node (lf 110621361578709332299202606) (lf 1044925280483311652) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 647185) (lf 125354526933016) (lf 647185) (lf 647185)) (node (lf 16040468655) (lf 1117012562409111604) (lf 16040468655) (lf 16040468655)) (node (lf 1108003719927611542) (lf 5903588682303826657288) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 1720444884563640382)) (node (node (lf 954848892909928580) (lf 128653330300956) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136351858475160) (lf 8412670162993851039802) (lf 136351858475160) (lf 136351858475160)) (node (lf 123160269340878) (lf 8560027917512914272268) (lf 123160269340878) (lf 123160269340878)) (lf 3244337)) (node (node (lf 1946329101) (lf 954875276826345512) (lf 1946329101) (lf 1946329101)) (node (lf 8486466157489772093574) (lf 15704506474) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 999900282413105174) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3424615))) (node (node (node (lf 10000375941) (lf 16107044875) (lf 10000375941) (lf 10000375941)) (node (lf 1035927981061849222) (lf 963872580610506804) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 7584096329) (lf 8412724221582542372950) (lf 7584096329) (lf 7584096329)) (node (lf 7584211049) (lf 855785096081817648) (lf 7584211049) (lf 7584211049))) (node (node (lf 2214731789) (lf 7896161310237346398232) (lf 2214731789) (lf 2214731789)) (node (lf 132503030849709) (lf 1080992560946430004) (lf 132503030849709) (lf 132503030849709)) (node (lf 8120868937) (lf 828753600028393480) (lf 8120868937) (lf 8120868937)) (lf 3260681)) (node (node (lf 7896026202252887867526) (lf 9150548916650155622428) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 69823216672815) (lf 117661435084876) (lf 69823216672815) (lf 69823216672815)) (node (lf 15369789635) (lf 828744804740546580) (lf 15369789635) (lf 15369789635)) (lf 3195205)) (node (node (lf 6375596059) (lf 1117010363385823272) (lf 6375596059) (lf 6375596059)) (node (lf 4899512329) (lf 8043744296414825070664) (lf 4899512329) (lf 4899512329)) (node (lf 66527500738633) (lf 8781695096670051434518) (lf 66527500738633) (lf 66527500738633)) (lf 3375473))) (node (node (node (lf 79791760605864921497911300) (lf 85772107743256) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11745468579) (lf 954873077803057204) (lf 11745468579) (lf 11745468579)) (node (lf 14430134467) (lf 1026940570264436826) (lf 14430134467) (lf 14430134467)) (node (lf 1666396739890462770) (lf 1071961177267748926) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1204243) (lf 9150593950447406153752) (lf 1204243) (lf 1204243)) (node (lf 3557187621) (lf 12214845494) (lf 3557187621) (lf 3557187621)) (node (lf 1558297154224209946) (lf 8560181037701221892104) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3227925)) (node (node (lf 101715094462613) (lf 426024) (lf 101715094462613) (lf 101715094462613)) (node (lf 15235342531) (lf 136353669906516) (lf 15235342531) (lf 15235342531)) (node (lf 15571132642) (lf 855785094202769428) (lf 15571132642) (lf 15571132642)) (lf 3244369)) (node (node (lf 123705863905425) (lf 128651317035048) (lf 123705863905425) (lf 123705863905425)) (node (lf 99740291179273090748661770) (lf 9150639012831959007304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 7010555469509138186272) (lf 136905372803301) (lf 136905372803301)) (lf 3359103)))) (node (node (node (node (lf 286739) (lf 117656804573224) (lf 286739) (lf 286739)) (node (lf 29140078370853) (lf 117659287601196) (lf 29140078370853) (lf 29140078370853)) (node (lf 42336231399437) (lf 8855473095452583051340) (lf 42336231399437) (lf 42336231399437)) (node (lf 1957999) (lf 828753601907441700) (lf 1957999) (lf 1957999))) (node (node (lf 112710479126669) (lf 963853888912785432) (lf 112710479126669) (lf 112710479126669)) (node (lf 97318390243469) (lf 1053958868151468084) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232641372183) (lf 1080989263351119972) (lf 52232641372183) (lf 52232641372183)) (node (lf 16712130775) (lf 1044943972181000260) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840614172431630340) (lf 8633895967397272535068) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364418591) (lf 675616914483101708) (lf 69825364418591) (lf 69825364418591)) (lf 3162407)) (node (node (lf 120407060603027) (lf 15301640232) (lf 120407060603027) (lf 120407060603027)) (node (lf 113812943986883) (lf 15033417824) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777063) (lf 8191075027137100775446) (lf 131407277777063) (lf 131407277777063)) (lf 3277151))) (node (node (node (lf 872488965) (lf 12214919222) (lf 872488965) (lf 872488965)) (node (lf 56628540153895) (lf 954857687458938924) (lf 56628540153895) (lf 56628540153895)) (node (lf 7449731143) (lf 9150611997831264501844) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090799) (lf 855785095410728998) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 647199) (lf 136349643374616) (lf 647199) (lf 647199)) (node (lf 12819226791) (lf 1053965465221333044) (lf 12819226791) (lf 12819226791)) (node (lf 5839167561) (lf 828743704423596040) (lf 5839167561) (lf 5839167561)) (lf 2040033)) (node (node (lf 47832447000599) (lf 7822320292945868685340) (lf 47832447000599) (lf 47832447000599)) (node (lf 105015911276699) (lf 9150666026733141884986) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338081) (lf 7305703363693911605260) (lf 6510338081) (lf 6510338081)) (lf 3473717)) (node (node (lf 88521223348365) (lf 1080976068271767592) (lf 88521223348365) (lf 88521223348365)) (node (lf 4899528773) (lf 7822338331533634011208) (lf 4899528773) (lf 4899528773)) (node (lf 9076870067985174806694) (lf 7305766419586253045782) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342697))) (node (node (node (lf 73735) (lf 954873081225707592) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 13690830900) (lf 22542605918217) (lf 22542605918217)) (node (lf 12396716473472877428752) (lf 9150593984532266614870) (lf 12396716473472877428752) (lf 12396716473472877428752)) (node (lf 1657386792662138928) (lf 999900284157935664) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 3288473609) (lf 9150539907251877609496) (lf 3288473609) (lf 3288473609)) (node (lf 1080961229026328720) (lf 102266795671606) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 6510157849) (lf 8191147077034557440008) (lf 6510157849) (lf 6510157849)) (lf 3195149)) (node (node (lf 18143619768341) (lf 9150593952646429409308) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015844192430) (lf 126457528238156) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007331) (lf 828750302298767380) (lf 15504007331) (lf 15504007331)) (lf 3162439)) (node (node (lf 1318945) (lf 1080987063388209192) (lf 1318945) (lf 1318945)) (node (lf 7047028745) (lf 8265123239698251857992) (lf 7047028745) (lf 7047028745)) (node (lf 66528037642281) (lf 8781370839695903424538) (lf 66528037642281) (lf 66528037642281)) (lf 3359091))) (node (node (node (lf 110511187370117) (lf 8855139800492854706200) (lf 110511187370117) (lf 110511187370117)) (node (lf 15772000419) (lf 1035937872303685684) (lf 15772000419) (lf 15772000419)) (node (lf 8043744303020015894674) (lf 9150612004428334268512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1859795) (lf 127555697705028) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 774704900767809564) (lf 10134659219) (lf 10134659219)) (node (lf 1499191) (lf 9150503894947532996662) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 5682263784414951669772) (lf 122610245066907) (lf 122610245066907)) (lf 3211543)) (node (node (lf 88520954912905) (lf 131948911951912) (lf 88520954912905) (lf 88520954912905)) (node (lf 55530236715075) (lf 125358687682646) (lf 55530236715075) (lf 55530236715075)) (node (lf 15571132580) (lf 1071957876316946452) (lf 15571132580) (lf 15571132580)) (lf 3391829)) (node (node (lf 123156108116112) (lf 11543150636) (lf 123156108116112) (lf 123156108116112)) (node (lf 120410416455883) (lf 1117002667207360584) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 101165807730720) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 131948911853579) (lf 1106053) (lf 1106053)) (node (lf 88255274378863047984037892) (lf 126455380754476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13758972044) (lf 8265105231896812109908) (lf 13758972044) (lf 13758972044)) (node (lf 69826572574823) (lf 7305703376888051138596) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 112711552835717) (lf 8412535036313332006936) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259887) (lf 981902372551442484) (lf 4228259887) (lf 4228259887)) (node (lf 118211661586583) (lf 9150666050922397696102) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 1044957166320730180) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321931657349) (lf 109961632350236) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 105785658228184424395685918) (lf 828747003226963980) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3309863)) (node (node (lf 119857237680274) (lf 16643981352) (lf 119857237680274) (lf 119857237680274)) (node (lf 127007486189767) (lf 136354743648356) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407143526599) (lf 828753600967917590) (lf 131407143526599) (lf 131407143526599)) (lf 3375461))) (node (node (node (lf 1409392645) (lf 14227767303) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 8486511174787770613804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714443) (lf 8855491114249139077204) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 999900283486847014) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1433745) (lf 7896107267041817853976) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 1035953265466703924) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120967255) (lf 693629113969360904) (lf 8120967255) (lf 8120967255)) (lf 3187075)) (node (node (lf 84023517546408279848181766) (lf 7896161312436369653788) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 483381) (lf 123158724870216) (lf 483381) (lf 483381)) (node (lf 15101313184) (lf 999900281742016524) (lf 15101313184) (lf 15101313184)) (lf 3424567)) (node (node (lf 86321998758028) (lf 1026937269984591912) (lf 86321998758028) (lf 86321998758028)) (node (lf 4899528713) (lf 8855355999663247949896) (lf 4899528713) (lf 4899528713)) (node (lf 57731273498665) (lf 909809593067536406) (lf 57731273498665) (lf 57731273498665)) (lf 3457387))) (node (node (node (lf 1122439) (lf 1008916274136809483) (lf 1122439) (lf 1122439)) (node (lf 57727112241161) (lf 15033172020) (lf 57727112241161) (lf 57727112241161)) (node (lf 5839167571) (lf 1026938371241181270) (lf 5839167571) (lf 5839167571)) (node (lf 16175145137) (lf 891809487940780080) (lf 16175145137) (lf 16175145137))) (node (node (lf 401425) (lf 8855401009271242670104) (lf 401425) (lf 401425)) (node (lf 3691421747) (lf 117659958689846) (lf 3691421747) (lf 3691421747)) (node (lf 12691900401952093700120) (lf 891813890416492552) (lf 12691900401952093700120) (lf 12691900401952093700120)) (lf 3162383)) (node (node (lf 2214797335) (lf 900814488306286632) (lf 2214797335) (lf 2214797335)) (node (lf 105015844192430) (lf 13691240524) (lf 105015844192430) (lf 105015844192430)) (node (lf 1876069) (lf 8781370836397368541204) (lf 1876069) (lf 1876069)) (lf 3293511)) (node (node (lf 87046200935750735069642768) (lf 1080989262411497512) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13490503816) (lf 8412724213885960978504) (lf 13490503816) (lf 13490503816)) (node (lf 108807456308923179341512744) (lf 7305703371390492999706) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3375481))) (node (node (node (lf 900799099506311300) (lf 1026904284635398168) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 102266259734690) (lf 109959619084340) (lf 102266259734690) (lf 102266259734690)) (node (lf 1531270608053633044) (lf 1035951068054077536) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2023543) (lf 1044943977549987910) (lf 2023543) (lf 2023543))) (node (node (lf 10403111059) (lf 94568469331996) (lf 10403111059) (lf 10403111059)) (node (lf 11437512780695877238806) (lf 9150548930943806783542) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122060489244826) (lf 6493920523659648335884) (lf 122060489244826) (lf 122060489244826)) (lf 3326231)) (node (node (lf 720660063086346376) (lf 954863182198259752) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 55531042086981) (lf 136353804124246) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1044916484390289428) (lf 57731273252903) (lf 57731273252903)) (lf 3211609)) (node (node (lf 3422871587) (lf 1035922479140732972) (lf 3422871587) (lf 3422871587)) (node (lf 129207314784459) (lf 9150539935839179931724) (lf 129207314784459) (lf 129207314784459)) (node (lf 1117024664621449416) (lf 1071957877122252832) (lf 1117024664621449416) (lf 1117024664621449416)) (lf 83565568262155))))) (node (node (node (node (node (lf 286725) (lf 1008889885857349639) (lf 286725) (lf 286725)) (node (lf 15235063971) (lf 102266124582956) (lf 15235063971) (lf 15235063971)) (node (lf 1053955576194228418) (lf 8855419052257054507084) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 199018786078794) (lf 999887084515262496) (lf 199018786078794) (lf 199018786078794))) (node (node (lf 614411) (lf 8043555118842196099096) (lf 614411) (lf 614411)) (node (lf 1417261) (lf 1080976068271767604) (lf 1417261) (lf 1417261)) (node (lf 1745044) (lf 8634112179761805312100) (lf 1745044) (lf 1745044)) (node (lf 8523800679) (lf 1044957171689521246) (lf 8523800679) (lf 8523800679))) (node (node (lf 7748434236364146507923) (lf 10469408796) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 1080963974583681078) (lf 135802505339063) (lf 135802505339063)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (lf 3326235)) (node (node (lf 1269787) (lf 12482723880) (lf 1269787) (lf 1269787)) (node (lf 1630279) (lf 136354072559706) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798886) (lf 8560289130689348747284) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359067))) (node (node (node (lf 1335431) (lf 425995) (lf 1335431) (lf 1335431)) (node (lf 1026915284114751620) (lf 7822320301741961707564) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 647239) (lf 8412724220483030745172) (lf 647239) (lf 647239)) (node (lf 61030076833839) (lf 999900283352629284) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918828892453732493) (lf 117657945423896) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1450159) (lf 1008926169741606964) (lf 1450159) (lf 1450159)) (node (lf 1108007568553951430) (lf 1117024657439916144) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905708339384) (lf 8781695136252470034526) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 7822122132367603810436) (lf 123155772080156) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 136901614297241) (lf 918836587021303866) (lf 136901614297241) (lf 136901614297241)) (node (lf 1008928926708973774) (lf 7305631306099873546252) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3522857)) (node (node (lf 18143888236557) (lf 1026930672914726952) (lf 18143888236557) (lf 18143888236557)) (node (lf 7896134315035445444742) (lf 15436071014) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143297191) (lf 8781442895090918227990) (lf 131407143297191) (lf 131407143297191)) (lf 3539301))) (node (node (node (lf 9463472261) (lf 15436144742) (lf 9463472261) (lf 9463472261)) (node (lf 127005875364007) (lf 963870381587218484) (lf 127005875364007) (lf 127005875364007)) (node (lf 6510190665) (lf 1117009264277127252) (lf 6510190665) (lf 6510190665)) (node (lf 1080995317645164718) (lf 8560289140584953397286) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 113261375783046) (lf 8265060162915189489688) (lf 113261375783046) (lf 113261375783046)) (node (lf 91882494582086001678942224) (lf 1080990361923141684) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 6510256201) (lf 828752500516749320) (lf 6510256201) (lf 6510256201)) (lf 3178761)) (node (node (lf 118209782145171) (lf 9150539909450900865052) (lf 118209782145171) (lf 118209782145171)) (node (lf 368669) (lf 136352864600136) (lf 368669) (lf 368669)) (node (lf 7181492323) (lf 8781541968785162420236) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 6375612447) (lf 1008923970718318632) (lf 6375612447) (lf 6375612447)) (node (lf 7047028805) (lf 8412670170690432434248) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642341) (lf 8781541974282720559126) (lf 66528037642341) (lf 66528037642341)) (lf 3285391))) (node (node (node (lf 40134926082057) (lf 1008923973335646294) (lf 40134926082057) (lf 40134926082057)) (node (lf 10920940892388331929636) (lf 16643981364) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 14295916739) (lf 1117010363788755030) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 909831590682116158) (lf 811091) (lf 811091))) (node (node (lf 11879456905) (lf 981868290106933272) (lf 11879456905) (lf 11879456905)) (node (lf 12550824099) (lf 128655075131446) (lf 12550824099) (lf 12550824099)) (node (lf 52232909840411) (lf 909801896486141960) (lf 52232909840411) (lf 52232909840411)) (lf 3326223)) (node (node (lf 2214797321) (lf 1035922479140667432) (lf 2214797321) (lf 2214797321)) (node (lf 5570617411) (lf 126458065109076) (lf 5570617411) (lf 5570617411)) (node (lf 1603336999258325028) (lf 7305703368091958116372) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3342667)) (node (node (lf 88521223381137) (lf 1117019159478976552) (lf 88521223381137) (lf 88521223381137)) (node (lf 1663051) (lf 8855464086054305038408) (lf 1663051) (lf 1663051)) (node (lf 128108608659657) (lf 8560027928508030550048) (lf 128108608659657) (lf 128108608659657)) (lf 3187075)))) (node (node (node (node (lf 155659) (lf 100059182333963) (lf 155659) (lf 155659)) (node (lf 1466531) (lf 109962706092076) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 8855446073854818779212) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 8560289137286418513952) (lf 16040943819) (lf 16040943819))) (node (node (lf 81000834017453136398098442) (lf 10200973336) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879686309) (lf 981901273039798324) (lf 11879686309) (lf 11879686309)) (node (lf 6376054807) (lf 8855491123045232099428) (lf 6376054807) (lf 6376054807)) (node (lf 7986798647) (lf 1044939574134472766) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 1035913683047710748) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015642841255) (lf 116560715481146) (lf 105015642841255) (lf 105015642841255)) (node (lf 69825364451415) (lf 5903633720499123699724) (lf 69825364451415) (lf 69825364451415)) (lf 3277089)) (node (node (lf 85232590957988797898440714) (lf 14227767336) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 98531217821732469624815622) (lf 128657893703776) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643239) (lf 828750302432985110) (lf 128108608643239) (lf 128108608643239)) (lf 3490139))) (node (node (node (lf 1597603) (lf 126452897726516) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 8486529211176512684116) (lf 6375989323) (lf 6375989323)) (node (lf 110621361574202983892762670) (lf 8560199067492894195748) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 253963) (lf 126454038577176) (lf 253963) (lf 253963)) (node (lf 1433767) (lf 119855223881780) (lf 1433767) (lf 1433767)) (node (lf 1108007568553853078) (lf 5534689829625983565832) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 1720444884563509310)) (node (node (lf 954848893111279748) (lf 131951865233436) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 16644513944) (lf 8265105217603160948794) (lf 16644513944) (lf 16644513944)) (node (lf 122610177982670) (lf 828753600296828940) (lf 122610177982670) (lf 122610177982670)) (lf 3309873)) (node (node (lf 88521223397525) (lf 1008918473160097832) (lf 88521223397525) (lf 88521223397525)) (node (lf 8486466157489704943750) (lf 136355548954736) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 8781695141208057757862) (lf 1044936278686892054) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3457383))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 11074117765) (lf 11074117765)) (node (lf 1035927981531652230) (lf 1026922976333217844) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12396716473472877428808) (lf 8486511197877514797142) (lf 12396716473472877428808) (lf 12396716473472877428808)) (node (lf 62129856913457) (lf 101166881472560) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3288473613) (lf 8265096191712208519192) (lf 3288473613) (lf 3288473613)) (node (lf 132503030833297) (lf 128651317035060) (lf 132503030833297) (lf 132503030833297)) (node (lf 5704851481) (lf 7305658325498614562824) (lf 5704851481) (lf 5704851481)) (lf 3293449)) (node (node (lf 963870386017198214) (lf 8265123215508996046876) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11732412989545260630046) (lf 119860458373196) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15369789603) (lf 8781325800401094754324) (lf 15369789603) (lf 15369789603)) (lf 3227973)) (node (node (lf 4228112407) (lf 1026943867054456872) (lf 4228112407) (lf 4228112407)) (node (lf 57729259970569) (lf 8265105225299742343240) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500738601) (lf 828750302701420570) (lf 66527500738601) (lf 66527500738601)) (lf 3408241))) (node (node (node (lf 79791760605869320014209030) (lf 7822122132363240767512) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 12550791341) (lf 963880277192015924) (lf 12550791341) (lf 12550791341)) (node (lf 14430134419) (lf 1117012562812010586) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 108863999754308) (lf 2023651) (lf 2023651))) (node (node (lf 1543675923) (lf 1008889887871205400) (lf 1543675923) (lf 1543675923)) (node (lf 3557187605) (lf 8265042165009354391606) (lf 3557187605) (lf 3557187605)) (node (lf 1558295504352788506) (lf 8560199052099731406856) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3277077)) (node (node (lf 88520954929289) (lf 117653515960360) (lf 88520954929289) (lf 88520954929289)) (node (lf 14161633475) (lf 14228111444) (lf 14161633475) (lf 14161633475)) (node (lf 127558718603428) (lf 891813891221798932) (lf 127558718603428) (lf 127558718603428)) (lf 3260753)) (node (node (lf 88521156264080) (lf 1117024657037197352) (lf 88521156264080) (lf 88521156264080)) (node (lf 99740291233317385855918090) (lf 1053952272424058952) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132506789388489) (lf 792721499911225376) (lf 132506789388489) (lf 132506789388489)) (lf 3383707)))) (node (node (node (node (lf 548883) (lf 123151745089543) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 119858310889516) (lf 55528357437477) (lf 55528357437477)) (node (lf 5167947789) (lf 9150666036628746534988) (lf 5167947789) (lf 5167947789)) (node (lf 62129856929895) (lf 8560036937906308562980) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 112711552868493) (lf 1008889885857579032) (lf 112711552868493) (lf 112711552868493)) (node (lf 96768634421388) (lf 1080980466318344244) (lf 96768634421388) (lf 96768634421388)) (node (lf 65426780905495) (lf 1117018060370149476) (lf 65426780905495) (lf 65426780905495)) (node (lf 16712130743) (lf 1071965570347876420) (lf 16712130743) (lf 16712130743))) (node (node (lf 86321931657363) (lf 9150404801462079504412) (lf 86321931657363) (lf 86321931657363)) (node (lf 135802505322647) (lf 125356808634426) (lf 135802505322647) (lf 135802505322647)) (node (lf 105785658228184424664186958) (lf 7305586270103599759372) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3211559)) (node (node (lf 120409073885339) (lf 15435874344) (lf 120409073885339) (lf 120409073885339)) (node (lf 118210990497987) (lf 126459138850916) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805324288199) (lf 8781370837496880168982) (lf 135805324288199) (lf 135805324288199)) (lf 3318163))) (node (node (node (lf 1409359877) (lf 12482723851) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 8043744281021662281772) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449862223) (lf 8634112170965712289876) (lf 7449862223) (lf 7449862223)) (node (lf 132507192058063) (lf 101166210383910) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 647215) (lf 10201579544) (lf 647215) (lf 647215)) (node (lf 16040452263) (lf 1080987063388209204) (lf 16040452263) (lf 16040452263)) (node (lf 8120885333) (lf 5903633718300100444168) (lf 8120885333) (lf 8120885333)) (lf 1974497)) (node (node (lf 84022336846697872777953286) (lf 8265042150715703230492) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12819325083) (lf 112163608428616) (lf 12819325083) (lf 12819325083)) (node (lf 6510338081) (lf 855785093665898508) (lf 6510338081) (lf 6510338081)) (lf 3506485)) (node (node (lf 720662262378037388) (lf 1117004865827602472) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 40136939708425) (lf 8043699260418551283784) (lf 40136939708425) (lf 40136939708425)) (node (lf 1908841) (lf 8191210135125922136086) (lf 1908841) (lf 1908841)) (lf 3359083))) (node (node (node (lf 188423) (lf 963880280480464968) (lf 188423) (lf 188423)) (node (lf 57727112241189) (lf 14227767348) (lf 57727112241189) (lf 57727112241189)) (node (lf 12396716473472877395984) (lf 1008923972731666518) (lf 12396716473472877395984) (lf 12396716473472877395984)) (node (lf 16175194345) (lf 1044936280431722544) (lf 16175194345) (lf 16175194345))) (node (node (lf 139273) (lf 8043744270026546003992) (lf 139273) (lf 139273)) (node (lf 131953275027600) (lf 109963377180726) (lf 131953275027600) (lf 131953275027600)) (node (lf 8120967193) (lf 8560081958509419560968) (lf 8120967193) (lf 8120967193)) (lf 3244301)) (node (node (lf 13745439023113) (lf 1008892086894460956) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819316918) (lf 128656551526476) (lf 12819316918) (lf 12819316918)) (node (lf 15772442819) (lf 7010483405318030360596) (lf 15772442819) (lf 15772442819)) (lf 3211591)) (node (node (lf 53328528793625) (lf 1117015860944044072) (lf 53328528793625) (lf 53328528793625)) (node (lf 7047028745) (lf 8855419050058031251528) (lf 7047028745) (lf 7047028745)) (node (lf 62129453998121) (lf 828752501724708890) (lf 62129453998121) (lf 62129453998121)) (lf 3391859))) (node (node (node (lf 110511187435657) (lf 10200875032) (lf 110511187435657) (lf 110511187435657)) (node (lf 15772115117) (lf 1053952271081603124) (lf 15772115117) (lf 15772115117)) (node (lf 1744981) (lf 1026943868799320160) (lf 1744981) (lf 1744981)) (node (lf 1859763) (lf 130854232637508) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 85765396955164) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 918834387998048310) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245001371) (lf 5903624713299868942348) (lf 122610245001371) (lf 122610245001371)) (lf 3227927)) (node (node (lf 101715631349909) (lf 136347495333928) (lf 101715631349909) (lf 101715631349909)) (node (lf 46734412161093) (lf 126458199326806) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 855765297624760340) (lf 1892455) (lf 1892455)) (lf 3424597)) (node (node (lf 123156108083344) (lf 954857684640104492) (lf 123156108083344) (lf 123156108083344)) (node (lf 129206509478091) (lf 7896161338824648720460) (lf 129206509478091) (lf 129206509478091)) (node (lf 1080992019110461640) (lf 891813892027105312) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3506559)))) (node (node (node (node (lf 1204357) (lf 11543085063) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 128654404042796) (lf 125905692565667) (lf 125905692565667)) (node (lf 13758972044) (lf 8412679184486756958292) (lf 13758972044) (lf 13758972044)) (node (lf 62129856897103) (lf 8560081973902582349860) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552966797) (lf 102264782405656) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449485359) (lf 1008923970718318644) (lf 7449485359) (lf 7449485359)) (node (lf 135804653068487) (lf 1080990362862747750) (lf 135804653068487) (lf 135804653068487)) (node (lf 2039929) (lf 8560289158177139441734) (lf 2039929) (lf 2039929))) (node (node (lf 117108525703317) (lf 112160655638556) (lf 117108525703317) (lf 117108525703317)) (node (lf 9076653869361651925142) (lf 12483280954) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 123710025195735) (lf 7010456379322219577356) (lf 123710025195735) (lf 123710025195735)) (lf 3326247)) (node (node (lf 119859250954395) (lf 1032232) (lf 119859250954395) (lf 119859250954395)) (node (lf 127008023060679) (lf 15301853284) (lf 127008023060679) (lf 127008023060679)) (node (lf 131407143526567) (lf 7010555464011580047382) (lf 131407143526567) (lf 131407143526567)) (lf 3391845))) (node (node (node (lf 2483134469) (lf 14227767307) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120685952419553286) (lf 9150593961442522431532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 14966972615) (lf 9150639019429028773972) (lf 14966972615) (lf 14966972615)) (node (lf 1080995317913796814) (lf 1044936279760633894) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 1695889) (lf 8265042148516679974936) (lf 1695889) (lf 1695889)) (node (lf 62125695688745) (lf 1080989262411497524) (lf 62125695688745) (lf 62125695688745)) (node (lf 6510272537) (lf 8559982879317617229832) (lf 6510272537) (lf 6510272537)) (lf 3195139)) (node (node (lf 84023517546408279781031942) (lf 8265096193911231774748) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 483373) (lf 125357748158536) (lf 483373) (lf 483373)) (node (lf 1859683) (lf 1044936278015803404) (lf 1859683) (lf 1859683)) (lf 3162431)) (node (node (lf 87971467526284) (lf 1035944469373550632) (lf 87971467526284) (lf 87971467526284)) (node (lf 7047028807) (lf 9150503904843137646664) (lf 7047028807) (lf 7047028807)) (node (lf 66528037642343) (lf 999881586957123606) (lf 66528037642343) (lf 66528037642343)) (lf 3506539))) (node (node (node (lf 1237127) (lf 1080973869248479239) (lf 1237127) (lf 1237127)) (node (lf 26940786647049) (lf 15301640244) (lf 26940786647049) (lf 26940786647049)) (node (lf 6107603027) (lf 9150621006130030886998) (lf 6107603027) (lf 6107603027)) (node (lf 132507124957360) (lf 1071953475719954480) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 9731940489) (lf 9150548914451132366872) (lf 9731940489) (lf 9731940489)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 12691900407449786056728) (lf 999900281473581064) (lf 12691900407449786056728) (lf 12691900407449786056728)) (lf 3211535)) (node (node (lf 1677910025) (lf 954857684640038952) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 117661971955796) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 8560027921910960783380) (lf 57731139018789) (lf 57731139018789)) (lf 3342663)) (node (node (lf 10625756950164884652056) (lf 1117018059967332392) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 127556839325832) (lf 8486511190180933402696) (lf 127556839325832) (lf 127556839325832)) (node (lf 108807751456828358694338600) (lf 855785094605422618) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408249))) (node (node (node (lf 900803497552822404) (lf 1080947480969150488) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 128654538801314) (lf 954875276826345524) (lf 128654538801314) (lf 128654538801314)) (node (lf 1745106) (lf 8855491120846208843872) (lf 1745106) (lf 1745106)) (node (lf 8523817079) (lf 1071965575314260038) (lf 8523817079) (lf 8523817079))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 8486511180285328752694) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060489179290) (lf 828743704692031500) (lf 122060489179290) (lf 122060489179290)) (lf 3162395)) (node (node (lf 828750302635278484) (lf 963870381587218472) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 97926090784102505085681668) (lf 14362329174) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 56631493189671) (lf 1071938082557165588) (lf 56631493189671) (lf 56631493189671)) (lf 3227993)) (node (node (lf 6644097059) (lf 1053936877918650412) (lf 6644097059) (lf 6644097059)) (node (lf 120410416439491) (lf 8265105227498765598796) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 7305766425083811184672) (lf 1925227) (lf 1925227)) (lf 10200743947))))))
set_option maxRecDepth 524288 in
private def p34480 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x184128424d80c20932125c0610495093e030824e8753018c1d4414f80be053a0a8c05f02a101ee02e807a81030174040414d80be05320a5c05f029501f602e807c8757018c1d543ad80c60eb21d3c063074d3b8e1b48ee29d9f012c7674ead80c23ab2808c05f008e3e2a0a4c05f02e20522807c16703b9403604280f1034a062a805c5570061402607a900780be0522802c46308fd400e02f816f02913f9e02f816f1fcd40060268124875f018c1d747418dee1d027ffc52b0a5a3dfe23585008e8b1e5c3a247678e8e1d9a7a7c04b1dfd01e602480788dff1f9c37f46dd81b2021c7bf85391e9e1b727fec0ef02aa04da7fdc2191d7d3fe610082289fef05040834ff58402089a7f9c39f09593fc615986489fdf0174025807c8dc70cfc48c40b98dc602e27bfc4251efd3fb60258ed29fd70f6403e4f779eee02327f3cfe702913fa60b7805f02963f9e00f8f8a80f305ac03c46ef8f8e1bba7f2c65108a53f8e3aa86c69fc3015404386c31f7d3f7e38087569fbb3bf42da4fdb9f36078a7a8cf5101713f663ab87638fd21d8a7ebc2a7018d3f5602a80b90dba1f9c363806d000e08b27e9c2cf018d3da605c8f69027127c60718fd093d727944f5862513e13f460308fcf8552031a7e6c3c908a13f2e7c181e29f9314c422b4fc785f21c727e2c0bf05ad3eee7dd840c9f8700d40464fbf884a01541b28fbe9f8301547dfc3bd07191b8637080b89f7b1da42294fbb8052031a370c6e10d9601b2373c6e701710d4635483509f7301540ad81389f6f14dc7d34fb58d961db23f5c6dd017108b6116823a8faf1fac3eb866c9f67015412a803900d13db60ad80d304b20a6c38e4f678a6e115a7a5c64b05ad1c7602a8f670f2e1c7411c8015000e3d2a7b3c0550d9e1bec7b64f519ece08fa3a1c7c70e851c6e05c871b03c51afe00d80b91ea21afa3a7c7db0e9d3ec610182289f5f1964766475f8e8e1d7a7d6c65905ad3dde7bb80b89f57013c1498fa98406088a36fc6df01713b1e05c8ec708a13e9e05c84571d8f3b1c36e4fa584023d727d1c6cb0dad3e86230850709d53e7e2838c768fa301843e84f9d85560d627cdc6f70e193e663b987470db50a56071829505a13de607182951ef11b0636087729f2f0aa412447258fa61c927cac6150b691f4615487d09f2719fc3504f918fe21e263f587888fc31f8c3f046e58dca02e23bac7eb0ee93e3e344850b0d5d3e362dd8ebe9ec303847b047ed8fde1fb479246eb8dd61fa43644f8b81ca05bc03c4f89888614aa7b1c0df1ec53e1e10082229f0b017c18281488e331f6c38c4f838e1a1b2e3ed86ca9f03015c05c8f69027d3dfe06e80b89ddb012477646d58fd21b52163cf37058d3df6759879c9ef7158c7a0c66d1e821e727bcc04f01413d9e7b387189eef1b743f386d29ec7011c0504715808e01240de46c38ebe1b0605c86c30dcd1af638a871d0d7a1b04363875d1ec53dd637080b89ec73d8c0364f7386c202e41c686e10eb31f6c3ac4f718e3a1e5c3ae4f6f86ca12541c94f6d80d2001409b4f6b9ed202e27b2cf6501711bde3ed86f69ed31bdc7b3c7db0dc13d963718ee9026d1cbe360872e9ec700241c64f61836a3cca379c7e70de53d7e0348f3581723cd43634f5d856a018418182488e0b1f1c3824f479e8e1c527adc1c9026d3d6615a83209eaf179c1144f558fce1c527a9c05d00f11c063f487008eab1f9c3aa4f518fd21b7a7a7c6bd1e9b1c240ee471b9e6a1c2237cc6f90f8e1c6a7a5c13700d23d263798f478fce1b1a7a2c70b1e871fa43754f418fde1f5279fc6c10e393cf63f887b98fd61ee2116c71d01721b043724225844a00841164f3b81fa068279cc2c51e6f02e43958f358fce1b72799c04d01413cc603082b50fa30804124407f80ba01fa362c6c50fa13cbe011802f04453cb621f852e9d6b19fc75a4f2b8416083433d4f29828a0c82793c09508413c9633f86ae9e471f7c399c7eb0e653c86062852c9e3f081c0184f1d8d161aba39dc7ef0e753c6e231811f09011f663ec866c8eef1f8c3bb4f19820619ea3c3c7ef0f0d3c5e3c387ef0fb93c5607482d09e270cec173827e9e2300ac016855a9e1f02540f581ba9e1b0844159827e9e170ac413e4f09855e09fa783c3fd08313c1619d82031e070ac413f4f01894212640834eff80ba039c03c44af86d212ba77ec43906d2103277dc0f502493be64d68bfd0b9e2fea77bc6b50d6e17f277ac2c70e2a1f9c3954ef3817e14aa76fcedf0d4d3bc621f84a10a4d1cfe3f3873e99db0f441dc8cec9ddf018c1d48699074d3bb602e80e502ea01ea775c75b1dd31f1c37c4ee78752165e2c685970cf53b960618030840f0814103867a9dc7018c21c83a69dc310ec2064edf8d2a14a276ec0e502de07ba76dc443018d3b66337867509553b5e34986a69dab03940b781f09da7039402e817b00f11e463f387909da317f42fb86930cf53b3e02e80e700f93b3607482d69d971144764c7551d8f1f9c3b44ec5855a191a257c439080912a6257867109513b0e104827c9d830fa43024ebf8d42158c75ec7df0f3f1fac3cf4ebb87d213ba75cc5a71d593ade07d810503713ad635086ad0fba3ace3f787ec9d6304140ce4eaf88ce11a40184ead84120abc1284eab9d5612f42608b3c9d572cec2698b729d532df45c984bb168d) (ReplayFast.packedGroup 6 0x42e430151298caa1b143f2508fa11e0e2a893c15f19e5449635a81f6a247137c3c286d0a2430ef41c8511f89ce0faa88ec0510255446e05e81f6a2330724079818aa22f05dc0de5115884a3da2815c0432055444e15880c6a2230ad4124510b879a11ec885806aa21f0cd41ab510d81de03cc67a510b8dd6044a884c2f5206d3da602b8f68a20f154c34d867aa20b02fc05e8644a20710d42bc838ca1ff031405f824b004201f287ec6510595439e07e81509ed710e48734ad183863dac09e4abf866e3c2a16cc78f0fee1e343db86190c02198435542d385b202f41694977813e06fa4b9cabf12e625dc2e58ac092e717542e38972957f2b444ba85cf157d43ee87f90fd067a43ea87ed0fd21fe0cf434a8a590ce212042598a56a20318742e18654a1ff43f48808695162219c424084b3161d43f634a90fd21fe0d1448c8b11023e2c3c25991018d6a2c5287fca4921fb0cf41a08695120e296408f8a57096643ee35a8a5ca1f315042b150f78b0e1ea43ce50f58f3e158a7bdc5411ef543ce23584fc825f03dc0cd4129825e007c09450f18c321ab2877d0d708fd43b6158835aa1d7119423f50e98886191a873c369075143963d087baa1c7119424250e18bde15b286fc6150d55437634e84b0a1b71a7418f50d98f6e181a86bc6750ad943562318480a1a7141479246058c321812868c54b0c25433e1fe84faa19b1a740a284aaa197065c27e44ed8a1213b2864c2b106b1431e35d876aa18b048c24250c38a9e153401850c188ca13ea7e9c2cd1fa542fe0f580c689e3118427850bd8a9615ba85dc20304fd42e63f087baa16f150c30350b588be13ba859c2b1066e0d72858c0590eba1d6479f8f75002208ea857c08708621e6a856c0e1018d42ae00f8222a0a7076c8298088a153014411450a787a601aa852c6d50ead428e1c68fe300d934ce14f82a51a65428621f8499210a13d40f58526a13f00f402b80cd21361f6484ec6f30da5426e0d58088a1330a741a750978076035413283cf00d942562a88612a127033c20a80410119424601d83b7071a423e7f1806aa11b011c051508b81fa400a844c52508d613ea843c0fd0335421627a8eb0a10719342bc862aa103022482981dca0ff1ad40fa507d88d6147c27d507b830a401a83cc0f7035e066a83bc0d10082105c046500b8ab2402a83ac02d01f203ec1d785a38b3a168c33d507386da0dac33d50719e8e08ea837c7bd0f1613a2836c2f5200d3c561558f14a0d703a40f7506983f63ecc7a382388cbb197416b5067887e0eba832c4290f35418e01a83c9082e01ac7d1808a9e9b1bcc7a650618a9615b2813c049204d40760b4901ca02f405c22b505f8d6e0b5a82ec05f018d416e17a835aa0b314e4228505781ea054282ac1dd0116414e36a870aa0a308ec00c838ca09f110c814504d862e0c4433d4edb85723b6a825c43f09420eb2824c6ed0dad411e2a885b0a08b1be411f5043887e0e9a820c6ff031940fe20b808aa07b05e4194503b8a72077281cc207045140de05e835aa06b14042975033817a0d6277ac79b0dce1b1c3af8ef4a06314e40f04f9b87a601ba77ac06d00120e2a38bc535091e07747cd81388bbf0a6c2bd864f1dea08ea1c1c23b0e2e1c7c35d875f0f660e0c1c784b70bbd40be24a813ea05b1e6c7a64fbd8f363ef2815c47b022540a615c8646a04f05e47a94355860a0d52812c2f506a9408e2bb83aea0430cc40c5501f817a0d7280ec1b503dd08ae103822aa0371b2c0364fc181aa0f4c7e0501980963d4a80bc53103ed40561b0838c9ffb11040634feb85720d627f0c76908a13f360e6879a9f8701a47a48f5a9f83194421584529f730ae41ad4f7781ca3dc60ba8f6f80923d4a7b6c3d91fdd0c8e191814a9ecf056c7ad43238d3a0c7218dc31b0ce60c8a7a8cf7107193b9e0418f76845b01641164eab80b23d42754c0631dcd33b62168fe08d7b016c35e47ef81ae3f323f5c4291ecd1fa614e82ca8fcf10bc7b747e381d207d23edceab1d511f660e18ffc8fab018c7f547d383863ee23e5c1c31ed91f262138fc08f8f020c7e147c187a633b2036c05500d901a602a806880d70154035406f80aa01ba0c5c085031508e602c8238811b020c046418d810a06320c8c08503210e3e02d838e871b016c1c64089810602221f6c08707d90e2e02d838a8727016c1c9439180b60e4211ec0590479090602c82408477016411d423f80b208fa09fc057027d04e602b81388277015c09d413d80ae04f209bc057026d0fae04383ea87df021c1f7408b8106022a047c083011d0fc604383f0831f02140c7407980be01e23dec7e30fb11eb63f187ac8e7b1f8c39e47a18fc61e823d8c7db0f611dfe3ed877e8e271f6c38946ed8fb61bb23cdc7e70fd5006e3f3801a8ec31f9c3e047498fce1d8239cc7490e711ca63a487288e4f1d24393478f8f361e3a3bcc79b0ef11ede3e987bc8f5f1f4c3d747a38fa61e8a336c7ef0cd91ed63f787b68f531fbc3d447478e8e1f2a3d9c7470f691e663a387988f0b1d1c3c247738e8e1dca3a9c7470ea51e5e3cb87c88f2b1e5c3d947818f8e1e523a6c7c70f011c3e3e3870e8d771fa43a6466d8faa19b200dc6bb00353d6e07980571eb540360e0900ca027037c0238f529f2f01847cb4f8b80ba3e2a75cc0611d710926030824884a3)) (q (ReplayFast.packedGroup 6 0x16c2912c0d50d79488e33c83209f0f012c7c3438f86c20e3a910c14f20ae061290fc43d0566183c32146bd900a1af290ec33d111d486e028812ca4332c3c1a08920a42f0df489652158d1a1a0c3448ca08baf03a429e45c98b92175a909c69b0a9216aa908c0e705ad483e1478f04a41b175c5f485d5134d175e2eb85d313bd26861be837b13413cb624c8f2c89eb041427a520b87a614e422b46f98df204f2846c0df2119482602480f502d6049a903c46509f948162aa8030a4070d8c20883eaa403164c8d34f0984123c221aac33705620d5280ec0e1203947fe02283c70abe0e028fec43b09ee14aa8fdc0fd1f09417e2ab83fb0c251906074905f03ed18fe31f80c50c8147e630e86ad0fe61cf43d682fb0cd2161a87bc54121f2187487b51f78552092a8fac29d01ba3e9e3298fa6a18f0f1420b804101a2109c1b090c7236e1d5c3ac86bb0eda0dfc2658450a18f0f1420b804101a212e425f837f218e114235fc08501e6072435f51f3897212fc2628c2a8d87021402d848d039a1b0c8db51b3810201fc05f8023074d461e3408541230e1a8274fce9f0d411c4e2c191b2811306ac044421d8dae1c4c10e51f18362028a8f7c1b10339415601e9054a14707ec85151ed89c6149a8f5c4f7033947a61118572a3cf0bd48595053807a06ac0669052a3cb19c433c8324a3c7074424a813881130a2c04451e18356033404551df8d3a0c928eec03d0352044a8edc11323b31bb4381505583564152409c03d019a204a8ebc67509091f2e17c87caa3ab0a2c04651d38a9215b2360c6c108a9473e0fd82388b0b18742c251cb87720f4c66e51bd81aa096414d879b1ed21b1c0028068a2a70f4c8a9506984aa41a28a9c06300ba0ee41e28ce48fdb1fb47c950a384a646f2848c15d0386078a824c197237107f60ff81fd0cd93a7e33687dc9c931d6c3ac8ee91eea003c09c4cd18a9215ba667c6750cde12b265dd1cf19a132c62fe85fb195b15242b94cab85423f1a2d9cf55047516be2d9866f0b5d204e0d5881295a31bcc09b48678cfe1aaa430c3fd0c25215e17c82a115a1215604f8420908f0d941f548198392454a40ac815196632a40d38cb0902b205465681a9197520560d581a51955204e04590490225201600c80072145200e01d806b07021aec36448018a82158200ec06300be017400e88191d3e12a440a84bb07ba204a00ec01d0d2e200c2f9880090071a5c060806100be0c9c3e0c31b06420ccc1ac45f380c601741ee401d80c6017400e85f307c617ac40145f380c601742f9883907720f4c3528cdc8be7018c02e87c11071007606080bb00c6017400e8027100a0f8c2f885f304520b5c35291ca906b0b7442b4805900a20e2404c36121212016031806100ba0ee41e98cce9007211c11a883490032004402886110a92006404880510022184263880290b7030c031805f0a5a392429548578a8243e43478f40900b201442d886709aa215a42dc4bf0986216a402c809100212ec402486180c6017c23184ac90ab215426784cb10b5215643084d510a93a9e35d837e9d3f030c031805f0a5a14ac34a8e4988d612b2723c15d197104fe12086f9027d391674f8e471c8a15e47244e9f9d4e3a7c2bd8ea09d4f15f42c18ea6a3a339ec2c18e88a39f094c66b51cd832e06e28e5c06100ba3334718825f1c29472612c82551c31471e2a485b0a38b096472851c3804209228e0c6cd0eb60ef41c5800900d546fe30786110b5542660e29098a37b0a6c11646bd8d7a08ea8ddc28523730b8419d51b786c20ed41c551b583f646ce151823aa36311fc09551af88a2406e80d876ca35b011c06f807aa3573abc24151a9884a10441f5837f0e9e1d928d3c4410751469605f80bd0c91468e07881a9031913d627a81a0a3433cac124519f89ce06421a8c1d3054a0d428cec1c901e604fa8cdc3710cf546660b4814aa32f13dc2575195820212740a85193839e04fa8c8c3f52111463e06f807ca31b01442b9518b837606fc07b81a0a3131edc3c651878fbe1e7c2b0518588c6460e34e867aa303012403f517f8cd20bca8bec5430ac13c8e34e84aa8ccb171c33287a30ac6198433486a11e460bca332c7350fca0bcc33286a0a2f714248bd86670cc6180479e86aaa2f7142416c9176a2df15248b751798d3a129a8bbc50909d145d630b85470c010ede73b8ce3076e39fa8b9cccd1c6e0edc71c517182120bca838d07100d945be2f3856ca2db104c2088d149aa335546a881a719fd3fce34c8ff2a2d7150c2b1516987d218028b1c5cb0ac537461f484e89aaf17941144d2587d2181a2c5c58b0cf5347e68f91631aae06a46924d1f9a3e37428b3c50909d5459601a806b1f461f1a6a9c7bd0fe5347e6a981ab1a3d458e0d281a71a014586157915f8412092a4d6c2a922ad268e4de89ad06f2268a8aec20f22b1456e1739159842219ea8abc201049545562c18390a2a703cc7b45151a1e610328a7c087085e1e6a8a6c2a103a63dd28a5c5330a39452629985391c0d451e07182910149451619b819aa2871a1c356514181d2031a89fc441075944f6153828f2277080c13e513981ca406289bcd3f007a35ca3f6c7ed0fb944d62e385691d7b3af4350513388da127c1b6867aa2630e5c018512f88d6432a896c5430acd44ae20984111a054496892832ca173) (q (ReplayFast.packedGroup 6 0x4afe3c787f70d550fce1f9926aa5771a642534e9f8a8e1a0474f47a58ef21e9292cc3710ad9202e10882030add1706142802f08190fce40583e70b820fcc93392ab25760d1492c92b7124a2fac49584cd22de247295dd2ab14c629a452d8beb14c245bc2668a52a5572b1c53352978b7e30f494ad27d0fe54a2e2378030a46b05142544beb8d0e18943048acd0f6e0d249454acd88be151c34386090f761efc3de878f05b64aac85a4aa981fa0672538c4c914b90fce2e083f310160f9c9618a8f15522b1c1a292b714e224a2563c34512612aa69338a690c0a18643dd87b70fea299c33f86ad06922aa2555c5c70ca92aa652f8a5b252e150c22f8187158d2a3e95d8a6494e3171c302867f12b348d43dd4951a52a4a8a351c4c914cd17061f9880b1dfa0f9c351843d0d6a25444ac8acd15524b042e0926712b249d495f8a7125461e343db8609098e2faa538c4c717ad17065478a710b824b2455552c1a56e29a2554cefd12b21ad41f3925915514ae61a492ab830e0cea4acc5e50a924b1a4a8c6b507ce4b0c965927524ce4adc95f8951068a25622e0ca731566170455b4c378bca474a567c18706922b1e3de82db067529c65388a7315662adc2a386090f761eb41dc858494e32aac8bd844d14e12aae5558c37158d2b362f883da958b143c95c4aa9956a2b345678a9515522b1428492a31f2230f6343861d0d552a3e5478a9722f62a4261bd2a3231218224a8c5430c0e0d143df92ab12a12a86925865504a6161a53bcc3718791a8e40583f30d6a0f9c9608efd081a0f9c1b786a30d6a0f6c53b46a38d6a1a8c2538aa125834b04965ca5d14d22994964d17b14b52a8692c8a5d24ce12cc55052c78d2616aa962cba90c3a2e82961d25914c54b0693a92b725764afe8bd92bd868a249295dc345125d4ae61c48ea0986f187461b43b78c4a0eda95bc345126529de92c8a76a56b37ac29b8e54a5673d4c1ee52b18c32189463d4c398c32189461c525b8996496a954c6190c4a2b1a53bcacd156a113453b43f390160fcc95452af897a134c5e152ab8f1e4a8e22f9176a533296c52b8a5d14ce29a422f91770cfe4a62942c03105d212c6237867a87e710f41f980bf01864aac25850dd896e2a7a258c6b304e609bc77e83e70cbe1adc0fa84210526027401892850ae617bc33a866f09620d6c86e87da89630ba419d80fd09621f6a94dc4d314d94376237814721b94a16174826f25360cec1ad9285069216dc93a8345124a24c49568932a50b499c95180fb01ea437494252ad8a121fb294dc18724be4a6c95152a9a5524aae1488420a553202c2068371255215cc1498420a55309cc405840d004608a4405840d00520a5c1378097018d4a9e1a28912a54b03747de52a3a4ce356452e52a18a863fee2e78ffaa53f12f4546529d804608a294dd259068a49d4492893312524a5427652999e2e1a8294bca5b14be42d494ac54321b21e32405c855101548869108182a527295c19e8b0ea52304740fb524f86b605dc190492d8c2e30ea405c80b125918262a386250c1124b64968919125a493a943c5b50b5a17ac1d34f8f8bd616b2496c4fd0cf243cc19d9287125a1ad49338345126212dc491492da5220d1449683e7124e0d24499892f12463e3c79e8604a5231acc9339289868a24c42648926a50f13f433c833b069243cc1f39289250e1ad45318a6914ca181430c87b70fea1ab433f868915454a3e3fa8f8ea51b1edc945c7f50d594a2687986b7250f499c942ca5d250712cc52c5281844215ca93fcd6d1aea1aa46b8527d8fc23e4a93dc097084149e630e9142a4ef297493ac345124d202e4058420a1cb43942b15273898e13245f452718cfe44d2937c67f1d7d49b615382d6a4d7246492752699aaa14dc6b8526794ae49961a28920a4c708241578284a4c302f4142802b0335497e07b812ca4bb131c26484b317a1496e26384b31179209625e88cc90170fd41fc809d012e209448c826f018e0d144054919868a0cf448c5259868a24b292bc2b30c8920964128199249d35662998539229211ec6ac4825904a00c4139924ea4ab13242598aa2a4a7173c4b65251898e132453d524f920e0d0452451af81ae46ba840c0cd21011c5e0e38716822b010c08a520b81ae482a87bc5b921ed1b0e21986c2a30f16ec8c3408981b2022282ac0cd20a916163438584a383035c8e051a986c646a287ec0dd21f9453602c914ca01f034c807514b8852452a841c435210541d622090748bbf096c2ef4ced81ae33b2926c0e903ed477607891dca3ab00fc8ea517b8c3245ea8cfc1cd233d455621a9154a07f034481f52298556450284dc03d2135418e06890628fd7036c3f547e981b21fa23f3c05b0fcd3b7e35a8ede8417082c9145203884a480a8f0c03d23c13ebe1568faea49716e487c47d980ae1f62924c0e70fa91f1e06587c6a31f011c8c74f0d8c1a3c32761c2af1d8548f691e924701490a0e2048407005e0dbc8658282a48f0084011924584fe031420352438a8e181a920c5830d7948fe0cb84fea47b02f405f827f005e101a91dc44324730acc06352378686208a91ac7e10d4148ce0cb9206a4630804124522f85c20c728b1c21922c548b6154824e8e471e7c391411588f60452915c02b003e08a2914c2ff04992016100824c847b201411e52278cee) (ReplayFast.packedGroup 6 0x28dc9828029262a0d0c97d841f261132062f286a6883f107c23f8c81090d4c563599306946f00a4982931526324c6c1a184bd200a28da98dc34325f64c2650883e9261134f67408e73082a34f298cc02908314c5620c92eb25f64c5494c53178a162dc298ac5090686284450e83e915913c5e78b8484a60315b49808574a627116c23f53118b6e474a987d1291f254c362d885ad261711041d34029805248ce21d852a805348cc0148f05081600bc0118c50a61345ec5104f0588fe121c2108c8183663c1216cc4610a1e0b642744c498a1e1aaa5ecc4611901249e6248bd9124d31261f98a63189221541f992faa5eb047c2434c49a5860fce35983f2958f14246244963843608644b143f397b2249c1f98a67158e21541f9930698c71a6c2aa867a958f0fcc56349078a1e142462a43f387e62f64483840b124b0dbc23f490798c609cc5ec8c6307e624944838a69005e103421e80c51dfa108497a930b0ce219d49848a60a61712140d98f1322b60d6c34d8a60a6133c242da52f587ce2a541a4848703663c4a951c6750ce24a8a631c3f317b2318c1f98bd90052241c6288f03813610824b3cf030675241e492890692b308644b3492597b22494493c40b004600bc0148c5107e524964928bd9068a249c42a86b712b130262e6898a92b3302477e83e7159a256497a8f250bd20f6a97ac4d324fb0d0c5074f2586862872604c543172a19fc79249278a86302449949258d6e0d145ec892510aa4b941f392eb159a4a64982850906862b2450e4925924a24a449989270a124bac4958beb11f21fcc2e2927ca5730b848c252a3848a16d2626c50f18994a262608c4c92f3085c4bc52538d3219ea79ec215139d3c967fd8992981319fc7fd88f897b343ac1f9478b8a121e2c3f984ed0d474ae479243f387e61a8c5b44a958c4a182479e91428d471acc35b86a292b319fc2dd89590c111a8e1f98bd90d46302454a524789a62ce2604c3f324ce0d0c42a8a1297bf3af48be4a959dfa0f9c204840b018a10f4017836f06e22d845b78b6d16c614245648b6725be0ffc34c8a9497b30fcc52b4ac98c123cf45f5495192a2241a51ec21b0432256a483d2f5120d25461a2924692070d1448143ff849216d21f9c6b30d6e0fcc5c784c917550fce35986b70d4625441f98efd07fe103421e85e325de0f9c51e8b8718122e4a51ec3e7159213241a18a3d17b21f7c7c985c512c52f663dc86089593296c52e92a30a1213243c78ac90fee2faa1f9c95126062f7c5c986a300523bf41f383f30812102c21e802f005a178c9448bd918134a8c284878f0fee2e945f5c6250d0e1aaa5eccc09088e2f625efc4c90d4600a477e83e707e61024205843d005e00b42f19289170213345f58bde92a325443519252a60f0d0c511530586862862929c3e724a60d0c50c84c914454a661a18a16a4a7297c94c925314cd4bbe5348acd868628924a8c6a3260625441f98efd07ce102420580c506de2b345c98b9d170e4a8c3c587a116b64bbc90b4acd89922e0426888ab099a12dc59e8b7307b643341ad85e9159a2e324a8d3030d460fcc77e83e70812102c062836f260a2544556530589922a9c26684b714e62a7c1ed917906b617a45668ab2a6072ecc2648b94a5f31a5433d528f842a26f24b5c21912d5493e0108f96a47b142c355490d868e24327c6c7a90fb925262a086811f19242616e868f0cd91a8e351924f12124c0c93349098d6e1acc1f3924f25f224243518b69129244bc5b18b6d152b12f45af4949929223fc4a089470436150c33f923c92132a544848a9b15262a440cb912f09fa2a3433c90b706761edc1a4928e92bf08644af5303832e13f4782c6750cf23c142b953018cee3c1297fc69b06414bce2359178a49f493c35186b325d3288c1a18a66a49f493c97c86a3248e44bc1a184b714294b961a18a1aa49f1adc53844a78d320e7c2535247868623f2922c68125c948f69798ebea3370dbc8cd45e38bc64ba42d7865f24261f428f4c4b7099231321ffc02f004647a2141d245248e48f47848283032e44bc0dd80c507fe3b9427e81bd1e26083c338812b2332493a97ec3431425240e1a18902a5f70d0c50f52f98d464bde1a292f5868e27d2922c02b005a49128f4c37123d14bce2e788faa5e3013c05152ef84322672976c68316fd4a461b8855a8d470fcc35986a32522499a944c5ef0ada15d41b8822100611a8e1f986a30d6e4a4494452eb8a92178c2b652e98a92178c2b746a38d6e1a8a973c21921f14b962dd86a0a5c7086447c52e18d3216aa96fc2e1220d4b762e788f6a5b70da421c8406a523065c27e847306de09cc20386b7017e3b9404c81bd252206ea569c0c506b50ede5698ac9076e29ea96cc4b712951a8e3518a5c8b8302f405f85c09e2f046c0184ac58c4a2b12640c50f09d1318e0148be118a33abc23f4bed8432262a5f0c09d084123065f68c5117c2135c4604bed97da320425d8c6289df3c5c2774c498a1631228a9d15314a54b5e3dd87a122f9454e19e8b0a98a3134c2608c509073454c41c4cb1996215d296ac69f0d714b4e19e8b1aa5a30a9c14252cf867a2c52966c33d16394b2e19e8b1e96270cf458952c989922e3a963c2dd05e5030e0f4853c805300a40614ac189922e021f9c85507e525465608ad312a22ae2061c0c30819)))) (q (q (ReplayFast.packedGroup 6 0x4cea00ec01d05064bbc94c882f142e0d0c92e482f94222f5c50f401d803a4b94359882f150527fe97d89fe905f4bbc00e86b3105e1a541418a471e364a647d08a1f13ea4dac509861908be439494186a70bd6089451e863f1c554a0e2a18327147a28148b5868b05ba3d02872c5cb12b53e867d08a16948f20bc5238881200a132c5094a47942e0a0c9778a471f43142430c932b0512172c1a1896c942f0d0c53142898a86195414490e51e2520be41781870d660a0c9778a1715074db45324a1795064a0c50a8a171f42287a941ca83148e0d0c52c8a631f431a247d08619257d291e1a18a5a90631b7c3b19202905f4d844188283148e0a0c41892ef105e1acc941834906760b6c5418343140a28545108a17143e1a2c9465283850620c4977882f0d664db497d8a830c321ac68b386b0905f20bc523c2e10d2e4bd49a0482f905e1acc941834906760b6c5238a5b14c629145328a59251b150c99484611aa54a0e41786b32506298a523c6890d16291a941ca4514ca3c7430c91678fe2456e3dc8f1291af142428588d69507142498b483190624c6c174867908fe3c0c095485ba51a3c4a418c85b10620d0c5414f138a86180a541ca150976283a42dc28312ce106401780211dfa103405f92b28507065c42d82830d2a44bc23585250a02456496d840705c20ba40118f1322ce401405e812b014a06ec0b484ac8507065c54e86710cf211942398967150600847849167050614b499980bf064e02941909199037545668ac89668507065c14184fe953b065c86588c10a012a0e0cb8a8290b7065c54e936f22b61a54897846b10b614041fc82e722b24c8a8adca9d25ea456c1a192fd096628528adc197153a4bd499882e10d2e259c8ad846b2506295a998c197153a4dbc9988695225e11ac42d850126660fe4173536f823a026c0de5331832e4dbc33c9332953b065c998847f0a02432c9b78a8307f21a5433b931b153a0134210533188ca4cc29b7c1970a02432c1fa852ca6db0d0c510536b9426131c50753698a8e1a3c30b9367846a161a0b6c16d02e206e2541ca8312cd4d9621e919b081942d685a9363a31218027fec0631ff94d8600e92e5a5ca297a9afd27d14a54d760728080a5334a6452d535ba5f6298a9a0c96700564d029acc7870f394d5e83983aea68300bc23a915ca67f12ac256843f0a554cde0dc81bb009a04aa581c2b72341007600e8b0290434cfc5e184bf11750076410801d14b94c069a08bcf097222fa553c0bf0a59007600e819710422a9c98085f1266d4d5626a8bc8a6a70f9c8ba53518886149a616c46d072e0dca00ec01d1042298a00ec01d1042296a014c655267a1f3a00ec01d1042297200ec02926a23c0c55385f10ada00746165351954e208492e934f8d6629929a6c43b08114d2e1608654a69311b433d53478c324c3a9a2c3e708314d0e7a18756a67b1ee420f4029904200a499e5341896a133c46c533f89761354466533d94ba295c99bc4c714a54cc60cb933090434cdc41081972601208699b9305154e0d0c56692fb142e208450883e922f64cee3598a20904320847818c2d0ad94ce619386a6a66f4c1455385ed0be20d0c510844d141d4cd61f49174a66743b419d4a83804200ac54153318cf211cc4b3802115054cbe30b8c7ca65b28641608992a6571f3c3e687b91d661aac3308602a653186434586aa9e270d6c78952e18876101a553caa725c2299a983c54923f14b865538029255f297494dc4c914ad49765348bd714a9477e34c91dea4a34b8415b8248a48f0e7c1f151f9873e4b828efc39f0b612a9e5539306a2cf06e40de80e101493c160a291de97c7117c75d4aa7954e2f8a751c45f22cd30b62a7854d26452f8e01492fc95772aec5374bcb8992133426888be960700a4562d2fd14ad2aee26584cf17c52ade61684d317952ad6160930e95671a642958499088616d2557c68b23f12a9e2649304954b491c5b14a9d8cf6216c1734a8382564c6a53dca8314f62ae42638a9895072a0c928929a950729cc2668a9094df23b446284c711a9230621d852c912b230492e92af112923065418a6f11812a0e60e8c2b09822f12537c4b7099a2f3a460cbe3096a315244acc2309762f22448c67f0d0a1a04581483382960c6a416c44b089a29aa1dbc5470c2e180a014d0eb076e3c1497a90050d6600a4416847f0cea20c42f8856c906320c444884bf14dd20c626a84bb112920be4178aaf0a0e2a92417c50b0a122a721dbd005076d20b65538a9f15062ad455d8ab705b30fa416c482b9056225c2628a9e9057135c25e889490530a9c07182d4876f1ae4294802925d64ca41db85ef0ada19d42a7854d090a102c08d812300623b94060882b106620a4418882d105e1924284862507d23a8a1dbd2eb00524bd423f84870cea119c2b683ab0cae2acc8c0832f11824c941db4ab38a522a9c54f8ab3156a2aec5628a72a653249c20c532785ce0cea992c4d7097a134c45e532385ce00c40c98966a6434c8426284d9179d4c8645f84c111b1380629985391c010b9e17382e900614c7e0f381bf01be05f298ecae915ce45d4572531b837206f407081f69e1b3c3433d531982263d140ee4029a1d600a298ac61910cd4c26173854f0cf52f5e1f4917a805300a45664a378896111c5eb441f8a8e18943014029a532) (ReplayFast.packedGroup 6 0x151c85c8f929e7303742148f38a89f1edc789544d80be4c9c07e8030a897139c6ec54498b0615ec73e522585364892a23c79f0eea15a4178847c9fcb03747f2544583660672370c0550dc1510e0e8848f27b1510621991b6a87f109c24891b6a87b0abc063543b885a0d941c54211850209f41088612a87314d40e3900ea86f03f48f5510b806e442a817c1d1205d50d61b083b5213b11ec1bf47d9a3c242743ec54338c1e495aa18c0d500d950be34f832ea85b1d3c1c0542b9e7e0902a14ce6d0b063992a13c3e70c2550963078406a847034c0ed8f8300d55086284934ea83f33342c18cdc954315043f887f30fea1e7c3d686c51541475e8eb8572956b175455a465b8cb60a5aa0ec2b322ba46ea87bc5a72771022634390f6807b00f404451c1884e470287ec29f21f9506e0aa941aa3ab033c8ea509b819a426a8ccc0f52331215e02c88569ecb015c7b24e4980ae39227a8c5831ea21c4aa0dc1c327b1423e1e4803b00d51f4e0ad91c1077a3ba43e98017000a423aa0cc0851031505e0258f1ea82b1e7c2b45413855a4502a08cec30b69503e0a384ad279212aaa06c1470641502e9db93baa813050419054078ce219cc08353f785ce00c408b819308de4fdaa02c0df0149500e2d2867aa803117c23e53ff8d3616c2635c54f043e15ba55dc80b0509241e4838abb18d54ff671a825519b14fee34e814509594fe60188193264d0dce2368372a7ef050c08353f585c23ca29a4c69d2691485608b8ff698c3485463053f3852e0b3414253f18d6e1f6a9c8d391096e133459d53ef8a3e43ca3edd28d08fe118c3ed4b27867a2c9a9f6c6a91c4112c634c84b0a7d7047402953e99cc639cc3548e76a7cf0cf458853e58a9a15b29ccc1952731460e2359182a7c7031405f82d0a07f010481f53e18cee15b29efc0fd200d42ae01590aaa7bb26ec11a8c28a7b704e4007879aa7b303bc09c53d785620a129eac36f08094f4e0a58320a7a319d42b95321890e047c99053cf828a3ca486d82b504954f360d881b303094f2e15c8648a79310fc1d453c7892a2062191c32306354f1601893c388e606549e192e10a014f0e27d84fd080e065477253af8d364edc33d5325806e01aa4c3c98712f547269d78cc723923852990d32526414f0619093bf820219ea9ded3b706394eee34e84b0a76f0b8c9dd53afa76e4eba9ddc2e50061261e1a58986a7730adc1255355a6aa22ec26b8bc4a6ab134426488bea37b01648de4c4b963a0d2c5754c2b8a7237ca55dc50b189529be55d8a6f26aa30aa3e5cdad1c7a395466f8e690f9637e29dbc25f04a63332516c8c514594ed66708e5704b238fa9bdc69d08de0b9433d4f179d5e3c5a92dd37b12d92fd60d081bc956f2fd492d8ab69e531a7479453b3813e10729d8c14506354c0633c831ca51b2a945a38b6d098e2e4a552caa5099a132459e4bf597ea311c2638c84a4b713342648be491c74c0494648d791ae238c28788d89043496c41048e791ce141c47053af9c62472466952cda59a299a9d6c1e90d714eae587834b15b52fce5f9844718314b2e9658a688e7b1cf43f953a981f203ec33d4afd8cfe2bf29d3c0bf03ed4e96172831ca747079c06353a1a52a38c412e8cd2a6731a5c99c539f81fe12b29cecb49098e2dba9cdd0bf018e024c8c5539988e613f29cbca5b0a1e29629cac32f106531863408c60a7270ab416b537b867a261a94ac25b04ca3332543ca450696292253cca87088e29e25dbc44d146e2eda5e8d29510cd28b65168b6c918b231425b88c509a2229a144c01d0d6e4d6c9bd82890a8628944fa867f1ff6256a462cb5f098a2292261c4c3118a133c25c8bd0945b2df425c88b485134bbc144834314c928a62e78968919b133426c88cc944f289c26684b71451289e51684c1144d4e4659c84c116bd4e36875938c8987308c46a84c31791231646284b511bd4e3e9a683f298cb19fc3418c64a71b11fc2438467084210640da8ee10a794e2e0cb8500a71319c423f52b1a5623aea303c3e70c0d4e1e2a186008b9b17342e785c713514e16155835aa7071adc00e53818d3616b29bfc5cf13352efe1be8bbe92bf086c4af537d8a3e44ba9bdd37525d12bf6344868b15f94de636a808ea6ef1d8c3b54f0f86a63c3a9bac6b500394dce05f852e9e1f00740cb89671e1e009c06383f50a4248fa5dfc37b177d4dc622f8461184546268c48eba983f12f460f536f8cf211fa9b6c6990cf648162a99204a6d7065c19d536189a221ea97dc50f0d454a6e26288ee803b25e400e84bd25364bec1a1900514294d661a1895a85131864144534f88be1a8e3ef87dd0f123acc35184eaa537007426b929b26823c6c4475341897a296294dd29b00394cee25e84c914594cc60cb9332a1cb0fa43c54a9b8bd2439251aca3506862a6a997c2dd0d161ef2995c39f07b5494e236855324a53e462848ea31f223c72991cf9908a10a262e3828922b61f3a96bd2d71e254c5e2dd85cf13a14bee4bc8ac50992007600e92e8a567134425b88d8a5634d64896528d919e30742618bc4a50728ec1a18ab0a4bb02e43c08518a1cb0e7c2d74fa19e1248ba523c09b037d25e69828a5c803b0074982897894074ac49978c8292f3007452e496b8c32172c355882f9efa45aa141c283068625e2141c96b1405007600e934f0686)) (q (ReplayFast.packedGroup 6 0x54862c184350eb21c641c680190e25547e06e82a304b254761de9240a10f03640e385de92cf13dc77e4317887e01741589113066e039427a8cf7038633cc250908721ce0c5c5e5948e8bbf193c2bd825b0536259c042801119ea177c11d833705620a1c38f82810e8e17fc31549678536016411686e5058e07e43cb82870c562afc78585ff0666259a8fdd1fb19fd546e67b80eb038a3b6c6805071800600448385519810e10947ea551782a2465407f85a29f8f33cc8938fc6a3fb10ec8f590bf23f954560ea81c3038233cca89ccf5037e50daa88d5111a02072c0e78cf519e650dc0f591fcaa2310ec30793caa3eb1d641c6910386c2340a841c53308ad3c2612f8cf885930a7c32880dd084e016c1dd951121fa099412d8261195233fc67d8cf91fda3e9467b8d01038a0b24881835f00260d9437391f51f7a341c3a38537081e420c68485ff25c10b26a8890fd04b633ec32880dd053e0b24143875d0f2e420c2ff8f08aa2315e41dd829f0ca20374213872d0e561cc43ac87610ee6440c1c890830c5a3f9422b835f06ca142c2ff840f1a0e4b84684550f99fe54360b983c11951449630693ca86ab0d5467b814902e203f467a81cb1a0240dc89243558382071467a83551a01542e4048d028f8b039ca838080889f0a9421586a903a614cc31687c50ec21e043b4851b089e138c207840529e55426316914b0f021f12a83c17319fd4d562c18361086a0e4a2c5c5910b152f2e04981be94df29bc9aa8bcb09b2134c467550589a2135c6135503971613245b25501a9ee0cfc5244d5193be3542a7fcae306962c5aa7eccc102be363a625cc4b17654c0e570834b1629352e9818b6e9117057c0b281671a95220e441888aa9f7129433d50dba76e436aa7cc46126c553de1a1833d140d227e90e889ea9eb277c6aa54f3882e1044683501b81ae406ca2d54f182b604f2a77c44121ee169c01783aea9db070c248813ca9d7109c29c83b908ad53a601183a8a9cf10ac62f516581964592a72c04d0259516e208945a97831aa45e04c5f81ae0f4c22b8fb500d5272e62f85cf1395536e7cc8452a8ab18c4a2a53b59ed23924670c0170715331e6638e291c7e09546704cc7a76a097412b8cc6a76b38541318ccc99974e849da4cc38206066a65dccbb1996536c6618cbb1996536c66254e388f60ed445d54e192da28f44ca4ccb9976098413182571995330e12d8cc2a9bf51e41f2536387d24d8c27454dd8ce619dc2d554db84ba09941318e12a44f19cc91354d999f2157c68154d7834e07727efc75907191f9e3f38fdf233d535630c8ab4a9a709cca68c03103324c9aa67c54f043e15caa66c37d22f93cf61cd84ac956313dc2934a3b81de04ea4b8c9711562085c4fc496392c63cf451d54cb8dee0444a64c70d2075531e3aa877a9fc73f8ca1d4f419e821582a62c29b0475530e36a91e0978b2f140888936a9831d543a553d9839e4f62a5fc0d7211d49ce554933298eb30d49398c7491df1334477543597ba49cc5e348ef89a6309a468cc2909ae2342474c4c909a223a2473c0432869235e46b88e711dd52f61d284a89e6f037479b482f905e43c2113c27704f6089a9b3c68f26cd3c3619c90851e1952ee07b91eaa973024c14b54b786de13cc20654b5a75200c28c2c321278246140a554b381ca07c2a05d40b0061504e2219412a9630ff491f4e17888610ec84a4cc988d64f5265dce171976332270bce1704b2095470f4e179c2e097c7194d95839207040e68d94a95f14dc0f048678a12219a98cc0ef03864c62a02c047280952b62308dd0a94b0c9c0a28180a92f18643014c8b8886525a4efd4a513be322aa55c659243d0b1638c872d058952a607b80fb09f9529e3189094a94b06ac64554a39cca15f471a54a1854208fa980c6712601527e5d38b1906962b92888c201062a4442920c43524815276065806ca08f0acc1424f519ea238a472b82531c7d3d467a8826104ae38c27a8ce1904b638526e7c645208e191a649cd0319f6341421a81fb06c20ed47a84c8b9a46069468e49e7876a11ec49a49df8352373a4edc9db1916277c4f785b913cd276e649949d13ba16fc4ed549d8b76171c4f24c938b8a173c2ea8c889917527464985c3191552762de85cb193908762e88c92807f00fc145821d23a9521e01c9486a93709940375499807201aaa4bc2b90c89391e0b38e46a92b00ac092549381e604e2a48c0f30319523e8ae827ca91b08242ca824aa9171464076948989c6067238dc29d0e35521e12f8068a90b0a843cd54838922136aa40c03500d551fe0808150a8fb1cbc3f44f37853e3cdc87e547b8ea61b6aa3cc04b0ada08a281dc0db207551de1049475855e0922a39d231009602f47a9547181ce0aa416b546f81fa052a77dc0491df551b6024812aa8d703940fb4c2f98e230bc2648c8a8f6710e41b483ae8bbb15ec8da871f0f661772a34c013003208b2a33c50b114e07644915465855a3f14762505987724162a31c4370c5d51861fe8500a8bf03d40a6545d828a060aa2dc42508a5354e34a86a686e319d427e850106e24b8251fcd530d5d28ce33c86730955220ea2d88890992220a445ca33147e132c445545b89ae134451754598c322f7c2089386a8af1a6ca2ac5510b59514e20184faa8a311bc2564f7da4f23df492550b98c32) (q (ReplayFast.packedGroup 6 0x33e4a6c85dc870733ec7668cfd070655dc6824383aa821afc685825b1a060d841df857d053603947a99139006633e4a6c81fb07053b3635f8d0b055a551c68284412ac51afeaa18d051d9a343435f8faf19f91afe2138d03202e33ec7668d0d291a552c8db86bf0eba33cc79f8fe702de0bd489c957319f13b4e67f82b50606470c7695045a08a04f2aa1c3d92a8555de22080e52aeb017491c557383f608e4129825719fa3ebc685554381ca550a881d103072500560e7805705f204fc7ba8f810e320054120413f801e004409f52a58ca24a92ab8c1c3038a33cc18a8d00aadf109c2158d050b4e3432ab6c2f51f71555e18a8151277f03fc9df551781ce32a401c80c9016e109421384290856341c6828d091a1a0da4250930b0f660ec4a8b85a705ea555c67d82391e8f3d1c036556b9e9253c27e4cfc90a5954e6a9c8ca8aacf0ad401581032ace19ec9dd869904a1559e01582b50b3e54b412852618eaa54b475c8ead1a0a15dc2ca83910786342a834c4a11a113ede2148fb6a06b183c81a45c1866e13d4031843f2226032415885c119fa039c89e8ca919f2056c9308cfb204a41a2930d47722c21a6c18785a10cf53c660738cfd07b221ec685825b04c233ec43fccff1f4a33e243dc0e519ee039c67e807707b2342c329815d0a7221fc35b887a8b830cdc27a843f222649846838ee309ee170424f81a10c223c62930d567066e13d421f9261222555a62ff8284a4c3015c19b815d0dba068c8a292612166007c0168551275d559e02b8f6b2792341c016914502ba068c36e5355a6aa340a3e2c04b19f2094c67e87c519fe039c040817b19ee095c68580591a06008c9008d0d054633cc0e1808102a6036c76383c50a7210ac6838ee308723dac2448699283233d49ed8451081e465c66484aaa7b71db43b486f727b53b1e212808701b60f64040807d1a0644ac01192011a1a559467d8059054633fc0b98cf30a720f140e18ec6aacb0f642cd90ff0751558e02e80e7018d558667b93bd05ea054c02a806501920614184830519f6340415081c50f3641a40018cf918be0a3c32582d2aa1f34242468d092a1e1d549de815301920e2c009800919fe01ac18483050d9633ec8a68d00aabf03a467b80c9017e340c895908f07921b1c36887490ee6480c22884e30a6214dc2938d08aabb071414e879aaab733d4198819aa77b4ef4aad955982e233fa9dec173028a017c2138425085634146838d0d06d21ecc77195590d36169c03a93bcaab705142118ca9030a0c24186830119f6556c12e8d0b084e10ac6828d0d0b264d5aaadcca9028a054c17a80ad084606141868301060a340421383d31a0a01bc9ab86c70aee3d54a5055598846109c214842b1a0a34246868369074e01dc76d555784aa555667f830919f5553601d8d029f5b33fc1848cf28c4f03741d9805b084a021c3b68f7528b652343298d0a8c370ee406d81d506ca016c212808700ba186c67e948d2a9a1d943b68f75038a071c0e181c11a0234246798cf529d6109432586511a1a3b6c88285ff07e2138c0df8aa88c37036c1b2842500ba039c89595551a12186c0e281c3038234046798cf51db64164686876d0eb250ec1c684890b06439c18a8cfa8c375554684912b1a06036c1b2805b084a021c313838d0eae1d643b1876d1eea0fb4a2d82990bfe192c30d8d0d08861912313d12b01ce036c1b2805b084a021c82c876b0ed21d8c3cd83ed0532189c7d68d0caaab44ac06d84250a6e11443b687592aa955363ac943b091255340e181c119e633d4a83946eaa9b523402d8087084a036c3cd876901b610948959058a91b0a6414d829f19f65234686508b84a607ec14d842700b60374221843d1a12341c043908b19ee071c7ba875907725552845c087084e016c1dc954d0eba1d6479f8f75047207440e682f519e6422c67a55398772016c67e80dd04be00e403686c70eaa3d54a9c8cfb053607eca8f82391a1a0bd4221843d1a12341c8a7943b03a207342448cf321ce33d2a9cc3b919fa037412f803900da1b1c3aa9538aaab1234a1d555381ca32a41dc825f00725522a9ec42b1a191afe80b8cfb0536016c681836119fe3fb47698cf9006607ec129842701ba50fc35f875d19ea3cfc11c82f505f242cc68050179d9a343415b859504960084a9e4ecd8c2a405c6798ecd19fa5504aa94ecdaa82340c21a954b236e1d7479f80e51e9e02047a98cf900425554154824b0bd23b32aaaccfb0546160c0fd824105f234041558640aaa703947a980e51a06552c21a805d009633e4aa88cfb01020ec48db87590ca203743b6845308ae53cc2998d09087650f2aa8c25326aa160c3ae8f3f2369405e072816f202e33f4aa780c50c81452e354914aaa9f01747eb50179a1a10d4aa580e502de340c1b083b907161d643b6865101ba405aaa6d43b2a9712242488fe919e5552606b806caa8f16dcaa2c0e5070e0f6caa1c0812a8305ec67f553f8f0a137aa9eced319fd54ee06e865308ad1f0e8fa8cfb0f861d64a9cd5332a6f15dc8b05535861233faa99d1030f91493e927807caa6348c467c552fa6ae3412a5bc43b296d54b61818cfeaa570d8c681422d80b21b9c116876700320fc2a94c2f52a4f42cc67a552584a6548e67c91f58b0610d406e86512a3e32a467f8fed19ee53ac1dc91f50ed9) (ReplayFast.packedGroup 6 0x183c68385ff05423404ac5833719ea0cc414d8cfd053255b4ab18ca9004a48a467b80b7016603b4016853709ce467c38187070d961d9c3cc83f10a3200241b284891a0a4c2c1d88f72ab1733ec15090c91a0155b667d82a11a020a641ac82a31a1a10f468384431a120a8468080ed06620cdc67a84e7233e1c1c3b39151a406340a305c43d0c164542aa1c1d306aa0c1468051fb876214cc214957b0ee61e64228840f095e138c68191fb0a3150f67b58ca90a6610a4abd8d03211e47ec36386d10f221dcc28c87ef09c6103c25751fb80c60ec4299957b03a207340e381d319e633d467b8d0101fa47ec84786d10ee6215c21c922919fa50f41cf9542a3f7054c8fd5543887200ec299842918be192c32890291a1950f6aac814aa70b071c7db47478af60a8c12e823b0e3e1dcc3a3943c9f6718540fc802b004215dc2aa802705ea0b8c631869b048a12742d68cfb02964924151824102a632a47aa86c72af65622013c02b004e33cc0a891950d324572013c577004e082467d4027aa8655ec0fc802705464e140438d07054e080c21c8cf92ac6031c65480e904aa33dc11d815b1eaa1b1c7d953858546015c215957b03f23dd438c824105f24e146805543804e07440e181cf1a1233dc680843f245154de17192a318c5546e0e780572af61b1c3aa8131001e005c3cd82a1053a33ec67e951b195245842bb85a70f923412a8dc20922c251dc2ca844ea14f073c02b957b02b650c485386c70d961d5437994f1026e1224007801710d23434a778d052a6e1f22853d57b214d50c60e780572af6000c0048005007204dc67c86fd0dee26b43af85770f9234142d38d0d10d310ac1528f748d870964a1843bf8a6e071c682842707621b0c2c18cfb2a860efc30e87ea8d8714dc0e381d50a0a34141b08427076255ec1c6875b0eb21e043b687eb0a7a1234aa185190c461aa42718e490d8634044348cf50952539e19b8f3aa91710ec1ee92df80ba039c7eb51ff82a607da825c7990ebe340c1d8957b2096341421394eb06c2192c328838d1a1a15dc90f504b876214e4abd90451a1210a40e387eb2a7611443288d0b081e3434257859309c61ecc2448518a08b340c29c904b07b241146548d0d0076059c32894e6a0970ec429c957b1a16194ca9d84590856103c686860f25b5411629c81d52af6018c15d83d91952340c0b3908f0d9a1c3ca8d81e290af55ec68394f3084a114240cc4410df30ab4ab142b9810e10a4abd8441070633dc0ae848f10ae340415c86f90dbb123c0ae8059010e071c21485392af60a6c36e86e710323da40d18799291633d280fc48909c614627b9c0d302ce01aa724d57b00b60e0c67b8d03038e0ecc7b9458d9c920e2a12bc2570b1a342c429c023249233f4a46838319ee03641b48d07010e340c1b5802d083653cc2128539078a1144429876b0ed21d8c3cd9203038607042718cf319ea412c250815125be06822c6c25706d2341c681835f083653cc21283c72af60e0c67b8539177211443b6874f23fe33e47678cfd0ca61adc5de4257887e0e0c67b93c9074e12242508cf304ae33ec2d3859b1a1a342c2e0842b0b19170614c829f0df116360e180572af614e432683d127b6115a12bc43f074e1284679849909124f242bb838319ee0174822957b04ae342c2c685931d5234341519419002a170467a8d010f8a0cd403e93af203d095e822843f070633dc12b85c105320a6c37cd56319f917069e48577087e0e9c24484a119e6070c37c8d012af650642e08cf4a08b0e0c67b843f074e128467981c309124f242bb80b7085634349008d0b04ae1be4680956d20891be617c86f92941095e12b825b19f23b3c67e5589a11e340aabdc0d701b655eaac3c06b00120e32ac2c1530101560e0b98080ab034574142557f8aa2183c2d6557d81b20354abdccf7070632a2abcd52d1a0155de2cd824aaae70e0caa5c15d19ed551e02582290a9251e2aa2ceeb02790e3e1c78d02aa871234a20851d0f021d6aaa0c495072154260099537072553b617a8248a933018c889543d85460974211843f087218b46848d0707aa035ca8c850d08ad405e22083ae97bb0bd4032842701ae2f743638f55202e08f48e1d16119f508f61e1825d0afa08f25eec3bd01ae054ca4d806f293233f412e8cf919f608045ee5139892233ca80bc1531952035c2bb84272a153f9e21d8d0897bb035c1548153084e092c2bb950a889f33cc1c180e70552092c5ee8f5302fe039c03e8f5302a60aa4125869b05ea0c0c17f8d0105ae192c1d88577070633dc80b8d050b4e41cc1ce8fe71a1a340c2278d08a02f036ca7694eb0ee61bf27f3c06120e616841cf80310cf61adc239852897bb0e0c67b80e70552342c02594d919a2340c1e38fe700ea0b5c29c86b717b93f9e07382a9010201841ed839d018d3ebeaa4826319f233fc18487d09da703a482e4ecd884a0d8c1f646bf87b2342a1dfc361084e1db43ac953707190e0e1c18d050d7e55121c1c3bf070654d47f343bf8706017407283bf1a1210fca1e43bf9d9a0efc2bb916107053b361c185dd841243da1dfcd0d086e0e0c7698d010d520a9467981cf0d7e342c247864d2a110e0e67d86bf1a1603941c18d0d077e33f4aa08f4f010233e41d8825729b219342ee43bfaa821afc685864f04b6039404091390762))))) (q (q (q (ReplayFast.packedGroup 6 0x1c1467d82590e3e1f560808cf301da1224893813a8e3f0f5c67e8319005a0ebc2bb85a3047e343438f86510ee63f22382c2b50e091d9e0808cf301da1d9a3cbc10119e603b40e78767826e1c4eab9912719511c1e12e90711d550f5e153810119e60c64076802d004a031cab180c901d232a467b815b038604dc7b28ee9010a000c3668cf500d6040c08283d68e0b0094063810119e600ac0e881c30392342467b8cf52142040c9dd824a8d7f10ac68685a7049510c601594ec844f0bd41264101844e04041f8c2b31a1904061138101054e33f2080c10119f60abc1134101844e02f400f810104b2549412d8ca91a0a1f546854101aafa0fc411380c501fa33d40428319005a10c46848437020232a42518d050e0a15dc2bd86bf07511c162518d05070633dc02c957d0dca1cbc05e90a319f20ac468087e90c9e1afc7f744a3aafa160c851952282030fc402c80fd19ea021418c8f750eb21b9479f81011a0a160c3898eab0032001c17a83931ebe12240a9814e82030fc407e8cf5010a0c6411380c5020203fc01684a307af0ec475483d71a15128eaa686e0886310ac02c957d07e2089c07e8cf5010a0c64372872f056234042188ca9070633dc32887e888630fc402c80fd19ea021418c8f75044e031401684311a0a0f04a90443189420ebc1d3857707623f521f8c227018a02f407e8cf50632009405581cd0382072c6848cf71a023b6c1c19229056a34346548cfd19f60964a4c951d1a0908b61dc92411951089e012822d018e089c6808cff060a40da1aac30519fd08b6abd82271a0208b467f830506a908b621180bf280633ec02c80fd19ea021418c80b90dca3dd437387051e7e1e5c3ac8767045a34341f88439087634142c1843100321c4ca928cfd094617fc7a5862a894700ac142892705ad10c6211843087e303f467a80850632108ca018cfb00b202e438286e70ece08b46868f750eb203b40158d0707e20a14198919f1a1210fc682858306ca10c61dc838c87e3341c6868423010a0c6402c86e70ece3dd43ac86e50f2e17fc1f884e71a1210fc682858306ca18ac1c6844907d90fc6211952b07e108b621180ed00561104221843d1a0a342468384e7233e0d943834227a80633ec02c80fd19ea021407f831900560d240e582272af608b42118441088610f43738d051a12341c3b384e706ca385c1f8422d844e55ec07e8cf503960d24a018cfb010a040407f8319005610c42bb85a30b163414685860b283a128c2ff860f1a12341c21984e70459182e12d825d19fa558c65444a3a83a1834307867b0a02128a218c22701fa0d2407f802b0862341c307941c886300b41138f0108623414abd80fd19ea021418c81cb280633ec02c80ff0202182c3738767069200ac1b2941d0bfe0fc427184a30c1a19ea251c4a30a5d3c06113957b01fa33d404283190396500c67d8059005a03fc080860b0dce1d9c1a4802b1a123c0468384e7283a18342ff867b07e20d9468284a5202d3c0630784fd0819182e7808d09086610bc6828d07202e182ca7d4f01886218be2138d048863128480b4227aaf6343407e8cf50396500c67d8059010a0c64317843101723dd43c08759044e122478093551a093c0624480fd19ea072c250914b1a11089e07e8cf5010a0c640e5940319f6016421886e70ece1b943cb82271a123c042c18d050f66341c27391509e031aa41a480ff01fa0c6401594631c2f17fca0e4227886200b48338d0519fe500c67d858300b203f467a80850632072c7ba86cb0eb2089c0a7815302e65434ac38ca8844f500c67d858300b203f467a80850632072c3728f3f0692040407f801f00560bd418682411d5619ec0fd9525237633e467e854b044e44f2218c0ff01fa10dc21a84311a1234146838f010f6518be686940319f6016407e95690d321a6c0a7956d085617fc2bb8d0d19ea072c04283190dca02e43cb870f0c5e1aa46848e1702a6072c01280c70a5a14c40f681e319ed55b607e834901fe00aca0e556981fa0d2408080ff005619ec2a8941d86760a12a01d53528054eee2d085a90cf51c1e1f883312ad10c6614c802b0e0e0924ab68d0d283a341418c8707016e03b417a82e52b1a15dc2ca859f0c764c2c68593bb020211cc679852f1a1240bc37e875f07765502ac6c7070532562e015824aaadb1c1c14c802b04920a94ab68d00a83b1c1ca0e957905ca0c64383802d054a34342d3860d2776405aab6d52d0e0d50763838299280700ac12443198e0e0a64015831904911f9e8cf8d0686331c1c18c8d0d054a55e218cc707053203b401587e70882110c21e8d051a12341ca01825105ea0ee418c8cf3092a40bc775943a863300ac38382992806094407e810106320c54a0e54038fce1104682843d1a0e0d942218d090e0e02dc076802d003e00942bb85951a160eec1c687570e02500c19882e7233e4c2c0828cf4a8070a6401582848fcf0a64015828505320094383802d003e00ac17387e704964c2e2cf94028fcf00b41988707053203b40808473020a11bc679840d19ea341c32485770b4e34143f3852f1a111c1e14c8025005633ec151829b1a1a33f4ab6870704fe3f4c322470799f60a84680958b066e00b4012801f05ce55b41518d0d005618343838d09206a11bc94284a3020d40d681a84730a5d1c1e67d82a31a1a) (ReplayFast.packedGroup 6 0xe0ca0983b9195233f477a844f0eba1d7c79f86d10d8604cc037444f815a34140338cfb0772009405c8d0d03fa3424a098cfd08620e0c65492250aee0404679831900ae125c128957b044e3bd422180c7287654446834431817234340338cfb03fa3424012822d19ee0e0ca098ca904b233f2116c25101723434113957b092e0404679831901da070c21840b983fa3424128957b092e02b4682810119e60c64076801f089e33f405c8cf703861f4c654956301ce10ec7a98d0702a6021c7b440b981720944012844f19fa019c67d8383228232a49f18255051e33e205cc0ad1a0a019c67d85832af6125c0808cf3063202e40e18cf7070608b2227c0ad1a0a019c67d85832af6125c0808cf30632549405c81c319ee0e0ca8f8ca884a3125c0338cfb015a34140808cf3063255ec1598d0d0b0600541588d0080cf0abc0fe8d0900ce33d40828103020233cc18c80ed004a00acabd8497089e343498582270886094406382f51f02073c680956726e606641ac444f892e02b4682810119e603b4015844f19520ef4ac5857707221d6c774824905ea464cabc4497815a34140809138889f019c67a8105015a3414080802d003e0094015824904964ebc2c78d0b089e0b2467e439388762ac21aec577049507f60568d0501da0404679835d205e1bf43af81fd19f6074424a83192af654247c0435d83fa33ec17a802b28e907f60808cf306ba0be40fe8d0086bb02b4682835d1a1a160c0808cf303a2125418c80ed2af604fc7c041fd83fa33f4153905a86bb07f467e82ad06ba089e0338cf5005a00ac04382271a0d0d76abd810119e607440568d05092a0c64076862f1f0107f60808cf303a202b46828495063203b4abe81fd19520e0c67b83931a1a0d74218c15d1ed10d7601580871a0e0d74206c60f208d0e4eabe810119e607440568d05092a0c642c1952501710d760338cf5015a34140808cf301da0cc419b8d0105f240bc3a0909883fb55f40808cf303a202b4682849500ce33d418c802d0056096405c85831a1a07f40438d070566089e21e860f050a066420641fd820233cc18c81d1015a341424a80ed224e3da205cd0b128d20e4a033c0ad1a0a04046798057063202140e4806719fa125cabe85770172342424a84330dce1d7c88140b9815a341421380b91a02019c67e81fd004a55f425180c7020233cc0e48085030e015c18c80ed005a007c36f8701044e0bd41ae833105ce064408384e31fa9089e042810119e607240338cfd2afa10c205cc06719fa02e467d810119e60be4113406780ce343405c8cfb020233cc0e48085015a341418c80ed004a0ab4abd84a3018e558c0748ca919ee056c2138f650c5f0bd442b44a380ce34340808cf3039202140568d0500ae0c64211843d08861b9c6838d090ebe18ba24bc0671a1a040467981c9010a02b46828057063233f4abe84a30dce1d7c24b843d0886341c684862f86ca12541dc838a892f04046798187280e019c6868cfd03fa125c17a80b919f60be4680862f1a120094063957d03920c64042805709461b7c38080ed234a0d7430783310fcd18be01280c7005a007c01591a5224a0d749429034894707f40338d0d015a34140128423085a031c683860f2349125e0568d05084e33f4abe8fc8886302b42188d04844f55f47e480ad0c5d07f61f88067817233ec0808cf3039202140568d05086a019c2518cfc80cf0a9cabd810119e602e467d81fd05f23404033835a83fb02b47a58d0480cf02b46828435017233ec2c18101030e33cc0e4808500ae0c6407682f505ca041c22d957b0dca1b9c7b28f811d563cfc3af84972a4a090400c81fb03fa0e343908067077609aa05cc02b0172089cabe91f719f9089e0c380b920e200ac1138fc8a0e302b46828101004a00ac21184350866343468482b704a2031c172810708e63f5623793729e030ad4a968248817355ec05c8d0b0b2a3c040568d051a1a3d2e21a8f4a9f9302b46828f4b820233cc04281c9086303b418c84911f0102e60568d05084e040405681870b6e3d2c15b957b0b3e33cc0e480851a0a015c18c80ed005a007c012802b01723ba4218902f233a342424484430a5e11cc9d782489e97501ca6e85ab0cea041a056c10119e602b47a58cfb05f2340417a90ec9e9702b4780c2f528ed385e2148d0890af0be43eacfb91a011e5e3258651209e3432389c03b2af6406c2298d07081e465a382cee90d9a562237dc15b19ed1afe3898cf2815b0404679831901da02b4211843f0872342468381d1010e55ec1ebc48f1f0102b601680ad075215dc1d3810119e60c64abd87051a121d9c65486bf0faa449c1e98cfd0df63ba41eb8f3f0d9a33ec035800704811d9e1c1954b04ad1afe01680ad074e04043ea8ee9224e1b3435f4705aaf600b405683a90aee0e9c2378489020233cc18c80ed03a210a47c08085027e33d467d8103277502b608087051dd21b343cb8ca9015a33ec1eb8cfd224e1afeabe958887af00ac1eb82a90d7d02b63cb8ca90e0a3ba436686fb1e7e0ec418c86c30ece33f405683d68f2f1c1437e877307620e0c67b8d030a72215c8258cfd07ae2064a9e47678202449cac4471f8e3e01b2361c2590d861c7e00382388e0b0ec40808cf30f2e34043b380ab016a07440e181c907ae342467b8cf519fa0e0c08181051952)) (q (ReplayFast.packedGroup 6 0x16414d825b077e1dc439787e90416340467981c31e323dac1d6807f1a0e12240a9842527b50efe05880151a16095c686881919fa0db4329957d08820e0c67b83bf0752405c1d8887b0fd610de8348cf28163005468582571a1a206467e86532afa017401285770b4e33ec14d825b01621cb439887190ee608ec0fc81fb19f2012c01883bf86d2340c68383c728b502c612b8d0d103233f400a8d0b0b4e33ec12d8653070633dc1058cf30a7202c21b6c2571a1a1104aba4257802a342c12b85770af6470a18bc07d21fe53a215cc29f1ee9095e15c884904ae341400a8d0b07761934abd843500b60e0c67b94eb0eda1dcc3ac838d07220d9424684911a0e342467987410876170437342b984ae341400a8d0b059233f407383bb0c9a55ec21a8615070633dc2d78fd129d61db43ac838d07220d942468fe71a0d095e00a8d0b04ae10e468382b919fa0c5c1ce8ecf1a06106c8958cd129b20f1c5dd431784ae0054685864d070633dc21f8d090a6e0c5c29e8c7a862f095c1c18cf7087e342429b86b717190ae612b84391a0e021c1c18cf7087e34240e38537002a342c326957b0846185415d829f0cbe0ae440d912b0d810ae605f80c5002a342c12d826119f633e48af839d1fdd095e00a8d0b00ba009412b92df19fa096c1308cfb19f2012c100803106da51e212bc25719f60ae467e80e71fa10ae612b8cfb04120e0c67b8f011a02071421580151a16193c15d86150cbe207440d8f3684af005468585c1070633dc15c8d09038e0c5c68092df19fa55f432782570fd10c5e21b80151a160e0c67b908719fa0aacab142b9870633dc15c81c50382340418b8cf48573005468585c1070633dc96f8cfd2afa193c12b87e91a0210ac2ef425780b20174012872d0e561c64857823b236a341c0fc8cf906d2012c018420b870633dc01287e91a0233fc0b98f8483c30a6c21383bb0afa54ec3b687590e324142058c0b1070633dc0e1829b00b2005468586532afa01741e88fb71a121d9c43d81e1085610946868d071db64114680947d0ee1078614d80591f4d02c61c18cf703860a6c02c957d002a342c04380b10022341c1b4843907a20574a9d876d27b61c642449023047500560f08cf3002a34341058d0507b2164c9008f6b005e214c68390f71a120ae467d420b84ae33f4a46957b070633dc0f08cf3027f109c0e1815d0772124409f80132769005612b8cfd291a55ec1c18cf703c233cc0e180570856194400a8d0502ba53ac24893da827f05741dc8712802b10ac12b8cfd291a55ec1c18cf703c233cc0e183d919fe082c67d83bf010e02146838cf51dc63dac2448577027e00548f38d00877f0f640f08cf3077e1d9c68443bfaaf610ac0f08cf300ae095c67e948d070633dc0e186e70f3233fc1058cfb07b2194429b86c1081e0efc6838ee3203e12ba1dfc25719fa078467983830dba33da105c3d90b36559487f820b04120db41d693490499095e1df82571a190efe1c18cf710321be4682861b1a0d095e68180e7070633dc1df807d2b0a1d0c0118539078a1c8468282572aca14f43e24721878a1224215957b070633dc0f08cf303860e1c30d83610b1a1c8425443bf9a060e0c67b83d91a0a0efc30d8d092916341a3a1cd0301ce078467995850e8612442478d0504ae34223a1c3c5070633dc29c842b2af6078467981c3179e14f43b38d050c360d842c687219a0e10ec2e041e18e860e0c67b81e1038e34242508d050c36545468341e183c233f407387210f2e342421d954e8e430e0c67b8d070c361c8468247978a0a078467e8d0307061c7c37c8d0d0f2e0f6492483690a7a55941e287c5934a1f1467d479788521414681871f2af61d0c244838319ee34141d9836107161d6c3ac87810eda147422b83bf0c3a188c724853d10b91be621e86f88e870094a83814a8e8333dc0e381c12a263422390cd07070633dc0f08cfd01ce3b1a0f0c02503c2341467f83d902e6560c8d9900700fe02fc24e830100463aa20f0c1e11a051c7e1c1853919ed07861b083b3070633dc213948d2af614e467f805b070633dc01281730296401c7c2848905ea34041c5875b0eb21c3c3a18f7503c2426404281a32ab51c4e0e184910b191b0e21383b3202918be1c18cf7084e10f42218d071a12186c1dc85372a76342a251cd0519f618bc67c84a319263432317c29b00b655ec21191f51a1a10f42218d071a12021c1b283b90c5e3dd43ac848d071518be01281c703a233dc6798383091a32a4a1d875d0ebe3cfc368806f0e3e054c83644a38576422ca9c406d80da1b443b99082892f0824abb444f82b63eb2218d22d01d233dc1c7ccff06330bd4184830319e6429c680430b861633cc1848eac86171b1c18c8d010de602fc0e78ead05ea0c2c17f813d09121244a97431986063ab2128c02509121244679831502a108b612c829b2afa0094365871900de1b0c0a9906d224d089e36887730d8e1bcc1e98259053655f401280631ed61ecc2448d03209647ec67b8d09094233cc89381fd1a021e5c1588227027247f48864227816a07243898cf483fb33cc0e78fc68267152c2b94101879a340a05cc577071d02b614b8abe80cf071c8a74025815a34142138025045a33da012c43104a202e4686822703fa3424abd849700ce33ec0568d05020233cc02b8319004a) (q (ReplayFast.packedGroup 6 0x9c12c8f55004a03ac213838b003208e417a814919fd02c600a8ca919fa018c67d82590161018e01280632a6a401a031c061004e02f40a280631a0a127425291a080c701840a2815319fa009c06480bd002a32a403186c7290e54c2031c061028a054c67e8489004e032405e801519521d5467f950d246233e4a4380b90615018601281512aaa018c67e80611a0a00940a8814b02a6009c06480bf002a32a412c80eb077a07b403786c70a5a543a031c02700c23414012815102964ef40a980151952018c67d80bb0aee160c2be8d0d1a161964aaf921f1a0d02ee01380c9002a542c6544063804a54d40a84061804a05440a593bd05ea009c06480bf002a32a41e980631a1a018467e80e919ee061418c8305061a0c0467d8d0126ae0a840e285770b261c1c685406d897a13245af406380c6018467e4063802a32a41e980250296054c0a88027019202fc05d80e919ee061429c830d060255849ab90730d8e3ecc018803300d5018600a80250296009c15d955901d5009e1058d05055a009c21f80c11a11009e1058d05055a009c67981cf29323402013c2b7047a082c6828063004e018467d829b002a32a412c802502a20bd415486c71eaa08e411f80070aee1ecc0638d071a060acc0368d0c85530054654802700c233ec12c82a8856f082c6828063056e444c68042b7855a082c68281cf03a610da156c23d04163414031802700c233ec14d801519520964abe8d0300760f2413286e10d9e021c3978d070872031c15990fd1a190aa6681826580760f24aa44257838633da11ec4291a12009c0308cfb053655f400a8ca904b208f40fe8d0104163414031842b1db6343211ec20b1a0a009412b823d0295095e1058d05004a4ef40a8823d8942385a105c387004e018467d829b002a32a412c957d2a3e128c1de84271a1a1af42bb857d1a160acc063805f19e6082c3fc80550f363dd43708ef50d8e1c64003806f026a08e2105c1cf1a0207446848657209d018615780608183030467f406180c2082c063915f002a32a468583d5004e194c13282bb047a34142d3839d0cbe26a211ec5770846005465483d5004e194cabe82c91a1a110c21e8d091a0e3efc3ac875f0eda1b44a9d87eb293614c48ff8cf68417009c00a8ca9092e3414213915f0aee16542cc858f1a1a0a7c328820b047a097c67c8cff0f863e9491883090c5a18ac68082ff19e617fc354867b039e34246768d07087613cc7dd423d802a32a4058d54d0161082e00a8ca90d8e1d54a9941e18b364582060d54303a233ca013c02719f902c61de954880db0f24a79901b06c6552430b86c70e920fb2013c0271a160a9c32e4027804e15dc8e180270af615f46868d05055a3ff2013c0151952009c0308cfb04ba01b4058805f19e6030400a8ca904161fea058c0631a0a00545ee8ca880db009c03680c106b501b600a8ca900c233ec12e805f2af6340415081fc804f005465480b1004e097413181e119f633e467f8fd105521f447d284232af6340c1e7806d1a0a20240a9844f056d01b66818d011a1a10fc21c839d1a12106ca798bc0804f02c46868027047a33ea013c257016234347e8802700da341215bc64119ed01b600a8ca90786340c361803b0ebe1b44aa440278846009421f83a11a1201b40198ee5048a009a036c01519520f54326957b00d9095e12b91c284c33cac12542578162343411ecfd70546005465484232af608f4682843f08723424683864d07aa54643a381cd03a633d46808337227a07ec67c423d87861af2058c2ad0162031a0f0c015195209741318cfb135a33e2058c015195210f468384411a0a3efc3af86d10eba3cfc3ac80870886342421183d52af60ab40588cfb03c23ebc0358cf302a6082e32086fa83c30054aa68ca881630054654914d047a416c680401580ba095c686836d03c2005467e82ad041618dc063401583c20db42bb80b11a0a095c68680151a16017421383bb077e0adc063843d0c5e341c3b683651fbd07861b685770162341412b8d0d002a342c1c18cf700ba009405e80e719fa109c1dd81e119f60b2c1308cf919fe012c918820105fe55c4018930b06be0dbc681838d1a0e1d6431342cb86da095c68681e119f616942cf80151a16039c67e8653016234141dd84270aee0e0c67b82cb19e61c7ca9d876d0ee21d6439783910fd21224aab8d008597005468580e719fa02c468283bb084e0db42bb82cb2a761db43ac86c31a050b2e1b682571a1a078467d859f01ce33f406480bf0aee02c468280151a160e0c67b85310a6e3424165829d1a0251dc7c4830f230614b2165c1c30776109c02d82cb0eaa1e6c009838c8597194c39582ca83c302c4682801503c2342a1b6c0b11a0a0054685916119f60db40f0c0bd017e039c3058cfd0e3e07821b6c0b11a0a0054685916119f615f412b8d0d070633dc02e836d077e33f415686f9018e341c21383bb08860d94684838d1d921faa1dfccfb01620054685805d04b60efc25180c6877f095c1f8436d802a342c325820b0ca633f2105c25727263432058c2571a1a02c41058cfb04124ee2105c0151a16095c686881919fa0db4329820b19f209841c18cf7077e1dc439787e91a021db438c829b03f6442411c420b8162005468582571a1a206467e836d0ca602f4abe8441070633dc025915719f6) (ReplayFast.packedGroup 6 0x31548f984cb184508b6170831e8417082c47688d50966237a113c2271a9a059465c422782be056465a420b84164acc467420b899220920fec5572691030672394fc8177118497d40b181622cba05cc4030c2502c619e8a9e815f0f9c9d940ad8b9e271a033c6770cde0c72030c42903a61e6a013c0f72889009606c82b8802b36240d38d128023036c832400787ee4252002c00505ea019ca3b8cfa800b0054003802701d60014680806719f600440308cf3002a32a40038cf702b6009c0648025041202b467a8fc3006600e467c828f04450016013806719f600440308cf3002a32a40038cf702b6001405b80b301920a94a188d0d00d21b1ca8d8ad0815b45145e58abe80cf33fc0308cf3002a32a40038cf702b6009c064806719f200e400282a11a02004401280ad05ea3f0c67a81bf228902b60be832880cf00141508d01053633f41518d0d004e00440308cf3002a32a40038cf702b6032405e913d051e0cdc1698cf50cb2342c1ad83d505ea01bc7a48f668023001401380bf017a0054654801119f60a6c151860b04aa33f46868d0b19f21964031c28f05a500460038cf7000a005465480111a020a7467e838f28ed004600280b700c5001e002802701d233f414e8d01053e343414d8cfb016e005465480071a0a0044363825124c1004601380e919fa001c6828005053a340414d8cfb2aa621fa003c005053a340414f8d0d053633eca968eb8800b018401380c9002a32a40028067000e10ac0088d0d19f607f43ea4007815a33f400a8ca904b233ec0568cfd000a005465480071e1102b60338005084e341405a806119e6009c06480bf017a005465480e9085633dc686801102b633ec7dc8d011956182c68585930cb23b12033c005084e341405a806119e6009c06480bf017a005465482f5002233ec21584251a1a341c1b4806701d233dc0ad871d0c16342c2c983af1a061224ab5908e80cf001417a801119f602d40308cf3004e032400a8ca919fa0964893871c8023109c682842b0bba3432003c201004e02f4ab7824a800b00440038cfb000a018ea96806119e6009c06480bd002a32a41278f3119f2097c1318cfd1a1603a42cd8cf71a0a44e43e94005800e33ec008800502a633fc1818328800b0184679800504ae001405886c70eaa018467981c919ea00440038cfb00c6019c057830f0172341405d8209015902ee01380bd0402340c1ae86c28173009c0308cf303a234240e48cf522c242849dd40af800a018467981c919ea42cc00840058022001c67d806300c233cc01380c9002a32a402a8f5f000a00e47b28cf905ea08b2031c06119e6009c06480bd002a32a404280af0006003c67a8069066e1b1c3799025026d001e03080151952449c031801100c233cc01380bd0172001c0e48cf5066e0d62058c027019200547cd8ca8800f02c467e806300c233cc01380c9017e005465480550f363dd47af91bd0d8e1c64003848900de08ec1d883890aee0eb468240b980c233cc01380c9002a32a404280af19ea479c38e40b180c600440308cf3004e032400a8ca901d233dc0e1871d05ea019c042952680cf0184679802701d233dc0e180c9002a32a402a879b0d8e02c2031c01100c233cc01380c9002a32a402a825919fa03a467b815b038602e40308cf3004e03a467b81c3002a32a40ad80852a52019a008c06119e6009c06480151952015468081cf002233f40748cf702b6030467d82f90175004603180151952004412f8259044e33e41008cfa8023009c0648015195201540308cf31a02073c008879b0d8e082c681422d8402009c0fcc0bd049100460318d0100c233cc01380bd002207e467c82031a06089c10586c71eaa08b49188cfa845b0be411c4227804e02f400a8ca904b2092467d420b802a099465441f980c601846798d01002a32a412f80c119f60be440740c1a8ee018e17a806119e634040e7802701920054654805500c602ee03380b98f361b1cac44067804e018467980c9002a32a40078705026d018e35f8061804e0054654806301d233dc0b380c119f60054654806104aa33e412e8d0b004e018c0748cf701920a3c68182d3211e192c32c86d11a1a1dcc215920a80c3030467d806100ce051417a80bb1eaa009c03180e919ee032400a8ca900aa02e43fe86cb06aa34040e294a1054221a42bb879b1a1a4694212860f1a0d040629b851c818354d4033c06300c2009c00a8ca900ce33ec21886990181019e013806301d233dc03081011a0a128468481c7085214e400a8ca907a6175c05d80c900aa019c105839f134a2bbc42e81f88417274457f884903f308c43cd4067804e018c0748cf700c2040468285390942175c68480bb0912032400a8ca900aa15dca1e8d0700ce08cc11b8980820302ec3aa806300c2122400a8ca9077a109c8aa943b0722343468385770afa52ac68540c181761d54013806300c2122405e8015195210c43e8857719f246847cb849d03f23414a8b912081771b1c013806301d233dc06480151952059cac440b9804e018c0748cf70192005465480b187a6059c0374063802a32a40808061016234142508d09002a32a467e806319f6096401380c9045a1db4214853308a2115ca9d912b0ca2340c6858d071a1a09942c982268163018424480b10d8e1d541dc8cfd00c633ec14d80151952)))) (q (q (ReplayFast.packedGroup 6 0x12c684807d017a455c156820103f233f42c7869b0aee03245db918f1a3636e41dc8fa5061e05fc6378e1706be37241e18d052126370a748c04b1a1201f405e91570b1e08040fc869b017e2edc156805d062605141148d190cf61794724c52f1d5e14f444a4e4785ea124409e86fd0ebe0ee41c84e2f83a21254aa288688b1b4ed4009858c9c2f19ec1b78c6e89e713cc21d93d49bbb3a5c20b8d469a57382c20b8d2a9bab184c9314dc59a320c326dec42b00ae02140e480f318c23d9406d8df0886b10d41c84d099a1245826d5c69d095a333c33c82308163123c29980b09b37109420984511b2f3e640464231a692502a105c23104151e5e04287969b1b123c2488e9093db266c30e861713d934266848d0a9b1721ec2414d09a2c2012c6844d4d891a36aa696c5391b19340668080d101b6343a680cd0508a21db43b787590e1e0e346808dbb1a2e424c6e24d198cf634362398d0c9a273fcc236928a9a1b11c40184d0b8402551a4d2c675134934261008f569a0f12a4235852a878745b41e184171a31341636b86db0eb21dcc1c684510a72364a681d3790ed504de0e1815d026d34066f88ddd1a6a14e43914cff896e13244e34cfd8402484c1144cfb96f612dc5b54cf9931e12dc4c84cf797364dfc5d74cf58856194422b4cf382d633b607a814a99cb012c1144cc382e60c24a394cb58be2418251bca370c5d32be90d857291fb23f452a4cab9956365c0e08d8a995707240e18dd4995317c46a94c7f940631fa651c43d284932760cc8c9988e6041a18bc3d92aca166c0178317017a092a64bc821214a41da649c0851f993216247872098f70cd46614c7781964902626cc4d18ed2f4e284850717a52a5e54b8ed883f307e403e4c6f80ba0124a5a4c6388d612aa44cce8b289238fa43ac10b10ea044444c4c6188564a9260ecca1194e16e464b4c0986ae0b9c99949859dd61c82034c03701a60584034465d93022614264897c858b19741624c0790523f64a1d49b18bde26c25eec48d091e36d25edc6730cee16b25e6c46902492f0e9e8847e97830b947fb4bbb8d0e14243574aa1828a05fc550802b08de03e47f993ce976f03947f74b09865605fa568c10921a92ace0d380049563057465749b1936215b2550c14502fe5174024812c953f2a7c2e785d9167d2a7e6048994952f4f246674a378c7a42524d8d0c3135b08842ba49a9aa7e1bf24d3d3b70d3a3d6486d49a5820e48124d1c0cd011926867599142923f19dc300491b9c9a19447364911860212b2485cb670c4a2da247ec345123d23b60a18cce91d30cbc30048e38ce612b246fd4ff173d235633986792b01234607f8150919f19dc339867922ba498c82385ac919b23345268341121523361a2833d12351a4657e8691161122f62878b9490ff241c637487b82320484018472383821c8a1d0c03b074121a62199540827f036c09f485d838653c242bc0db29d5214e344923c90930354a4d484788563f923a3c02b0e8d20a62168846904b1044766426387aa098a410c427236d207614888289037039c9274819850e5402407c16b1df51ff606594808ff705ac80447f9806a52723f4c16f28d51f9e21e94328fab0564a2147d3891a5102315c69f0c550c2e0da830a8fa306bc18647c580ba505a3e1c46b15651e5e21993c68ee30b949e047678d264a1a3a3c01f278518ae33f8c60898718ac261474385c6318a1f9c5ff07e51d065e68bdb0a162f52398c613088248e2397d1a323b24772396c0e123e11cae0288f1e8e470334a6b47218392524a0fec42f082214dc90193770fdd017e02f820301ea014401882b11e1642ec199900903fa052a131c03904c6552238fc4f71dc11c76159860f21751c5e0ae87168e2719c491147078c6e0e742f1470587720f141e98ce4859319bc33b82c88df7048c08d92048dc73ec414b424185460902370c2e10cf5075e0eb8ee68dbb18745508c3c8d9f07a40dc46c195520cea35fd1290d411af62f58ed68cbb197464e86251945197630c861d19310b166508ca70c2e3292067c2530516033c162465982f60202320c54b21c24fc2317c6130c5b0acc323462b8c561304466462b8c5613142688bc28c5722ec25b88bc8c4f2084471461ba156486a305c5c326d1180618f8321056a09820adcde91b3a056c66645df87d2462430045dd88f609722ebc46b219d17061c384ac8b4b01041bf947b0115167e6af8de71a5a366c71784130fb10fc61e383f08b33109c3e9451d83860772251c1632075125e0b1902a889f3c8c8bc8147226110de37188fc878745b46de43bf877e0f0c4d84431a0e60e9a1f8c4170abe2eea1e7ca6b06fa29b21e1c9a3077e0ddc4d343bf9342268a1dec4330a6a12341c594c709b50eee25783dc875b0d2c5a443a1879a50e47c18f72871f058c81d8f4520550e0e078910a86db10bc88f435d837601340dc435580a2013c0de43198a4614f2186c0f703390c2e07082cb809a028a164d07307550ae65db8a37180d0ade4838c84855b012c03f42a9aafe3bf212ec79f0e6645fc2b14257a94e12bc8df425586fa1582128c72322d508fe028804b030108f69db93ba84770e7c8e3423983da14f2086c02d00460492085c10b021a043c488410b928a042c54b4231a3e608c426884d7183908de47488d0846710ec0634231a3e6) (q (ReplayFast.packedGroup 6 0xac13981a091ab03a493648cf848a4e0242fd3bf0295215e1518c7690730d841bf481b8cf2238a0f2c2350b862aba0efc1e50156077a3ecc3250cf212b22e6c0f30b9917ce213838a8b9b138c0c645c99b1a36da2d4c09f052d167e2cf8e248b4f389470a859f8b0638aa2c7c5410b7215821f8c5f310710f5e481890d13f50f2e33d8339291d0efe33b86730cf216c458194dc862b184c159948e861f0ac446a423d847a2c842258b22847b111c2268b24845b17c487742018a9e08042b74137a67628e425b8a2e80bb08f402e81368317012403e405d8b4e0c5c32f805d01ce0e947e74137847a1adc1d380bf047a01f421f80c5026e08b438a8137047a0e9c06280bf087e0c5c11685a70cbe01f40248033003e463c40d80b102a6062a168c96312e1062e2d38ee30836091432f83a7087e02fc06294a719a213fc0fa93e327e646ec19882e1062a4eec23a847705a236541879269077e03c408991d903150c3e1df8939061e34f21dfc9df156653d2187c94f1296143c4ab42d1883634746f08dd707e2378a116c5a7062e197c03e8049003e206c3598245231e02c477194a70b5208b40ce90c1112908b632f81bf05a205bc9f98337045908f6a389477048e0bd48c781370b4e02c418b8cd100ba08f418a83bf01ca3ddc76b821d018e108c21f8e8b1cae34fc6b98daf061e3a1c14f808301de07441eb43c392c213044ae43bfa8ee09142d085a918de51dc11e8315026e05fa187c0d101ba34c211ed18f016208f418783a7017e01f402481bf052e254218fd18f01620a5a187c23d0b52168409b9477048a0514637817e85ff34fc0d58dfa847b51dc123805d01ca08f41d280c6847b0c5c09b947702de16a418f82e10b4e3b8c84a88ce826f04dca3b41f9867a282209bc2ff03f200840198327048e0bd47ae918f02e605ec0bc81bf026e254210ec21d0b9a48345f385d913b9087611e8bf1043a27ba11ec5c9241a172c4d54137a31e06fc24386790b42169c058831719a20a1c14b94710c961adc21083910c2650748428a7b156e0f0c11e8429061e167c1df80051afa356c06d8417026d0efe1e583bf08f6086461343cb9a8a382484f8dc0861f0c3c1e88bc4861f0c3c6bb86a91afd0c3e1e587d8847b0c3c2c783cb047a1f66a798bb88b1f372c7078d49213e361a1e1cd590a660c3c1e184558a72383a1e1cef9047a53ca1c8c43919923b8a187cd431b7e381c84f8d7a85ff51dc17f93ba847b0f2c1df847b178e173c5e441f980ba01f405f83a7061e00ac237823d03f10c3e02e8209006102c602582011a1201f405e915701620c5caa341379b2e1152058cd09009601f405880bd22ae165468540b18402012c68481f900fa02f48ab869b0aee0ab40a980c9017e3b3c5db918f00ba33f42c780b11d2236ac09b805b0772109c1c883c30fb236846c88d150ca2020c42b93850ed236fcaae852f1b660c3c68c47d987721b0c66187591a22343c3b6853919e90f0e68d8cc31b850e4621383b905ea04fc2488e2f07221d643b687d908a20f0c69547d98a6214b46948cc322910f0e67a84511bde105c69041378096342403e80bd22ae08040fc8cfd1d22463c76780b105ea03245db83c31a2e349c6a38d351a82015c0e1853908560f1467a876d0ed21bdc3cd800f026d0f0e0258d0900fa02f48ab82ad040207e467e8e911d9e02c45db87d91b760f1420b8d931b8e0f0c0418539177a1944630885f0d6e21625dec1531b4639740b5841720aa359a1e1c7d90096342410081f91d9e01f405e915719fa08a42f292eb078607145de86511b46444472d43c38096342403e80bd22ae017410081f919fa163c34d80bf176e364c18983c2977b1f64684918f038a2ef46dd91111d192ef61e2841708422ef23ecc0830096342410081f9055a3b3c03e80bd22ae1a6c02e8cfd0b1e02c40a982f501922edc02b81310fb238346f88e05085619441e284170082114c7de8dbd0ed6073c6e986d51bfe022c7d2830f034637140bf47d9809634248c7820103f20ab403e80b102a60bd406487d91a0236040bc8e7e9a0334248c7804b00fa032410081f905ea0ab40a980b11d9e1f6429c81c300ae020c215879b0da61da46808d791ace0f1467a4d019a120ab40bc8f87050e41dc73747d98386020c07787d91eca10ac6ee4cc38d8602dc3ab855d0daa3fd41439076816f105c02083b306c21b0ca6083808163342476780b7009601f405e915700ba08040fc8cfd0b1e1a6c05f8bb71a0a04c46d58ff90bca330c9318dd51a020f0c9db84030a5e14f405882a5053e396a058c0b11d4134160258d0900fa02f48ab820103f233f46ab8d09016e012c03e80bd22ae017410081f919fa163c34d80bf176e330c6ea8d0107860c4c6e382a51b693406100804b1a1207e403e80bd22ae1a6c5db82ad22223e941878e1702fd330e05f82e10787346433d82311c9102de7c3804b1a1201f405e9157055a08040fc8577078602dc05981531c8d0f0e661829f054a012c684807d017a455c156820103f233f414380b70b1e1a6c2bb81531d9e2edc8c78d051b3e34b47d2830f077205fc6378e1706be37541e183371a01341614f82a50166342415681531d9e2edc8c7911102d634cc6f690531ac9330e6848ecf1a0a369c6618e589a0b0a1c05b829d1a0a44446618e6c9a0b) (ReplayFast.packedGroup 6 0x2d9c26888ae91eb2bfc2648af890f30ba464e43d787ae171462788f5068623da1ebc3d710f127164ec84c91389273e76c90e0937b281c34f89bd139d293e1eb8db50b8a21e24e7d317139d282e00e881892b70cfc58a43d78d6e0f5c00e92eb12b527ee5058a4f067e27ea40cd4f7103227d24add4f7103236d42e789fa920b014401843d7a5d60f5a11dc69904750f5e48283d70b9e256a482c34307ae0d1c96e487990f22412591c01d164535f643d90d48ba736842e940c38a0a030a67fc96d068a23e2627c34712b5282e19e8343141530be69385ac9657013c02881be8bb333f40df45d38bb2174c6174a51806234449a449d1989e2742506c46f1b79176661785d91335243e83e92db1af924164fe833f068e294400e890e90f30d0c19e8345141a0074482459d90f22cac2ce8c4e8ae344742b84b2b90f227445958879185e174c4cd49d193a2266a63ec0c5075d27462df8996937f26fc4e84c4f8baa17145d14c3b99fe36da2ced3110b3930be4c585d51689309e123864490f31adc43c4c218a964dea5ffc4c9096e2ffa4ddc5b711d334442b648799b4216742db88e9137621e487093e50cea19bc6c08484981b171460649d998fa17144ec49bb9b221672474cc2f1b42167434f8c2110f2438433a866f11d2369c24248e98b6e4f844744879984230bc11bc2370b8a309c4dd84d710f1309e2649360984316746948c2f1b4226e46138c20937330ec4dc84bd137530ee26484b7189e17144e34c218b3a36846c885b727c21a746104c29a02e0f7a613c5b707360f6a610c5b707ca01dc0588bc9184d26ee61485c5137526e661085c51371271661d85c513892cae8b7859c96532ca425e8b2a80db01b45b984b716c524fe96c893e9b7b1a74a074da781ea04940288d909b431a7c9f84d298b6e4f942b686750a9e34a26c8c5b70ae931c6156857498d306045db817e952f153454b4c4d817e07d2617d2eb0b392f6e788937a93e30b848b08f048b3b16745ed89f09393273c25e89c897b716742dd85cf132d272e98b84bd139526f626489bd185d281e2dd85cf262e26fe26489be93e32e5c2e28994886f10dc1a08347140d26f62e289bc939f27c44e749c99392171462c4a9f989a31a24e5c69f0b76272a4f8c5c518e121f611b85c50b76541443e45a188ca19ea2ceccf7153e16746c889f10b6e197c5ed85a107b52f6e2db8bdb0cbe362cab183e497b71a6c2db82470aa616b24f8c6370c7216dc063807707c91686122824707320e742d0887b178e27c4ab18db9044a014a2ceca9f0b6e0f6c67b869b153e364434f900517b618dc31c8da1065e0e64a77859d1b7a40cc82e8da7064136f617091849b432a7c6c8900517b636f4a778da09b7b1a7c54f8d91065e1a6c2db831d245e489c1cc8da79b0e367a5edc69f153e3644802832f0d3616dc5ed8da70d3e16dc54f8d91200a0cbc5ed8245073216846d98db897b71a6c2db85ad17b619d4190814b01ea120a6dccb251a3536ce1f28049090d35de6bb84869b2333dc54f8d911b661adc0564c27863a05cc19240ad815a36dc2e78c1f983e309a6dbc9b9097a26ea6dad4f712d902b68f484b7099202b26d9c5b7073e051466793ff048a344c6d5c07507c1369e2d585a107b5368e1a980c69b23368c6c8869f0415368e54f839f1b4316dc1ed4d9f923225b42e78a5e9b2f11fc233887b090d154e2aa85529b2b19d437dc6fb0901154e33a85531a51364e233847e9b231adc67b4d8d8cea12749ff4d8b8c6e0e742d748e19b16315c26b88e09b1712f494d4d65823a325a67bcd650b8e1a7c67b4d878cf2431464b48dd91ba314c26288ea91bb135c25e88dc9b03046c3954d7f828e34aa6bec51f25e51b0636083249af70b94a044d778246330a6b3c24527fd32660ca8c989acb2e6c2ea89949ab70d1452f4d5781ea0c823b8c77127a534862368d209a930df45ef4d4782aa4c626a2c27714c5350e28f8c62979f1d04284850f179d350604f81ba9a7b1864a27463d8c7618f406343ad95ae0eb45854b039606425269dc79d0f6a3c4a69cc0bd03e934d669a8413082234e269ace71082e34ea699c0e305ad0fc61f891aa9a5b0fc491d4d2b87e236aa68cc3f11a3134361f88d0c934b0fc44d2423187e208c2694c3f11b15344e1f88d128e570fc4395487b87e221ea4d8c3f11361269e1f889a698130fc4604473187e21cc237dc3f10df508ce1f882329a4f0fc49024d2187e24db2227c3f1089d34761f894d29a370fc49d74d1587e25342688c3f12185343e1f8928498a30fc46284d0b87e2504a684c3f1278934161f893f89a030fc49fb4cfd87e24e8a661c3f11e2d325e1f893b698ef0fc49cd42e787e20b9a5f8c3f1264d2fa61f88fd697cf0fc48a04bc987e2444a5e3c3f11fa52f161f890ac977f0fc485f4bbd87e23b6a063c3f1018d00c61f88030964b0fc47574b23923a0d1c5074b21923a0d145294b039dc616d2559c66704a920d610c85bd10692abe2a89410945f2c2c19f8a0e94133a7474c84e71bc927be2218ffe93bf2f245df8be893bb0fc46869453006126ae33d897187e2402a4b0c3f1219609cc686495d860651da4abc3f118a253924a7c125025203ec23f490d866e067a481c495192d238e1f8809f0b520b3416781bd018e4ecc1fb843b07ea238c49393f291c7))) (q (ReplayFast.packedGroup 6 0xf724dfc9c1113602b410586850d421f7c2a18685137e33e24e0c897113627024e4c543262619b24e0c0ad090e254434281210416372c6c78d5b08fd23e647c892f0c1624aa4dfc2dd068a1f5c933845d1245234e4b6860b14c1226e44d88970d0a02b435087df0e66234c4df81e90d3e2704084811d022e12dc6888a59258e084c2b949bfa5ea1a1435087e50f5e1a7c9c892f503d2270408e8117137e2b12469c897015a4bd446986850d421f7c3dc879f139212dc2a1917d06fa2d34303887291a702b444b92f516ca1a1435087df0f3e45ac4698a569137226c036495b92b628624dfcd11136215b45b5898f0bce182c5b3489ba5ea225e44b88b1112e13445b49005098a2de444bc9bf112e226a4dfc4d1098a225c56e900515b5225e44b89be9153404c1ee489789a222a444b8ac4915322a44dfc8971b8d23de1a18a589153131444b900510e729641a18a1490e321cc25e8870912f23dc4548dbc9127224c2648896915323dc44f88f7111e0b7434280ad0d3e26fc4528ac7145a1324455937d115222dc22f8f931d3e1f7c45787d70a8618e445649bf91ee223c16e8685015a374435b88b30d421f943ee87af1d66374c42a88a321d622dc45493150a1e11244df88a09ba7372c4564dd1915612f480288a6937f40144df89909b1f0b746c748f789ae134434280ad0d3e374c6e88a57158e28b45b186a10fca1ebc9508b650c721adc47b860b16d537466e984d709b2131434280ad1ba21a843f287af1baa1adc4df9005167526fe802916f137e182c5bb4dd5a00a2dca6e8c685015a37426e9c4d1131e131480289909ba3374416e900514b137466e5900516e9372e35087df0a864c4c3eb4aff95fe29126e4d2a7148926fe80289be9b8f22041a1888e9b8b0b0450a4dc192ee23542d446398bce18e26dfd2d1052d36f64368345111d36de091811b1a2136d611a8a609b4f09646f54da184b239326cfc34525c528f651e94e1042e27d267cca59096e295a469c21919f121d65a583e916c1042e43a810b11a5364617b8a609b1f0b7c5244d4781b6351a6c5ca591b030d144914d5b84e62c92505ca0b12a12a5e2a48a9699eb037467a46918d061a4236ec6870db904062148100989f036c6274c2b81b630aa2ccc0d30b3134a62f393069a0717bc2ba423b8bce08ea467c555119d1d1e0168746861f0ccc1874cf786222342067c29b019d327e02a8f5e98c30a7c63047c38cea1f0a36ec5cb0db90e0e0b28382993b0364aae4011838e0042080c1c70201313e21390589857071ca574c2982ca442a60fc5c521712bfe1a18a048c0f181c9d94af99a7a4b0249fce75076639f249ec93f099212f449e4ac7958e134426688a0958f229426c8b38949f1364527492194260d1c490437387460dca55dcf931a7a1f92527c4c1114d292e1d185b493ef2de44e8c4b716d1174e0f489c0867f4d644b640ad815a2744527916f0ba507e60fc89f7067e292a0fcc34303f12a7e7928a60949f02b467b4a07a5a629924e7cb1713970cf452f49c996ea12dc5b249c5803a27ea4e0cb0921ce06e22ddcc950b76327a4dfc8b3098a2dea4dec19527dd05360a6945f08d212024dccc330b9e2702494d39f0cf5240e235851f094d1c1e26490dc8cb71864646464994c20d144954639873e31ac2a4925104750f5e0c280f50305082e6ad8928815b082c1eb85b7015a174c31c89b11a5215d400f86491e9e0f92324d3e50cbe46948028f53185118e610580ad0d6e40144e589c8852b37e46918df51bee240c6c7420b815a174c8b7820b0b3a0f5c2e982950c9218dc31c8a070cb519262db86490cbd0a5614a85d322de367a324cabb178d082e1058fb0852b0f5c05685d304e63144105c5b71b6502b6056820b10aa0f5a11bcac7153d02b610581a307ae0a1c32585d30762167434f85b7065602b438389b118d6007c016874708162714062842306b6341435b89bd046e0a543248e671a6e104c0688d0308a508de2db856f0cea19bc11b89b902863cf24dec3d70b6e02b4383820b0ba626c4016859d138a03141ad86b718d6007c682824d0d3e0cac32f89bd088226fc57c94a2938b0f5c10580ad0e0e174c4d8802d0e8e0f5c2e986b7136214ac11b89cf137126f62ce83570b8a527c71a825b1c991c1e52780ad87ae174c0568707178e174c1eb89b10b6e31ac383859d041626f44e24a078126031a4dec02d003e341481b8a3e815b174c35b80ac8c93281c96542f7867a2c62105c2f7017e02f41eb85d30b6e0b3c32f86490d6e167434f832b015a31ac124823b1876082c03b8cca815b16dc99580ac85ef0f5c2e982f715fe1adc11b89bd137226c4870839b11d92bfe2ce82f70b6e174c55dd4771b1528fe13780c6940f1674a4f85c5130d0bde35b82f700d9271655d86390cbd197649384fe85ef174c50386b705ee45bc11b42f78ba60f5c50389b10286167434f82f705d207d499980f716110bde2db859d0ba60f5c50389b122de1a7c195814318d60934448835703ea2bfc71a865d138a36a417b856d0a7e3b642828c2b1cc64f7423c8a3e95ff167457cd49f0b8a261c4e249cf8286273a503c5d30b3a281c527c6b71379281e1cf85b7018e18e4a3b85ae91eb47a460f43d78d6e0f5c9c18a4e8cbb167434f88f50b8a19724ecc45f1ba10f5e35b83d691ef) (q (ReplayFast.packedGroup 6 0x3a5630a942690e320ac1a288709d1b4b040998def1d193a46197891e9d1b396c7c94e67a7ae0c9272ed16127ae019a72dc7df0f724b0c960841f0c91392606283589c8f09141924db78cea36dc242491f8cea247a5fac01f02462fd2419d3a5106538be0a2817e9367274c22589b29c2f15cc6db91d696530cf459449f987d2490a1d6c347068a27e21c4cc41075a0e24a4f4e0f8266030a706ce211c6a094c7264e098b2612bc86840b98c7a02e2703cff11bff2f1c32f42d785560b5a6f8d3ad037d37be2db90bd015937b69fe8e209bcb18c4a539477095e16ba68ccd111a31307660e83409bbb12841ee4dd79d622aa42554b038aa22c0a69dcd3b22d530ee5ad8bab07d22e1a609c5e90cbd2cd64db85cb182d2cce4e18c350b96310a58ec993134b13244c7498993122cd42e58b32929719dc4d2487190e2135c4a5494d929a30424a5c4c5129528e63d983da9113222426b84bd1109222644484c51471275e1278cba92ab30ec4eb89cd0966270a4a6c4b3180924c64aa8947096625321a0c93106822c724efcc1313bd21fe43f8c1692731134224893891730df4958457d8afa22e205cc971017200c26e8cb7f096e2dba597c5410b0d18be221862e9383270420c4b29965212dc2648b2e9b974c0c5ca4c8d8c6215448fc4beb97d618948b34a23991a288a636c8b518da24c26e4cad906962c32686cd0d09f931d628f89dc98730fec20c4a7788da4be2496c92d187229da622c0bd017e191a620cb7f15ba0d2c58848efa86a23bc63a492d988a24b46204d4387a20f141dc8e949a43310c30c8c4699df0da41ca862e983b486425b88cc982730746098c3499d74eac5b74c1386ee0dec6094c1d86f20dec5fe45bb8b763072646c347126131b60ec8b92979f0eac9e48a328b7716ec2df85c719192be67cf8c6c8cb7185c32d49078802422243fc37d18850ade48382b710fe141c6334ae7a0e612b256fc61925ad2b5e22f866c955f1a6469385b493ab139c67749b587a226d2258c5510962348401849d19ed6469c86849b5878a0f4c67548eb91d6111c22689b491d7275422489ae918f18c455748c39a5a16d245cc8c31172112c45f457d8afa23ac22488c691973b8c89f90d08afb111c22688ca82bf057c6ce45798af215ec2be8e7e8af338e42bc8e4091e739d420b8d3e85f339a46d682f91c791d065e7874117a62f9246dc0d303c5225e34e81451a8522467c686a08c734dcc29e460998ba131447945d389b2130446d44e58f724d149c34479a20e349c68d40c381862b9c0618aff0186372442a80c309ca225c2e984790c722b5c2668ada88f3030c56f8479112e02b444886a10fbe1ee430489d126392b7e35b847893a32b641f48ade912f174c0618adb096e2b72272c0ad0186174c44b8ae31b922bfc272867f15d9225e5718ad915da19fc6e845d3912e030c23c8dc90d3e3c6c2e944798186225c52292a715c2132456d8f1b097a2b72061c0c308f24d6a2b0c79f0eea1584469c66708f9030e06184792585226e0cb83708187215423c88d313a2225c5d68f1b16d2226c5d48685015a2be435087dd1d6613345a186391742030c61e4af988f2225c4e88f1b16d22d5c5cc837d08f21a140568a630d421f7c3cf8ab39566511a469c479112e234c4e8c47916f212f45c788970d3e174c4e8489b8d6e11e444b889b11a73c6c9648b68913711e45bc86b708f212f45c747d7a31e3332272c6a10fbe1ee467c447988f2254423c84e5112e1f5c6eb4479913613940568af9200a11e434286a10fca1ebc4698dcb24cd234e8b788d29baf1a7c27286b895f3139405684790d0a1a843f2820b15f22a3a23cc85508f133e62a1860689cb139435b8a0a92b74af452d44e58d6e33e423c885524ee1324933447988f2254444b895b08f213943ebc685015a4bbc54187d70d4135262a3862526cd139635b895a88f311e467c889b12b602b493388fd09ca082c6a48dcb899a2c826a4c6390d6e1a1435087e50f5e234a272d2670d0a02b46a4447992b633e444d8685112e02b434f847909ca4fc43508dcb0fae37565b784cd1691372e5b584cd16891f5e3ee8eb31bad182683e851f08d61f5c96d92ba89cb1a1435b86390d421f7c3ee86090f723acc52a8b5d16b22d543eb917526520b745a784e51d3d182635b87df0fba1ee475987d70c1237546e58dd781864ca26e5ca65170a372c5d14dd597122ec499a8ba68faf4df483e8a0726a6364223cccf90d0a02b46ea8b5314aa2d2c3508bdf0a860b743ef84790fad37564ad889719f202b434286b71ba22e7c5cd8dd38c32030c5e84dd19d7a53346e84cf9a00a226a4adccf912a233e444d8897003a3c6c0fc84c912b533e667c889b24ee13246c7d00524cd33e644b889b1e361a7c9468685015a374c3508cf90c721f7430484c914ba363c5c646098fbe1ee478d88750c122d9a6e9c6852a061a842a187df0f3e3744264825516a1374652b92a1131d372e2a3845f1211363e2a3890908be2e0267cc74713621ae25fcc33d16192c4e5898a5a97ef2f1ca5c80c6951b26c49f846098c122dba029c07500a526fe5fc84bd17ed1c1e3838a8d097a2a422e9c11f0ba523e6139887a9137226c4df9267096e362a469c8f9068a234c53249bf937e226c44b848708fe048433a89510ae6087c62849c18f66) (ReplayFast.packedGroup 6 0x286a558c2211a3917b62f685ef27e12a4e6e48a8a927b088410f8030926324f4498494d929a2ff2037c0d300dd279614d8253239d1f6634e87d8819f07ec06782532989193e327857b04b6279252fc1bf037603dca364a3d947a538452f8215143528c625684a908d63bca0ecc92b03b22e32497c92f03b22e424b4ca31251e2a4a430c861090d249653182191331218643080c30d3e11fc2338463023e048c1978d77048a330a140c01d0501231e9b28fdc90c31544558869b10c209ec170867b0b422c944638f0304ad231e430855115621adc95c932090c32ac4a53892510c21a6c2a888c71b0e168412b48c788fe1a6c232846318ba231a430c5510c62529c43083fb12d231747618d1b0bd22c0a68dd0c51a3531762a8827518b925a6a5383fb0aa218c44308969119e31765638db8960719c42318b029563154431894a728ee148c87584af271216d212bc5e904ae1a6c6f24237956208dc62e48579c6a33647328d3710ae39b2754c4991d51224e35993f0883b0ff444994b10cea1072780c5bd0a82162224fc49f0932081a765cbdd26ee480a670c4171d961b0a433c7df0fba1e247598866996f164c89f4cb3825235525eec42508221fba57cc6f30eaa12542198ce123c52ac611b8af891032f74440488b988a07da0acc88b156205640b18cb69563222c5588cb29df72dac1608a1297bb0b0445945c997ba17224c3c987133d3be64c88dc59b8a2dea77ac0c51f89355e3528574821b04340928c971aad3b9e9078f9c9dcb51ac0df4d778ce235da75ac59d1d6936dea678c699db611fa48fc66f123d254e6578952935b36dc2b6495398d215ca49ccc6b135a00c249bc9371272254a300c69d192e180401849a7828e3b1c4d3824a9db719d49408b249d93463c20d4ec78d3a3b1a730d34d089d0b26164856c994310e439842b98a120ae2648c61d1921280631f82c51cc1100e201862f13b917f64ed85f51c3d0876169821d0bfa387a4fec9f30b7a32824d0c19713423dfa4bacf63138125a634d8ec328a9256604b80ea8a1b25644fe421b843628044b4421b842e086c4ba42a18b7243e430e8f7d01121e743cf82a11d661f3c61e86550a1a3ce2763c2e5281916ee2dd88009aef19d433c877086f70dec53f4ab99b2635da54ccab924aa2a625ffcc1b06fa311a4dfcbff137d3b1631e85ac9d7b0fdc1084eaf828a3fcc68982450e253a4633f92ec88f30b8423c48c7a94e3b8c4634a3d8aba28f2677d2a914c530e6a60883897eb09d44ee4bcd88da00c251cca3908312b1e04c8bf4946f48ac90d44e58c321392454c6790461222623f8bcd090d148e68888550a45220e2d48f031f61148e29186b71105148e68888550a46344475e85231a2222240618f030a7a28dc802841907ee14ba291ce910a4517564b983430ba9148e444853d1a22030c6778ac71e0630e44628523073e22a42104cef818630e468880c3111207a4523881919de2a42748c0c31a223c0c61c881905ce3abc99945239112231429180c31a223a4440c4ebd890e06d42104eb9a3920cfa757c1b108413a461738e9103264cca20ec41d0c2602546964a3787fa148420e8095018e28dc33a8971032a5182748ce912052399a317c62f0c253ab61fd80309113344442a888391063ab480288889107220c756cd1110aa344497a8e989d574a4c750c4c91d3f4b3c52e4e9992f2132456249ef912619d44f749dda7322772677c193022e06e21ccc39919dd3a5e59289aa9d2b17f42fa839d07b93a4682f8a9184f600c2523c11d148d224e1fe938a91071a7c44183431126134426b8a9093df0ff443094b1032e27ba746c02f2539399e13d8d049cbb0ff48c8841d012e385e13880c693430f9c85b49438e923f82433c8671d2a45da499d0f913421e7248ac8fd122a030c64d92f6922b24cc33f8d8f0426340c0568f931d7e1f7c2a1873314c624549638a290212121c4a14d8f80a6082c47e926b12a2363c6c582771c2e12f493b4e17a58212dc93386b7151e4b0c2a186191c1e43ac4ad4e0f8a1e53e26c7d26b12a234442ce827725864b0433f8bdf06fa363a6f7c88f09ae297223ec37d08f9346e2a88d1a9a23030c681c951193709dc935488991120d0c4154a0d805a2832646c5e919191a46244869092af01344ab4ab381b64e12400d17d1002326a520c54326c528a63cf8ab292cb0864a0a45d58baa171c51445d592ca17545204a0184322802559c37d156532c61be8568880310044934239a5ea2542029ccad0d3e014c35c8d0304711f6ea0281b68c03051c30042398d3e014c3ed414181324faa029c0531c2e3a32029c1331c1e1a7c02981410ae6153c1978e5c82833a340298cb10d3e383c516869d0ae619d48b0832f1d22019c0a38353047214ec19b933680a73a340a08cb10266383c74c916100a5050640c813319623a347078def0d3e050451682e10d3a15cc33a91590326344433a869d065e3a447d083530472148c250905d00e60f7211cc53d22f20e6c5df4141828218ac3508e9725dd05060f4831913e20d246d182390a0a1fb497740538ae6153c337867700a634440a08e6680a7026408e80529d3307a474f85731a22047474c4e9f85c2064c08b81411d6e041a6cdc0d11b3532c634f86b719613a660dc81bf032602646884e978fbe1ee49ad841f153d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x32420b8041189e1db43b587590e9e1b54a1f883911ce022c6ce84771ac2068c90440258192478404588291e91004e0718e3101be333471c84271e96032405f80bd0076004c404806b0aee1b1c36886cb0e921dcc012864b0ca23904321805f8bfe20943078e3a804b1d54410848901c237a40718e31084e016c7a580c928b6115c71d85310726376404281c1193a009471a830f1c81004e06f80e31e960f7c665898a801b10ac72340019c7a14cc71e84291e96000471c80131a5e01a46f480e501d23334718803500be38ec209800d1b360af48d7405f81ca333401a80e900be10a47a580c9094a11448d7876b23921b543e382870e3901a6041805b08523d2c064806900221fea034c05f08523d2c0598ccd01ce38c414e8e3500d21db43b587590ec61b540478e3b06ca104ca1d836d07d612546ec84e329ce3672047c0c9017a183c25291d51c2a080c85d840d050e0cdc131808e80d33d2c064845108ae54ec20784130c9638fc0348e3a816710a47a580c901661db430040b3806a3d2c3658f7280bf390402f8e3101ce33340748de900b63d2c05982650fd61db43b486cb03aa1e443fe86290202054c0ad816109123c72132c4291e9603243108ce11c6d07567a587590d9610d443487fd091236740a981611e3902ce66680351bd2020c7a580110d8e3dca02fc08300b610a47a580c9053e194467a8ab30ed61da46f486d50f36018464980e503a238d46ec8ccd1b3a00d407e81d48027000471c805b1c7a3d2c07180e11c6237a40098e3b010e017c720829f0ca22aca02fce3b06ca038c71880df199a38f47a586151c6e10a401d8bdd082246bc3b6876b252a097c3a78763070234ec412401381c638c42148f4b0192004c36386d10eaa1dcc02f845119ea0d7c2078ca31c81004e0718e3108523d2c064801308a2115ca9d8cf5081e192c71f8e4100d3328c90f85912335017e7a580e31c6233d472084290192115c32580df199a1f242bb8c44802703846f480df199a016c2148f4b01921db43b4875900be00443738c930026054c0ad8dd907161224a37405f81c638c406f8ccd017e0a7c720860f00be101c1af87c90aee3fc202fc0e31c620a7c72080df01663332000ce3d0852000402f8e3b06d201a469780df01c63334718829f00e639043b68ca30d9602ce04b871d1c6e472413240699c7a10a405986d70db61b2c3b980731c6203a40738069199902ce71e800100be38ec1b480b3199a039c0728e311bd20a7c7208ca30c1e103c77e91d523c238546b094a904062412059c05f1c7610a427c8e3101d202ca27cc3691e960a7c0398e410eda328c365840f0ff20af43e340b380be38ec05984291e9603246f480690d8e1b3436887910e1e1dcc2288457081e12bc27185190a36122431187b31c82168c27c943904c7069c6ec40699bd200d47a58f7280bf10a47a588070eda1dac365874f0ec61b5402f8e3101c603a40738d2f1bd2333401a8f7280bf0a7414f8e3500be34bc71b9203207e138c27381a3121a376202fc2bb1e96037c0708ccd1bd2205c71f8ccb1092098c034815302b638546b0829300bd205e7a585b71c6e00ec208826506c620941c0825f1a75201e7a580c908a2104471b40019c7a10a40008d2f01be038c0708e3100e633346f48f4b0192059c373c0550eda1da43658011000601aa039cf4b0192115c67a953b0c96390471f85931889000671e84291e96032404180011b3a015c0e8879b0dce1da43cc8451081e104c71d84af09c6123c28c4001810638f42148f4b019202fc05e80011bd203947698ccd00aa00d40068e3b06d2201c64980611bb238d403984a5235d01ce07e8ccd006a3d2c06491c900e61ff436486d503ab129478f407381fa054c9ef946f0d3a127439581651ac10036666803500aa020c2148f4b019202f42098d9b08a246bc14387692392324c030913b1bb20cdc71a4001810638f42148f4b017a07540398489100e1d2400880550002003466680e71c62205c71d84131b360fb4143828b0bfe42ec70a481780aa333477187b307b201dc29e814f1c7e3b5c2ce886a900f3d2c06487fb8ed2180622884a5882e38da039ce3d038e020c2148f4b019201cc3cd925d0ed2138c228840f08263d12039c1d51e96015466680e710b20f6403b80730a7a201c40b886502c63d449958397094a12746b082070c021fea42cc53d10b13d2e1e28e369e9335847988e3a9e8b12bc71d458b83563d34a0d430f8c1e0c3ca5b858b23493cde1e68e369e63068c0d394bb1bb13cae8f58dd89e4b45948ea82870e3a385278fc08b0346451278ecced1ac13c666f48ccd02b605848048d609a331c2406a853903c51fb62ce87ec93df27bc00e45b1843e088468c45ad8b5a16c4220925697eb0a5c04c8bf49e2f08941698e1e925f24bc45941d983b222ba4d6cf2703ed234e1978d768bdf4fc42f789ac8ef3159c3bc88d298931a2430c8c489e23148c625465981ca1962784c48d1e113c2e89b8e831b3634fa784c3b50fa61d6c3a684de9e0719d433b81069d870084a4a4e478c9a114a6f2c4e30a511f6e0b587da9b73069c69f4d879656088a68ec123164932063498c808a1f1184287906e8e7b1a2c17d873d1e3924ce31289329a3702b49374c5d815a4d1a16bd03705ad2c0e33c86711c8d286e5cd89950582) (ReplayFast.packedGroup 6 0x466487a81af1b3a1eac6ec81c918c22cba012cd6101ea057a00ccd2f082e0104012804b009238546b080611c7e157c0348e311ea2475401f86d7003250b2034c4170082000c6f4803500d21d3c23d838480d3105c06880031bd2054c36b876d207e11440d18531296501860a9800101020f648638e38804b054c0124035885610a47208d0b1c79000e0a9800102ce33340018d9d02aa3dbc6b0402580023d4a009c4170b49000e00181631ac1000e0b38ccd00f200060008673004a37a401a8d2f01be333400981a30006054c0b08f191ac201340864003806a34bc06f8ccd01c6000c71e80251bd2071c29b8f4b0192018414991c91f9601ba030c0351a5e037c666805501c638c40018e3d004a37a40e385370852000433b86730cf2032405e820f04fa0f2c1998dd91c6a021438d4013806a34bc06f8ccd00c21c343658013000200d469780df199a00946f4820f00d203fc05e815302c23c646b082e1009a09f4049812480c3000c71e8025185637a201ac0031c7a00946f4853708523d2c06484a508a21dbc3878c2b006a35840128de900c2068c0d3808e806b000c71e80251bd214dc2148f4b019206ac0594025800638f400080bf017a2f1469780351ac202343818135050e00946ec81cd041e09f40d480f1204104d604686d7017a02fc5e28d2f20ee38da046c0351ac202f405f8bc51a5e03946668f4b0d9605943fe4035817a02fc5e28d2f01ca333401a80010ce619e47a580f9026a0234102872b06be08a4111855d050e38dc20b907728f60e02046c0bd017e2f1469780e5199a00d40748e311e9603248e48e150ff20a2c36486d5094a023209ac0e91c6202f405f8bc51a5e03946668f4b00a2472470a8e370ff20a2c7d1907680c3000c000867909c613f403081a30002040c19c819a80c3000c71e853301923d2c0018e3d0852018469780b39c6e01ce20b9323207d01860018e3d0852000406480df01c603846668e311bd2015429b806900e638d414e8c2b0e12018429e884280e703fc0e38cf706221224803851902a61e6438881dc80d3000c71e80e11bd214dc06f8ccd019236740ad851d0e1a1b2c009d4bf1c6d000e0008f4b0006004c6f481d51c6e04d466680730076508c0019373016634bc0098de900d237640d28d61000203e411590eb29c901a671b813500e63334a5f86c70e9208ac0008103033a47ac03440b39c6e004c09a8073199a52fc3638749045637a400081a70166376471d8103033a138c90141358456004c6f4800101be34bc09a81a7035637646b08103033a0124875812c826b38dc06f8d2f0456000400180131bd2075481f86d30dfe04d467b8c7b26e636742e68dd8826b037c6978e37207e1b64387822b0002000c0098de903aa19dc3398f4b0192247403b892303b6217c4198d9d026a244a115ce370002000c0098de903aa03240d1822b01be34bc81f86d90e1e40c2115c1a31c6e000400180131bd207547a58ccd00e600eca1141d5838a070c71a8cf71b3902ce0d580b2820312442cc40139c6e02fc05e8be71c622f1469780e5199a000433986791e96032420b80131bb20404831916503520a1c1458d611c2a03e4028872b04560d7c2ae880282030394039cccd0006000433b867302a6217c0af4013817a02fc5e28d2f082e039466680011e960094009916480d3138c08040138026057a012c0010cee19cc33c80bd050e0f2a001c001091238dc0018025199a52fc36386cd0da21d5437987490e1e1dcc4108e390942367403487211c6a37649ec81cf020635840398de9025f1f4427184f70203480c71d40738a72403c5ee81a323d638ea012c0031c6e12247a580c901ce037c07280251c6234bc6f48e390106105c2508d9d0a72015c0e1858b18c23584720804900e61b5c36c86f70efe1c3c39084db0a3a376423b81a324bd01ce0008673207e41dc0d181a7050e3764786812e8007000c0728de9004a38e4250815d1b39009671b80df1a5e010420b848910421d5c3b186d50049000e0a98e37000233340398e39084e040407f90070622431c71a80031a5d0406666807310360002039c4a102bd01a60348de90912000442e872105ea443c6ec4069891200047a580bf017a2f1469787fd0d8e1bcc0348d9d0e42376419a835880d3000418890368027054c0b293df1ac20b8483c40039e96032406f80e301c233347188de9038a017c001801280bf14e40b38fcb1ee500060008e368027059c02a81c5193a3462000c069199a017c69780e11bd2059c29c80e31c62000400994bf0d9a1b44387877300e602d446d405f80d233340008e3700be054c0af8165218e358471c84a119d9017e71b84a5017e02f40808de917ce38c40348ccd1e961ff48b286c70da20a1c14587490ee638547e090bb00be3902080ce3700d2333401a8f4b1ee61b443b986c90daa14e40008417207e2f748f08f4881673cc46b0406980023d2c06480df01ca34bc6f485391c6e105c03481a30356069c6b08dd91e620c3471d84e3084a250c901406981be34bc71b841700d238e40728de90a72039c71880011e96032481f86d90db61c3c3b9845108b2211c05a86531c8240ec71f815d07b232dc2508d9c80d301a471b402581be34bc0728de923c23584064808b004a068c0d384e3011f0c346ec406981ca37a406f8d2f1e96)) (q (ReplayFast.packedGroup 6 0x6cc6ec81c10a62068c06d81dd0e1a1b2ca5f8ccd0e221dcc3ac83c50116057c71c8821091201ba0afc15f095e11442088e3a8117000c71b80191a5e06d46f481b31bb2070401f85310346036c0ee870d0d9652fc666870b0e02000427194910115057e21584251c821f9c71d412f800638dc00c8d2f036a37a40d98dd9038200fc29881a301b607743888773081e1adc20c83c508a210ac3f38e408033006471b408b80f2367200cc08b0196033400c8ccc8117068c000808b1b3a04bc0019062825f01e4666408b8082068c01f8531000604bc248848f1c7238f40af81af1bd2147438586d50116103c20a91971c75057e6ec803f0082068c2988003082e022c36986d90dfe1c3c88c851d1bd207a490e412f834604bc36c903e825f068c01f853100063ba438787210a3a37640d78de8821b1c1c54c40f38e12078a059c0f529c9020e14c80c6807f00fc71b405f8eaa1bcc1c58017027100fe05983b10006000402f8e3d0a6610a401f8de90106367403c8ccd297e0e8436881a30ee604d43f74083838e036c21485330006123c041851909c604346ec80f3190a1c5c37e81a30ee604d4228410d81ee06740d181b300e634ba041c0db00061e043cc876f0e2211440af851c807f017c71e84290a66000c00080831b3a123c01f81d11bb206bc3e884e303e214640ba8793199a1b2ca5f403f80be38f40418d9d091e10a429980b3076200fc00181cd190a056c37e8ee91c721e143cc86cd09be1464a5f84e309ce333471d817507b23bf446c8e3f2656418443e4083800205a403c81f1021a333202fc05f1bd23ddc00080b300be37a40c58d9d0006333408694bf03e21b1c3798749025e37643908f5b09120bd4041418ba33201e46ee405f8166000402f8d9d00f20f740b3c43f094214b202fc05f0a72036c8484161887e14b202fc161026a02cc02f8ccd0a72036c1d8870d0e221d643b9943f08a2116471c842b084a0f647208e3b1c7e194c37c8e3082c3070c00181a320761c3438587590dee1c0436a943f207e38e4697843f036637643909491091247b202fc1c301b602cc1d8803b00bd057e0d1813482b7261441041358002103c20b8127859634ba086c003034606d48318d2e816700fc9468e37000202cc086818b0a52138c0018ccd297e1b1c3a49203118238ea086c0b30d3e38dc001800109120f140868ccd297e1b1c36687550de61d3441084df1c7214e42508de91b3a1c8409a40b38d3e000471e80b30d2a049c09fc18b1999049e71e8533000638f42448e3700760f340938de9117e137c0b4877b1b3a318c379815a824f14d48918f7281671a7c71b8127016637a2093ceed233233346ce83cd091e2cea059ce37000614d47848e391dc638ec0598ccd079a1d0427181fc816700fc3138e3702d6367424783c51675023e244848f074e10fc71e403f824e333401f808f1c7202cc6ce8f4b08ee000c71b90eb297e1b1c37980690a72038c6f4848902b501a600194bf0da21dcc366874d09b62f742448068824f00fc086c00103150406220865e81673d2c01f808f1c72043471e8533000622fc08f816b020233340598ee2821b43ac77841019c7638f48608bd51552512a059c3d3011e38e401f8477000612242508e3d0a6622fc26d81690efe37a438681c711b5023e23b83b901661224080810d0a7237a480e808e8203049c059846309120ee41c3803f1b3a12a425685050d3a04046668eed1bd214e409f8a7317ca2bbc1a682dd0e79040600191c102023ba46f4815b8e421f446ec4127816612242138387007e000c00081271b3a12a429280c7053204fc6f48eed199a035ca0c81359bb206bc0fa41278002043429c8de902d207da086c0b309120ee401f8477000622fc26d816b0e9a470466640b3877200fc59d848d1c7a43ac294403f88ee0ec401f90051c6e43ac0868e3907ba01bc04680b31a5d01be248806f02d63672086c00307b23334a5f86d10ee6038c5ee8e3b0f6612bc2c9840f1c8210ac3f740b3a1d638dc802803f076211dc00180b31c720f6466694bf0d9a1d3426d80e38a6638f421f8526816738dc1d8847700060e1c41083dd0eb61d3426d85391bd205d40da94b2811f34bc71b808d9042010420b8c38807f40141ed803f27121a9a01fc03f02320484474803f023e38fc71b83e521d605d46f48539011a023c23f867105521062047d08d095e34d46088c0b0b3a2452046c7b31c76106420889af181a3042041c1f5244101be2488ced1b3901a67718e3a80c352fc20883631d4e1b2201fd0eb200a000c29488d71c7900667bb8de8800700640a990130032000c6f4803f1ac240740af8ccc8033006471b403f82ca3332012c0d129b6022a00cc153000200641d883c90102333200ccd2f003200940018de9006a333420b8153007e0a1c83b86db0ee61fbc298924c807f000c6f48035082e0344000803f034640fc36d877308a6192c15382d4807f054c001906b1bd1009600c8ccd1a5e38c401f874f003233347188d2f004a00fe20b86d70eca1db43e391d5108e0a1c70a8e4104061c74159827f1c7617fc76640259c62333402a84170082020c0018de902a61d6436587f9212e472412f81651ac20144012803f1c72057c8cc849d236100fe6b080031bd2054c1b08427071a20e441083810d1a11dc2448541024e) (q (ReplayFast.packedGroup 6 0x40c6f480b508121d1c1b884e3031a02ac0e481cb1852367471a8ccd209a400a081c00d1ac2003c6ec80f103820e3a05ac001011f09c41194011801a3584047801108f638da047c00d1ac2010c71b4011866200346b0800f1bb2000c0088de9011e1c0c36586ed1c6e0004119800d1ac2003c6ec80f1019634bc001902b034602d4a5f8ccc816b09bc7b1408f800208cc04784e3066200346b0800f1bb203c40018191031e02d40e481cb0346367471a8bbd055639047188edd03ea3334298865118bd023e198843b001e37640068d610006000471b804308f600446f4823304f23b8477e8409005a38e420788e70e961d4c3aa86d1287e2084a5f8d9d091233340b7814a802303c40d291db2019003e0658d2f0002003c71e84f70022068c8f5819f003e00b405082770e3d00460658d2f001e38f421d84f71c6e00346b0847b00860004063800300223674077902b0dd21d54a1f8e3912ce09e40cf81b11bd214e46a34011801e38f427b843b019634bc0068001286e03f479d81b1002241ec9e682e11b460c8a008c0cb1a5e003c71e9437036237a427b8f3b087638dc00080c70022103c04782790e3d023e1e2800d1ac211ec021835f06d20dfc71c80838e9e1db46274011819634bc0078e3d09ee3cec21d940504ee1022007c0cb1a5e041408181b11bd238dc06d85330006071c0ee87110ee61c343bf86ed0e120f9c0068d6100020f1424b87eb0016003c0478083002104160d181039c6e00346b0847b090e499a034cccd01ae01a207cc36908723b8c77780f923d6318c0ce40f986d210e47778f6b1dc600ac00f8105020612ac258896680f700346b08003000205bc03d801f029638dc86a94e281eb1f5477587d2819700346b081ad002d02ce0068d610356005a034ce3b001a3584666803700aa000c00083d30a6610a40358c5f0d8e1b3436887550ec21d343b98451081e023c71b847b0fa6136c71c848925b612bc03487b30bfe438c1f285770b263904063829928c6145400c88630f35023e3c88755085214cc71d8003087210f471c8e41091a193421a85810c3a17cc26f86210d42145c1b38c9309dd022e7f1806a802f38dc1e28e37000600346b08013a07e1b5c37680d108f640ac00b8012804b109c20b83b3004901be2508ee2808b03640ed403f9c6e1f4c9a1902a806b52fc7da8bdc803300346b080191b3a03bc71b8003006a3334a5f80d70d9230a47a18345022900d601a8e37078a00346b0847b1dc638ec2088419176900d671b800d1ac211ec1ec8e3f0d6a00d40568b6c806b38fc83086b700022ccc4dc89db0c9a18f4720401980323fa4013ce37078a00346b0847b0a62000c0008ccd297e01a436883e50ee62f7471d84390f6641742c98e4119ea0a9c71840199c6e0f140068d6108f6010c29e843f003206e429784e309ee46a471d40198a7a37a471b83c5001a358423d8019030a009c49a83d91c7e1ad447d89470b9e02b48308940804f00346b08001035606946978dd9008e028ca1b8418803300346b0800328de21bc0d28dd8801b00fc00c8e37004e38e40068d9d01ea04d40229209199a00d40594045a00a11fc8759199025d00360068ccd011e03dc6ec80271c7238dc001806f297e10ac3638e410de641d42448720801b023c7a580f71bb200fc016802b004e38e471b8019000600047b781751bd214f409a80db01160f6471f80cb20ea419c72085772a8e19340068e150eda01142af86f70e9e1ec41c28721096e176a065c08f000200fc7b781751bd2036c07b8dd9039214c400184891fb61c82045c0271c72000401f80191ede05d429e843f01ee03e4016801f0056022c9e483a71a5e12c49f782cb1dfa1062047ce370002023c1d883cd027d023e09880271c72006401f808f1bb2032c0938ccd009204b423f90eb025f3cb429e41279bd238dc00c803f0a62000c032803b03061b343878723200234ba065c03f019614ec71e40cb811e376401f8531000600042478c850dfa3ba43c286cd09b611dc0658f711999032e00c80030ffa02cea728d2e811f38dc00c808f1c7a02cc3e890eb025205d4666842900dd02ce047853d007d023e02b80271c7238dc00c8001087e47ac842830d018e38ec23f84e30532021c094808f1bd2070c21280db1061023e71b803f0a6205d47658ccc807700ec7b940279c6e006401f853100060ed4013847708fe03ec0478d9d0922520c3bd87550de62be4a1d87211c7a3cac71d408f807e009c23f80fb21d6401423b8e37076a00642988003000246645548de91bb2052c0b58ccd0076034c03586c90d9a1aec38788390e46103c09340278032023c697802701663672013c0cb0002006401f8e37076a0e1c0018491004e2cec20c83dd02b63dbc6ec817501ee47ac29e4027892204c40478d2f070e38dc01f80030952147c013815b1bb1032e0008019059634bc047ce37076a006401f85310002109c09a80d100de1144666876d00f21d64a1f8d9c806b000c1e987fd0da21dcc366870f0d921b540658019007e14c422884290856109471e8e411c7647ac7928dd91c621c8c01a8de8811703d46ce80f71bb20724076803f0a62000c04781390dee3ba438686cd0e4637a47768ccd1e6e1ff2037c019007e14c40018135297e3ed43f74019807e0064697812f0d6e000c71b81b51bd2) (ReplayFast.packedGroup 6 0x3c013c7ed25950066001832a801f18fc5d282c5004e003c6b58d4f1aba00646c24027858a18fc5008ea51b9a384400cc0d9010e070c88a400f801611ec6e18e431cbe3a6c70580570386036412d84250ca6021c163400b9886170c4e140039aa61a54001800b28a2051c007400b801615d4008c04b11d1003602481790255002e1f080039aa61a541cb80030016318c879846b01fa00340a4857501fa24f41038d8712a10036001800b0d2a318c87980fd072e1ad46a983012306152c49c8a0a80170034005400f82860ca2006d06100060e5c6a986b500220b840068147060a0cec0ce800f1aad00466a9832920c2000c1cb8d530d6a355c2b686771db249cc0a1800f927a0072006ced90ad9002e93585750006002c2b686751db2153c2278f3b06a9002e0018d53065215b476c8f3b02d9000e1cd86b50a56126434a8d5300060c9c2ba849f09420e5c1f2903d0f8a51e47818879032a49aa001c5750d6a418400182211415000e6a9857520c208b435a80030016253c88e88550e8e3bcc81383e4801715d40018695093215b433b84a10d6a4cfc2d88c9910f249aa001c575093e088a000ce3700020ec40068d61002e333401b800f1c76000c23d80608003005c6668e37079a38dc0078e3b08220044001800d21aa358471b847b1176005c0c08143001e38ec0008e3d085e0d8c6668037001637a41bf874b0ea61d2436883eb06da1ff42718dd923de34ba000c0111c6e005c6668001001a358400184a109320604241847b079a22ea008c00f1c7638dc00b8ccd00060f24a5f80350d8e1b2429887490022480c5e98e3c802f00040078e3b001a35840018e3700860d8c1e2841108f60dfc8d4874b0ea2138c3a4874d104a17fc00b83d91c7e02b427084dd0a6212240714017801a358471b800f1c76104423d83c5002e3b245da4017801a121a000c001001637a401d8e39076201ec8b940018032002c6f481a3002e34bc01d800101ae009a000c00f1c76000471c943b0ebe1b4400c800b1bd2068c00b8d2f007600346b08003264a009e8088ccc8033000401d8e39001637a40078e3b001a358400180271daa33348b9803701ae022a000c00b1bd2000400c81f50032009e0058de9007614c40138ccd02de0152013c00f1c76000c0134055801637a400081ee803338e42468e3d00aa3334244800b1bd200ec0068069003207a40a78d770d6a120426140199c720f0471c80191c6d01a61ee80558912002c6f48fe9007738e46ce84910075011622193ca807738e40078e3b1b3a00ec1dc943a807f0cdc9eb403b801a3584001875b1dd228ec39093d905ea37648598e348033003c71d842d000652fc06b86c70da220243a48773104a480ca2d861709c64d44720400b9c6e00640598d2f001614dc0078e3b000600d43eb4019801614dc06d800f1c7610bc0068d61076238dc0218363082211443b6874f2139002e0078e3b084a002c7208e3d000234b2005ce37003238d415281c5001e38ec043800d1ac2000c23d803b199a00fc02b800b1b3a015469780450822003c71d8363001a3584021800306fe1d2c3a887490dde0fac08984e3034606945548dd880ab1054409403f801e38ec04380191c6a0714152803b199a00346b0803f008a34bc066841529861b7a022c3b1231d00fe00c8e3501b6003c71d8087038a0a9401d8ccd06c600346b0847b0086000c7ba90af0e9e1c241bf840f082a34bc023908d034601148a38e30807701541e680d31e6a00ea013c0351c6d006671e800f1c7600346b080191c7238dc20880830822239a00cc001087e2f22008c7631bca480a007ce370032068c013800f1bb2004471e81cd001a358407880cb1a5e000c81586e90de61f546ce838f0109006601f80cb1a5e009c0088e3d001e37640068d610006121c71b83c50a6611ec03484db09c21224247869f003236744988ed5034a37a2034c00d1ac203c4001877d0ef63d0c379902b0faa0694055403f819634bc0138047002238f40068d61000238e4246803f0146103c71b88212982239a01fc0111c7a38e40068d61001e37640788003034600fa013c0111c7a0f9c0344011801a35840078dd901e2032c69780030002023c2078e37014e027c0088ccd297e035c3648c290d7606944738de91c7208cc0f781810942009c69c4011811e032c6978e37081e00346b080111c72239c3a5874f0eaa1db4a1f8c4f01573674042d0111bd1004604780cb1a5e029c04e809f001a358471b847b00860f14243840f0022003c6ec80f100060da40558e15010a40ac49a86f107b21d4c71f855f0709021671b83c5081e02140068d61000206946f481ef02de367402b81c9016a0f6492492011c62318472040b5801a35840d28de91c2a38dc23d8487000238fc2ba907f0abe30d459680ad03123c1c61240ab811e032c69780a7013e00346b0800f1bb200047bc8f6d015606946f482330a7634e2055ce31019634bc0478e3f0ca6029c04f800d1ac238dc23d84870002040c4a28de90d6e34e411940a7801a121c71b8d6108f600440fc408f887600346b0800f1bb203c40658d2f0006000471b808f014e0294a0281a3004633348158383080a1ba405584e32081023e00080b50046023c97040b59c6e13cc21d800d1ac2003c6ec80f1019634bc00180010146068c81586e90dfe)))) (q (q (ReplayFast.packedGroup 6 0xaf4411836d904e0da619e8277106d0d9e26b8335866a20341afc345104d0cd642786b506690d360878b62866b0cd491b8826868f1a4c7c7433590aa1acc19a40b9832a25c401780b908050cd6421883b0896213217ecd1101860bf419182bd14320af403684d3141d0c8e23f831188d21194233827504ee2b1c01842fd954a01b616a82fd00d90c3e19e8a5685fb0bf468884bd098a4bd445542fd85aa01b416a8d1125ea229c26b8b7285ab401416a8b9509922dba16ac0c3057a0b540e28a1285ab0b54061837d230e0bf42648b8d191a2e4217ec5c709923e4c3ef8a2914b90b562918b51200a13245a542c7a00a2d8a15ec2bd058e0b5478d83431bdd0b962e785c713350b561a1934114b90b2e0628ebc858f0a1c74c409b8832108404d8eac857b0a1c4a842ab9526372459342a99d661ed43568f1319490a9e1018296854b0cac5d28d35136e021457a429f848a062a146cbab176630ec564428390aa49aa13fc273003909f602583dc83171a641cf8021031a062c55785e9220909961cd9451179a12b2131cafd0d22319a120c4870092222211dc159113d04a609490131eee297a115c2550cce11f210ac219042a28aa10ec0592909083e2358eb0840f11bc49441cf84320df417987350e6e1e8c3bc413185ba1a3c39d87a912120bf42c4845b026217020abc23505ba1a3c2a0821922c61e743d3873b0f521c9c39c82fb05fa161c780826704d24b1c0e782a50c3e0b0c0ab858c83e3404c80c8296820f041c42b412f825e081c11c82071b6e04bc10392f504164b0c0f880ad25822aec35b8a8e840f081c1078d8114b2083e25b9267040f07c435b812f015a27dc67d8dd31ba104de1a1813683e307c403641f988d2119c49e8bc283c72cfc26981e283e304bc50581ef890e047c93582731b2d04be46281ef015a04bc6db847f0cf207c4262887283e3223c1a1888d110a221c44f80bb1f2504be0f8860903de030c0b48b75139e131409741f183e222c42628b7883e307e42a180ad03e23e4c3ef87b9292d07f69b780ba83f3150c46280ad03f223740fe886111c218ac7c98d1b0fba2724176882a83fb21c40fcc543118a02b435b8c650d423afc3ee89c905da29920f8c8b7098a2dfa0f7d0eb1189078e9448b3e83bb298c056916a83b7280c63c41d5a7ca3a320e8c59d0d41072e3d48f00838b09dc94941c18a96232c53b89d0835b03048e4887683571ad46e540ab883a02aa046c3b30119003e00f800e834f17fc62e41a5864e38ba0cfc2e52429064621d8400831f0bd4291418d8aaa359a082c6810209001e31d800683171554461418988da2b9a0c2c55707310096020802482db15041be8f4082d316747c9415f8a8e45a20add00508fe10842328f331ec218e20a5c2c1133d050e4408876827f349c2d6413ba35a108209cc2fd0e761e7209ac61d0b7e4c3a039c0d100e5049e5568aa3024e2a22097c2e101762392001c5f10005049ea568a62824b378c6dc8dfa822b0b8436041079cca0f0466c41058d0e1a346334103a7da389a07ecda119b1038e34e80e281ef15e444c40cb8d6e032c4f7895081db0a0c4f08a43042a2b0a071c31d1e0a0cba065c41907ea2f1c06583f901b2080c5f0803081b30a5c04e80d384e600c2065c3f907ea00ac00f8d1524f62f2205ac525225d02ce57b844b160d02ae42a80c305c23c3c82440a794c602b45ef408f90aa2a0a045c04d01ee06cc0924085846a0002041c6811122161a03dd42b0eb900ee01d89ea80c3338c12c8e5880ab507c6714043893651fa00cc2d3044a2a0c51e8061068601a470c832f05a6089451e8a8300c24ba400c92e5068601a410e85fd1c36054c1a18069008615142b187a70e4e1ca419f826b051a0d1c831404382a6386419582f51c3e015433086830ac61e9c3cf87270f9e2aac30a804300f501560a98e1906560bd470f86a10d7e1f9430a805500861c9403dccc504d60f6403a817312de54dc6954069858225b2030ca3d15064b9497489f500c22b14332847b24e22892030c22525d22a0c9728a3d067e08e4169832f1c3222044fa84c50cca2b446e240558d421f7c3cf81531c32387c2b48ebf0656151417a8043198a0f640b98e1d09223662021c5770856035c40494bf1c3a1b1c2cd8f550482384a00cc5d525d1005e1f2800b801615d200ac53308a9004622083da8017002c008400f805635fa005c46f005a00ac058823b0096000c2ae83b120c2003c763801902a635f40a1807701862e9400590e10cee19bc6678ed91e7a01540bf80f7022e186c32580b11d8e03b42448017008615ec00a8dfd1f7228fc6258df2802b036c29c84df0f061dec3bf87950de61db42f08459046a103c48b813b25e20052021cdaf1bf614e40e1804280ab11bc016802b1eee041c29d896703ea1064684852a8017000c058823b001e3b1c83080c3174a00640a1802d005635f40a980ed09120ec431f82c51d1639dc6d8800b08f635d40ba80f71bfa32ac29c8043935204e201dc61d0c32278a00cc0b1001e3b1c830802d0476012c00190131ea602fc21084072026030c5d280171a6a26dc11a8af4801f3fb4830846f01da00b401580b10476012c001848907b60e6c00c869d028e325c22783250a0a0d24022832f02a635f403b81791782031c6d1871f21560a6415582870cbe) (ReplayFast.packedGroup 6 0xbd40a08083252e04d44a48eb50fca27943d787190b0a109c06e80d08273075c35a8b6302722ce40e8844d16d504e60e88b6b0272072c5b68b6f03f2185430c861d16d22d9c2a59477068d07e60e58b6d0272000c5af8b6f0d6a2d8c4c78adb10a61fcc3d681f922de2d9a0fcc1d116d6182c65a8b68827304e40ebcb6d0397030c0eb8a5682732b6c5b7868b16ca07445b5898f02722d9c35a8b630bd6295c1878219161e2b1493381cb073e0efc998827716c22da442a887522f5072e5b781d116d62d8c5af850b12d6077a0abc5351c0504e65b283b115b607445b58a57131e0b742dc868f046a055c10c83351ef604e43ce84930395077e13b8b6883a32b1435b8b6f16c607e4282850916c2074410981df16ca088452b833d161e258493241d18d6e2d8c5b781f90a162d7c2848b610a0a1acc5b681fb03a2014c5b241d183a22dbc4858b690d662db45b3924522b61f7a0fdce5d1b1e2fd44838bc683f31acc5b68b6f03a22d9c4c785c517a2071448541df83be1acc5b641df83a225245b341d194ae07445b481d7a52609dc97e41d18bfe2dbc52b92eb16ca150c35981d11a362db20e8c219131d073e6da8a448393030c15241a99d9e15d20cec6b70031062e0ce916f025e06a40c58277144d062e0d4819d0a921a6c170867b22de07e41e1916f033a152434d82e10cf607e40c592eb0ae6084c0a087e50e4a167493e84c11df20f4c13541a98686062a0cec18b033a45bc19e9293162212d4585419d903215242b9821f031605043ef873304263b6c2a4869b0cf619e416d91710909062e8b78a590982294a055c951015620620a0c1411d2207420a0d005028105ae34f80188297134c5b1414183a21a042ce8f93174e16747c98dd50b3a3e4c1cf816b09a2050423693fb116d05062ce8f9302d613440a5819d116e0e7c0e8867d028a48d4a2881410062091413a818a828301d40a08be11b1d06762ce8f9302960e7c00792cb04fa034a0b5c59d1f262dba0a5c59d1f264bba0a4c745019d04961708353048e3c1207cc4d1113d021e04382a081eb021c81640f3810e327a078c0871e710346043914c819f021c37240c9847a2c52040cbb102962892039c69b27fe309c2d54071905a29e2037c37d0432073c334866b0ace1e9423e405f888614b202dc69508da12b202bcad30a5901068ef839f11da349a01ec3cf06f20dea019c5f10ada19bc353402584fe341200dc3b11e8d004e18080ff029100268c78d3f0026032407380e51cae0094019815300e200f40b5801b1bf636bc29c8d3f0082068c092830d01f2138c741842508260024385909080131d8c36a83eb0012268a020c1c32102010473a403d802600cc038802501ca37ec073918f1ae6015c17f817f1a7e35cc84d86d90e1e14e425181c71d0e01bc73a83c51e1500ce012801301ca37ec0738e57017e02f48c78d3f00fe0ab48c091b30042008c7148d7309120ea401e85770dae033c37b8001283609246d78313093a4eea012c01301ca37ec0738e570192463c69f8e7d00b6109c02f807f055a46040198e291ae639d4479893f05160bfc01288a1131601cc15f81d680bf004c21380e51bf6039c064918f02a601c429c83b9010205ac6d784910386017c07940819bf614e469f8d7300ae0bfc84d86d90e1e077a02bce571a7e006e143828b1f5238a2009c08100fa012473a8d7300263a1c00d8e7d06c2054c23d83b501ea0ef46d7816f1bf5006e0098e8700fa012400f8081231e006c73a8d7308f6054c69f805702de36bc3ea86f50ec63d0c8ee8de3033a03e42718e83082a0d8c21783ea80af35cc69f8dfb038e14d44799054803701f47f780230102463c06883a900ba38a469f85770002033c5f48e56802701f40248d731cea3fbc7148023003e00840408153231e015c009801b01e239f482184a12792354c6be8daf02fe15dc668805d01de33f40f4800120560a6453d88ef03f61ba410c85b281e33fbc03e80491ae639d4714847b076a121c4c58a6d043215d459f40579ae639d469f81a305fe06a40b78de31b5e06748f584e31d06105402b8e7d076a12446034057a08641f40fa401b810e01f40248d731cea3fbc7148033004600840408153002603c473e83a709424f246be8daf19a2017402b80ef08f640ac4a08001126a1ba40fd8375003503c6040807d004239d40248d731b2e279a009c43f0025034603e80491ae639d40408153231e34fc0d180d11bc606dc078816f03d2121c6d7847b2056072439786e909c61bcc3908c8509123a1c76f889481a3068c03e8021231e0344009ce7d1cea01f40248d730102054c8c78d3f0766004a068c0870846031473a8d3f0872110421f8e831d163a1c479836301a240fc369873f0e920fb42ff8285066e0cc473581d306a2087417a947700010d7e34c91c686130a9c67242b38d660acc1b38b6a85671acc235869706be0e7c2f584a71dae149418485af0566373a1afc6b316d611ac001830f06be2c3c28290cb24cd0d9e23580031fe63c8c282835f96ca2dbc36e8b668273492c11a8138866b16f497340298b8600a20b4cd49267a1eaa043c827246e0d7c426808702d21f7c3dc88510c0a0db44254169866a0d9c0b4885086cf209c91b833506d2030a1afc6b710860d7c4068371066a0d9c3ff84c9025e3c6c41f4371866a)) (q (ReplayFast.packedGroup 6 0xf64005807700ea04bc1cd839f072e1a74013801509322f6c8ae8030802b167429e80151d3d009e6d189f0801f04bc9fd923508da1414007817b02f2121c03b817300ea00c40138a0b01a63aaa013c319018e090c01391e481731a7c8b091e506922f243f683191a95020e0e880831fda50bc0bc8d031f5606fa041d42f03a204cc106869f03f201d40bd817902e601dc00c84870106370434f801904e21a7c00c80c7063209dc60e408382661a7c00c848714ca363c3678277010602e40ca82750061020e0c3813302821f7c3c4830104ea273c0a392932596020c0e2845f1a264e5c275420da5aa07e60fc888f02f21adc24392ae83f3135c35b8a5c83a350bc09781f903a216740bd83db093214f400a8a5c83f30744097800b0d3a50bc9fd814500ea01dc8668ff31e7a0e5c2828c970cf6156c1068f05004f0d246d1802683a304bc1ec81d10cea4feca1741d1825e0f641b1942f028a12a403a8d2b03a209148b041d187b234ac236850508d63b84531800f02821f7c3dc87d9069243243f6829f03a2034c0fc841a86c71a74488867a810b201404241c7935e0fa44e940f5838e03d21b0c67f0d0a2bb208fc03d023e0d7e2668028823f34441af811f007a4014527435f9a224bd401e90d5149d0d461058351200a00f497a85d286a300f42668b64868f133c01e4313898e00f2180d29912b6215418086b3170a0c4c5c0844b169d0c4e35a8300861f135401e4301861e2e1c180900516e21adc25e8b80861f2e1c18086b7158200a2186c27700210c061808b8317122e145c38301018605043ee8eb305ea02b433f9347262a43c452d833d053a074c420834f0e8a033a180d29904ee2c4a17fc10906221212164c279018d0ae6224803c856717d451c415b82b6121a152c5c302d10a8617a8d1085330f1401e428b9a4230fa133d1cb007909461288266851308644aa426b92e60cf44c4421d843a189430b8c9484c3321c32d8c88843b3244647403d807a2c82064c33d019100f6130803d0d6a0872124c7bb08be4cba10ec249043a2d12130c85526bd0926359803c843b2cdc2258b3c8207040c715403d807a4d7c13b9152807b087401e8b20843b2d1c10e80c302821f7c3cf80ad14fa2fbc5f6916a807b2d1c10e80c302821f7c3dc8b430a86454c01e8607051100f61308b47043a030c0a087df0f722d0c20f8a750f3e02b48be867f14d600f4a2c824884c308745a38b430a8619fc7fd898a849321845a2421d96862c8410e9152847b032419e8070843b08f45a3821d025e401455b423d968e087411e8b3f00222d1442a8053044202b47c986190fbe2f443dc850512c20ae45dc8ec117a901c60388a5c847b2c8c517421d94a62cfc5a3927d01862c845a381410fba3acc5a186b7168a262c029821f04422d248a9867f21e2307c170834916823414929818a83f718643dd8f1283f31064a0241a985a638620c8c5fb0ad9058619e8ad4829713340a5414989924a4a0a3cbf914a904e64df894c822b23ac4c54045a4d6004635985ed0d6e00440229005002e29ba008c0450d6e17b40088147022a04e429684430d660cbc07b812f1749051e0b08010808b00440a381490089058635b852d087e110c2f19160829317b48e99160828f17b40a386b30d6e0524295843f27e2002c1f14149828e17b435b852502922f1c0fa865f23a646920a3c6b7154e14a40fa86b3029104e602f85ae808b004435b80450a5217b486b8139032214040cc81470cee19bc2d88574828f06642f6856f27ca24f209cc6b70a59045635b8160808b00442f68115001606a4022843f23a604e2022c5ed06be0044359800b231e06a4022829701860cac7f78ba5234a03da08ac1150bda1acc0088c6b008a0cac6638ccb0306088416693e5039101162f68044822b17b43598011022a0cac022c2e10d3a3c142b691d3008a051433a85ed152e3cf46ff4115a7ea030c4ce40118bda004408a856d0cea15340fc893d028e3c8a0fcc5ed0ae904562f68c6b022a474c12641158bda04542ba41c986b6513209ccff10cbd04562f691d3124e0a4c3598421039100462f6856d0cde153400881390a9219d41378261022a1acc9554115818604545588052827319dc0088139067500460fc86b303f64fc42f6801083f719d449384fb0d6607e456986770a9217b422282c9083226c432f81fb1dce064c9558e5b028107ee2a486b700a62e9415b828c83f315242f68e0683bf369c66041d7819648cc49341d197122b2c4fc8a8a838b1dd422f8abd08fa04243c486b5174a13444478a9f0c923644367818717c635120a4c8550e8e2a3209cc1931362224a09ac2730a920b840c59281046100a652b81d116d604e40148b6d0b3a0bd441e833d25262dbc09a930f1d6a2f4414e80dd0852074c0684135958a07445b5861903bd00a69338ac510aa00a45b381350bd604e499c88a5158a263c35a8b6303a22dac5a58b6f097e2d7c159830f16c22c3c5eb81de826b1ad40e88b6b167211345b14029958a07445b580290c2e07145b44029a5262b145b7802922861fc43dc827716d207441db8b6a805309dc5b48029053a04d2014c1d116d62dbc014898e826b04e417a833103a22dac5b7827716d2151c30187b70fea30f40e9834f0e8a20f4067c0dd0852033a068c149069d020e30e85b90a82) (q (ReplayFast.packedGroup 6 0x64c29181410fbe1ee453180b10a86181c0d180cb24d5068e52e8141060249ac17092c12842142493393130d45064e29181410fbe1ee453180b10a86181c0c986b714c9064e27292c0831f09dc058414b89f60c0209ed207060102c6058855d016b1a7c0ce40b19d3202d411c80b110e613146e340b192a220649be80b1060102d68028873097a25e2058d2ef016a04f40588f92827b171c092c6b7150502d64a8881905fa25e400e859d02820b84956850901760d2435188730676116c34e8193218a26aa058c819200a07f443940278aba0bd468882fd0186063c342869f0d6e0064058833d14ca009c109913514aa0df41919292804f0bd417e80c30d6e1a7c19e82df0d0a173c35087dd0e760cac1ab8a69150e0bec117802681630bd417e86b716361a142e782f50d3e344417e80c30d6e1a843ef8019031e2c345248a2904324a4c17f8664804f38346f682712421003e007803d004e40140a54065965640e2007c0b5004e0514802800f02fa019408e80b1073e3fcc68984a9254611ac7c440b18d3e003c2fa83e480cb28dc6c7400f8d3e02d42ce9005001e051417a848902a638bc55081a3023a3abc2fa8daf1bf6070c09e86f72991009e34f8019200a051405a83190d3a02c403282e1004e06240638bcb023a09cc6804065816a1a740a288970d3e40140588319231631dc04c812521920194123916080cb4ec40718065007a3bdc8c789b4824b09b400a40b19b1e48ac746921b02fa02c402587c523ca034c8644027817a049401340b5816a07140a281d103da225c180869d028249ac960900505c2499c9a785051bae28cc0a0895124d609dc19d8da3297a396a0e8c1c5016a31340eb8145200a07420ebc1c5028202d40eb81f904ee396a0fcc0b524d5075e80280b5057a075c1d684c91241075e47f84c91201071668880b5816a047c0f482d501864b940dbc277139d02d605a84c91e3600a205acf1b03d22d8c0e281b7016a0e6c266803c816b07140f48f1b16c6051405a830108be075c28284a883af0b840a086a3172907160e281b7024a33f20e8c14b007a3fcc1cf8d06838b07a40f380271d3d06de0f48e9e836b44bc180417986ee00f201fc03f036d05ce61f8bfd051629020aec4b50079056e01583f0829b4734180414383ae4eca09bc5b70b59048e5b5827318d104867398e7109ce378208cc179230102e60be81590285027665e84e719cd026e38283dd0079020e03686b301362d345bd808308962dca04dca5906860d1450a88551245020e35a806d94b236045be806d01064bd4453406d80da00f41af8b7c80db2df404188a71b164bd46c58b7d01362dd40368a5900522dfc1a18f93142a1f7c3dc8a29169a33e404e409b96fe264447b8a15010b29645be833d16220c3413b8b7b16f2030c60f818b16ed020e0a9869f145a02140418b74810b021452c833d1622062c5bb8a5902821f7c3dc8343142a09dc04d8b78810b02e40428b748173054c34f8a2d01071a7c0414085823e030c34f81331322054c1968add22de02145bb40838106296204ec09d16f1026e20f8b7e81072df404d80c3015a2de40a087df0f3e020c8b5409d84ee4f9a04dcd8b06860c8c50a406d8b3a171c03686b716f5020e10c8990809b020c04d92f50652013404d900525ea121c091847f0ce21a9c79385eb1ea6270204dc04d08fe119c243809b013a1af493588f901710276243809b02f20f94352804c8137121c23f84691d86255c210404da00a026c08c804d013a046404d8340809b0464243804d02e60484a67815a8243026c08c85310106401423b83b102a61adc1ab82b3065615dc7888e631a2213843bd874d0eaa1b3436194bf1cca33641ec826b1cd501362438421009a222408cc09b0106401497a814d090e108419681b506ae3c446f98da902ba227a04dc11901362ae4210809f04f6007204dc119271a121c08d827b0135046608c848702b611fc210827308d2255a08cd0eb200a14a40418119056e04841968c6d03e637e2090cd9704e6288a08cc083018609ec6cb808300da40140a6832d03e611fc44486750482030408c918d090d0466150889c813b3a7c25e88cc8107020c210809d10aa046444440838242020c5054121890e11fc210804d0832184430783fb07ee04648099005164a2704104876711a5046697a8487023211fc09086710cf204dc74b827b04ea10da09bc47f0cf219d4338848721d604dc0b98245118e10620b9cd9310f504de0f780b9a5ea40144ba842081074e340ad400f8d3e003c19740658cee325c1cb8362802b19d4454400f81061a7c03a817b02f205cc243800f002a019405c827700323ea409940b985c21adc13b8137199e09ec1184065890e0194254833d005212dc5884065890e01dc28280650d6e2ca464680b927f50196282806502821f747598a07067a2c5c58f916f187a2c62032c69f0aba141403283db0bea154492d869b02821f94392859d043209a4965822f1f2a2f4200ac00f010605ec0bc848700ee01d403281410fca1c942ce869f07b2418400a853d0d6e141421f8019030a325c13b925b038a0864134822f25962f443f686150692515c78283ae838b41844e74015a0c2167400a8225038a258c264895f12d107167168d5f1bce11ec29c8b62802b09dc594839b1c2d003e0bd800f025e) (ReplayFast.packedGroup 6 0x1adc8b0801f01c6078a00fc0d1000e02c4005801f0ab245842ab869f00321adc11285f9014e003c0978cc311dd007e058800b01a2047c34f801905c2001c092801f22c204d430a86350c66048c16483490122038c9ca811d0bb104d6068811f05c2001c058812522c2002c34f80190d6e08940a087df0f1217e4053800f0c260f9c7b5812f26d60cec0718301246608dc0c38e4509e23162097c021157e0d7438a8f151975049600580d1023e1a7c00c86b705c2003c13d823103c5048e0078eb5173d0346003800b0d3e152c9f88190819f463c7678308816b30f42248505089e00f2058cd03001502b61cd83dc809f28741608ba2800f013c05880b50162013c00783510016001c646816a800f02c40278225009e003c0588007015a0d440058d8f019e095c2f4947728aa19c454e89fa819f02c40914007801e013c00380b113f5001e0058279000e02c4027800f015a0d44053869f044a0cac00c86310bd251dc32f9563198d030e598834b160102b605682e101a102b602780b102d602b4027800b0d6e1a6c2a8867b294e0f9c22d81410fbe1e2400780c30b42033c1804123809e05aa058c0b100150346007804f139d033e11b84e88187003c47a40ad801602b4058c04f001e06da056c00b0aa2013c8c1869b0cf6116c34f80ad033a003c94140ad801615441808141009e003c4338b9e809f002c2a880ad03161a6c610804f00a602c49a4867b230624f486b8e091f52012c04d40b1815a062c005916f0aa219e417080b1192e0e8c9fd803d09b2227a058c2e125022062027c00b0aa202c42b9804f084102c600580ad031604cc610855101620b8c64b8ead06e502c610184b0815b45bc08f40ab8056007c01689a6801702ac34f800b016202b450580111d3e17bc0a440ad8156002c0588045141502ae00592d4811f2154960400b801602c4061808f015604d496540ab8186002c35b81410fbe1ee45d68bb1076e2e9a047c00b25dd005e4da803c8017005c0058950802f002c93580c30162002c0568f93026a396a005c0b10d6e029c047800b002e00f40558a07099a048a055c0c30156307c2248b5514aa04d45fc40ab88922d5a00bc00b0162030c0478053025e088410f81c5002e15ac9bd893d185a11b4730400b81621adc05381250156002c55a86150186033c694818a819f53549628ab48017287c05581250162029c60f80c3143a062c2f3800b248d02ae0478125014e00f406784491421023e053808f0156033ea6a8a168157023c42a80ab014e02b47c987dd1d66033c98a935a819f033c06182f50602144c28889ff034e207c4fa82c3057e0cf406840cf815a3e4c3ee8eb30cfe43c44ff408f8d6e023a058c1a3001e2e7c33f80b1018605043ee8eb305ea003c0538b99108a2e6c0d390f1262a0afc0e980cf0e8a0d3c00789ca81631adc05840bb801e4b92058c0c303ae02c40e8814302820b843ee8eb303ba02ec1809049032e0d24869865c83bb003c5cf40bb8fc2003c28480bb0f164d3c0ee900518020fa462d41dd98620fa45fd41d7801e27120e8c00f1715068e007820a8163003c4e740a7867e029c0d189a50161064e0cb819281e3175c18040b193261adc4cd80b1067e0a1c92d827702821f747598811133e266433f80f0838b088410f8855137a31d4487419386aa3ea20c7c6410d7103c698a90f1034e074c14e80f08163030c19f80a784ee496a007c0b1001e326c0e2859d02821f7c3cf8193001e363c10981d0801f075c05381c50282003c0c78465060202c418887df0f721f74231845b03ba150c49241dd9a4a298c17680830d0619b20ebc18f001e02c418881c502821f7c3cf859d03ba09740848486838b003c0c780b101860c44688418f88fe003a053c1ed0326029c0c780c302821f840e281fb16b9072e37d867a838b064c0c78b56814f064c5ac800f200a064c35b8b51097a020a013c4651539003e00780b1018609dc0538193001e2b64013898c814f003c06180b104ee003c68882fd023e1a7c0e281cb06fa12dc8c381d709a20cf403683610d421f7c2b081091b22223c48181e9014e1b3a0e5c00f0395071600781c50395075e17e86b705c907160078d1105fa0df48c384b70d6e047c34f92cb140e364433f85c70d4213443ef889f145215840f48a4d021206e448180a79e762c22007c193016215742ce81410fbe1e7c3ba81c50052075c05381f9045612dc65884d105e209dc44f800f149907e6053818f03db064c0a340a7832607140a08029014e1f845ab8b5903f607b2053c1410fbe1e7c2ce82550cc2029a0f6c1c50052064c2ae84d11ba2003c45b41d7838a1a7c01481930aba12dc268806d001e4872053c1410fbe16741be8a29014d071635b859d02821f7c3cf81c50426064c0148cb10b3a05043ef879f22d602c4755827716ad071635b80b10326363c0a087e11d560cc4170827703da071452e8a6303ae13240fc90e5060107e60a087df0f72268494f41d78fbe1ee453f942109660c044d08a80838b19fc0148b1d038a3fec2a181d683db00a40e28b5c83af02c45ab8277161907160a087df0b3a28a45384193832602c40e28c9a8327064c0e2852302821f7c3cf859d03a345ac9614193838a367c0e28193031e49aa0e2c8550161064e2918a630b3a064c5328abb14d1068e802812e8327))))) (q (q (q (ReplayFast.packedGroup 6 0x6600880b5037602ec0f5801881770cec1378679177e06240db40b58022026404980b5031228fa05ac00f036e05bc0694019802206245e4401190aa095c0f1827701a200640b980b50d72004413f91b9067609bc33c86730cee06740db83e725b6141456490b7039e1edc05d83ff0fea1a2c86f401984ee21540a080b504ae078c068812f0022006412483e9023d092607191b90a8642dc05d8249005104be097864b0d7107ee17880e28283061c42a811f016a095c0f1827701a2150c0fd83e909da2f645f182c70281095e186885504ca095a134c12f0c3202d2132c11f025e45bc15c425784ae0c3413b80d110aa09860e7818b023e151c05a8e0f02020982131c1a3020202d212bc30d02e6095c35c81890a7606ec0498a3e803f0fa4080801f15910986014825ba00a020a12bc173036a003c0db867506de24f42b941b582e606d212ac41720ee3e643f74251817e32820f6c0f90c32029a05bccf113aa32fa042c5cb03da02dc16c8084848f36242738dac84870ec4229406b876201aa120c3b1071908de1d8838a807b0ee401e423187aa00f2115c3cd007908a61e8803c843f0f1c01e421d889a00f2106c3d3007907f6271852e83cf138c23a41d189c614aa0e5c4e30815068627181a0836f13f418041b589fe0c020cec501060106662818300832f0fd4180419587fa0c020c7c3f906010626290830082eb06641804173832e0c020b7c4710601057e239830082ab11ac1804139a2663aa2066c0cd02aa162a09ac16f0fb5049e4718dc0824b12ec01e410da1d60c02080c5470d0e057c1f4845f0f7642d45678a9480331adc00c40cb8a0a14240da406d87b6350c01e405387ca005a022c447007900fe22f88b8802300441488337008a00fa028c95d0241004613b86b70022052400c928c807f06ec0a44011866e01140088d41029100460a4805104ee034400881e304e60cdc35b8045069200fc14b8093013200640298da30cbe18545de86371e2634340e787bb0f6e04d418087a10fea2eec0d381b71001014ea3b832b1ea2014a028c277002209cc022814900da00fe149822900a200fa036c14904ee09cc19b82b10d6e0a5c04c801103c603445fb8657020214146868927088a0e6c0c7404581c6011416682cf038a031c15d83490d6e1f8c18681e304ee006406585b7026a014c01484b30ba216f4036803d2656073a065c30d03c6034400c80b5026a014c01484b3043209440368933045e073c9468637153501160e28045065e01140658337222e0522065c10d06a61adc0228305060e052406581e301262f1413b81b1013207dc068801902f609cc946826507ca195c08085051a1a063a086c32b0089032e18685ed0195011602281c481973fac32f404582920ac435b804503ee038413b8333206e215408f80cb1de62a9c44d91828197249c69a404584ee1adc0f3830d19fa2b4c42a804501a20064065810d247e0c040928127031e3a041f48138824f0e6c91a4125807a06441e98cda821b078c2828bbd087e099c080cc13039e2fac05a40cb84660fca022c8550d6e51ac67e8ad305c20c340f181750fd2121c0228075019604042f481cf123e195c7d8827322c208c4000859f05120432080c3db01970f640804045807a064444a83b90d3a3ca40c48e6f00ba43fa00cd005003207140658529124e4eca013c195060100660e290050032075c068804503c6150c05a80e30176020c16e8027060206742874027a00a009a00cd005024a0714013818f023e04d40e884470032073a092c1c5008a03440f1854302e64014170802706024e3c0c7852908c2049405a811f033a07443448e0f20de073c30a82ef0d36233c6c18d1d0395049618080d1024e04940fdc78d07d243620b9d00500d901162f78044800f001c0b941f9800e0a2a0f6c0071669078e0038b9c83bb001c45a41d7800e098a0e9c00705510746003828c824f001c09341cf800e2e920e2c007259906de00389fc834f001c5ff41a3800e2db20cec0071875064e003887e8323001c4ef418f800e0ada0c5c007058905ae003937082c3001c9744149800e4aaa0a1c007184505060038c54826b001c5c9412f800e2eba092c0071511048e0038c04823f001c5ad40f9800e305a071c00714cd03460038baa8177001c57540b7800e27ca05ac007176502c60038ca6814f001c60d4091800e311a042c0071399014e003899c803317a401e4015866e4322007d3990601002e10e8260800f001c04880bb00a6087c005854b25023142003c00700324a4a003c0b7001e05043ee8eb301760244058885500a6087c005854b25020064003808514aa364496592970a0a27749cb80150169021600c80f90032003c0a087df0e6602c405d809100a6084c0058293016e192c10f854b2502029c34f8df10212045c17984b725960b6c5288084816f006450386b71d41003e00391610d3e0cac00080a7001e08d400c8161039d003e04880bb000e014c8b0869f06560004149828f00320d5c053800f293e03f47268d3704b639ac2f685fb07b2398c05b8e648177003c00c89ce8123206400cc0b1001600640488133017609dc2a5819301a209ec7d48d87009607ac13e83bb0e6103467d5842081771a7c005818f0123002c13b80ba803f14245b14019801609dc068811f05c21a7c003800f0032) (ReplayFast.packedGroup 6 0x46421080710192039c06f82a7004202a40088007101e082438940a9805e008417380bd00564ccca44827b0501025605f802f012a0ea404d4095805e02fc04a83a7013502560548245004200bc64b80950056349c06380e1017e401404d81a103c604ac075818d02b204e429e857c81d702a479380ea8343073c0638ed1093a4bfa075c09b01d6063624e874281d703840159005004204b40ac81ed1b7902a604a81cf018e038405f802f0056063404d83a7093a166c80281ad05a6068407580a91e4e0ca4a72817c8153038404a80c7035a0b4c075818d005e02fc04d83a7093214f4900802b0042349c05e80a91992184c14041ad805e02fc04d83a701c2063424c853d018e025424e80bd04e606b46998257884208f20d6c959035203040c1857c8343060c11281ac831b074c8ae409583a6457406380bf017a00bc04a818d119e0e9c24e8645160609ec8194095818e074c04a80e5015e00ac0108d27017e06840aa81d1041230bc2d6860f013906860e9802b0042349c01794772619039601580211a4e074c05f802f041e039204ac1d30056008469380bf005e0254072c3a7261a0634a3b4095805e038404a81550056068406380210022074c05f80bd005600843228260812b02fc0dd809501360e9c24c8391013a0552070c0bf04ae00bc07083a7200a02bc05e80c701ca1912132c2a71031098e0d5831319d5039613d8e9f062600a2070c02f017e095c1d480c701c2039407482630b36073c132419183222e52132c0af03521084153822523920452131c02f017e095c77783a900560084130cc2f119e51da12bc0e501350926124850916e5092628388bc846708744cd413786ae372c2e48136846333ac1898dca845f40146c983ae800f4dd400340338066001a02dc05b000d07060e08006835706ac00340038006001a0d2c1a5000d08b66408006845729dc003421f845a001a0fecca9000d07ee35e800683f34ce400341eda94a001a0f5cd53000d07a687d800683cf3b5c00341e3864e001a0eec697000d075e34a800683a71a4c00341cf8bca001a0e5c5eb000d07162f8800680731a9c003401b84b2035401c801b13c906f60c38ea302e506de733827e836b132c01440259cce00920d7cf9102e506a63528006834f02bc52e41a384322e7a0cfc47b0051033e0678224832f11043234193868e0c3c5b14191843a2fca0c5c0070d6602040d44161800e000c19381451902283448f89528217042c0b041898d0e1a245bb416f82e60cec33c819c816f0d3452e409d816e05b4118821f013905b6118821f19d102de05b822b141105ae003833d162a264c34a8d53000617ac5c58b8d04323df40448349045e08d49178ae082c307cc4978cb282bf30dc003415b8052020c2598992829325fc4c084b312f9050e6d8848f1d11050600091d1091e353209bcb7715f6314c62b81e5138d04be28384b3125a3a22091c6dd15d1047e3548e54823732e466e8055020b12445bb40f9807627b44f440f199b2388412f8e4c81c706bc0f940d1841e4cca063c6b3000d02ee669822b1c9d02d631f8185202d02c6022821d16b102be35a8006815b3c8411940a7a1ae006492c819c800f001c0a440978a0a1424078409388ba05b200cc0190339024614b80d9012e05d40af80c7032e0672042c195083101461068814800f001c0e24019a5c206da008c02b005e2a42007c6750c220672003c161001e401400381730122003c0089005000e05cc0c386b704ae078c13b80d10a86215402887bf0f6e1e3c3fa8ebb0246029c62480f8801f001c0b9827701a2003c12b81e30a86001c0b9818700221adc0d182690bbe42d4057811e801f117c014400780221adc12b81e3001e001c8dc833b04ee0b6c17480d10a86215402887bb0eee024c8028085003206e2049c1d70f7a02462308082810b07a480382db0a7628cc0b581d70f79006608481a308be02c2003c0110032001c29d8d40800f004400c80ad04ae078c13b80d10a861adc282800f010a116c1398051164a1efc003878f13b2047a042c011003202b412b81e304ee03442a186b70a0a0d240078085005a024c60480e3033e01440ee87bb0f6e1ddc3fa80b50cc6117c3578090816b001c08780b188fa047a056c35d0e2a0ccc0f593331b4610fc04d408580221adc12b801904ee322c2828349001e078c069847f010a4ccc569835b0ce619dc0fe82b514960984068408581a2150c23c81cf0316014435887bb0162069c3d0858e8033006423f80848127046c0ad408590aa02140d1825703c60df408f40858022095c00786b703c609dc068854300a21eec3d08777225a07eca00802880a3180c69281ec803319e413b80d10cea19c41a4800f00221adc12b81e32666215400c809308da41cc23380ad010a18540f681f90b6a0df4028408583c603442a186030f761edc3d087f5016a069c0c98c490246050c04294cc816b048496b8303026d02b606881e3039e062c08281d310b61e740d385ba8127003c13b801110aa006435b825701a209cc05680990126034c5928bc91d6e07a405a81cf0316098c08f40b5816a06441ce83db20263a52056c6750ce206ec0de81eb03d22f2468e80fb18de079c0568191016b0cbc090401986de072a007c01110aa02d40dd81bd03d200640da800f027a51b413b92db0135)) (q (ReplayFast.packedGroup 6 0x1c4143804503fa02ac0578021132a02f44c982130112016404340bd99fe16a44c9844b131901c602281fd015601c2022c045002501c61128eb8808b02ac0f580af018e075c802918f0842011414b82a7019e3fbc0258bb70ad602f403882851a1e00b41158339037632bc6a880c880e3031c055918f008a0a5c7f780cf045a311405f80bd03d615ac15682a70842075c13b90d106b233247b593b10cf6081c1754045a00a0114112804b000a088a022c0c7015e01148c7842100e2034409980e0808b011408ac2b91721038608a82150532388a068c0af141502ae06380ab0197004c059cef525bd02ae08c80e101960344000823503fa07ec06380af200a00845cd8ae90052299419a80ab01661e74926810b266e281c3c381bc8233038406380e7815e2e42070c0cb01a20aec057802122021f347598c3d0a6603760b58a5c8197034415d81eb0b6e031c05780211336187432a87cd1d66496c67f8993019630f2068c1fb132e07f40fd8b97018e07ec5d181fb14c207ec0578021043236440b590050052031c1698021099622bc0598ae504ee1a2c5d080358a6625aa010c99f004203740fd803522c200045d380af200a2e5411a8aed016622dc2658b6e81674ec49fa8f9c806b031c5d880dd015e0382010c02103ce072c0578009200a4e745ca4021974e008401c81dd133e51dc000823515d9008605980dd038a0344063899f22c2000411a8035018a02f40738aed015e07c403a80210c5a2f242d393b10636094c5ca8f211f164ad2010c99f000208d457681dd1af602bc0628e8d0f8a325c9808f29205214b401091d081cf026c059c0dd038a0344063899f22c2000411a8035018a0f648e48e8d075e02bc5ca853903be446c69c885501663ca46b281ec81bb037400940e58922310201ad161133e000411a8035007207745764035806a031c06e80af172a2ec422581c501a2023c5ae40e181062e54259844b005201345ae40dda31e031c0578421032102ee0578008806b267c66591c9006a031c0cb826704fa022e0e28fb0806b267c8e48ccb000208d40308055018e037466980bb038a3a34727842b0116034414380348117267c0008235075e075c0578b950a7214cc6f58e55178a128421087c1016500d621f84391caa394c2998ecb006a0954273815302ca34c46ed808b1ac50376000899f04b22bb405781dd0ca2320c2998cdf02ce1f0202ac00100c201542c191c481a30894076818a81732ddc0ed84b3125902d600481fb018e395405c86511336185432782591d0e337c1ec91d11ce6104460a40a98012031c0fd80a9016a034401588c11d09034674487e71d0103360fd9160816b017405480b5001207ec0638651174600240fd85830173458400040b59ca6230472a40a980ba017e246808280bb394400480c700ba194c3288e7d1cfe072c0158e7b0a662d443f380a880bb394406e8009018e01742998e7b154e3794296805f015a108c73f8e7903f602a41218c150ed61d8c1f78625183102a673c84111cdd01760638b908013004c06380a90452002401e8299231e39bc7278ee3196e34d402e86511806049460740a98026463c05a803d015102d6771841a81530a6473740a5891a3be2050c21b143502560e2800a80ff02d489f407d849a093c0178c7c80bb0a6473b40518a7237e2015cf2121d100862998b9480270a641068cda801b39b40a18c40800b02bc006802f00fe4f24010800505ce08145e78051075203141ad824f018e3bd41188e9f1c02004c0728232800b0144006802f00fe0ea4062835b0756075c0638ef5000a008403e854f005619ec8ca805d04e602bc0ae812d03ea05f405c83290175017603f800d1ed60014a678021018e1064052805c80ff073c4054051801a0014010807d0a9e00bc01581dd192e02540fc8571015e080433d8051119e4c346c68441064a07dc6d1823a80a302541008021005e325c006854f0756014403f4095804200bc64b800d0a9e073c1d58051041201fa028c00d004200bc64b83a9075602bc0e081dd000a00ac724930904e609fc24e820f02c2028403e812b03ee0564028886c80ff0774192849d0cf500465438a68801b0014010807d01350016063809501ce0014010800d0152037c153802f192e004405f807f019a0c5c79483a6819b02bc07380cd01a200f472840d182723be2066c1dd028a28c2054c1e300fd0016070809501be0464008819501a202bc05480cd000a063401e85390272058c68b8a5d16c6070ca65941a81530464017802105ce02bc00680bf07520e9c2cb815504e602a2068c02f00420b9c015815103ae06fc068915c832b00ac01080af025a40dc0ae40cd815e00440c68539027200f414c8dbb1af2070c066418d81c20a6401e8e0482bb00bc01081b6827305740928b628233025406f80e704c903ae4cd8987123503961318e0c80bb02bc12b400d817e00bc08c80e501d60254010807f03c640dc0158011001a037c07380e1017e02f401781d31a4e02bc0df82a7033601b41d3805d185e19141318d1f1d3e38043e1831503a2065406440e581d60254010807f03c600ac008800d01be038401782e70272074c693867b037e03949994139805e02fc08cc3a900d903ae05f802f03d60e9c036401180220432064c937008a087449d4011812a02bc06f847f090e) (q (ReplayFast.packedGroup 6 0x840c0810904ee04dc0218ccb239203f49d081c504262a1c46f8c4104ba1fc44294043830606040a99079130e33646d48e4d1bbe3994734829b01aa1e5a011c0af008600140048045075e008c016822f001a031c01080490a5a4fa402588d52441012e010812b00ed01260028043001201141d7822f001a004c00e815b008f332c8e481c51d190116021800d0026031c00e80bf1dea10fc1ca80af008a011c0fb8181022e047406980c7001200143d9801d000221541858d3500b5011e002922101821f2c29988aa808b0004002802103ea488401880c10f96077ca3388aa8087003400980c7003a000400480050086011413b80470096012408d404b80ae02fc023801d0012004c022800d000a10ec0578de502de000400281f5244200c402581de80af02bc023801d0012004c02282770002010c00680c7000a046c2968048809701540ec4049804201240308259023d011e00680c71dea011c5f44049800a008401d81430105011e0638ef5000a03a491080c1015e001429680511155003606380b3001901160638001000a00840218c41293e261c07b8141046a0714282812311bd010e0028da928520414732400d815e004c04383d9000a010c00680a900ba0f9c024901301be011c051808b009601146f2819c808b0f9c00281990242091c2088044809700140249013008e003406f80a3011633cc80881b88093012c14b404589222d32006c4210026021c42a8049000a0f64063804b003a0004004804700ea01c4006826f04ee011402b9277000a14cc09791d116ed015e20c818f012101166f2805708320e4c0c78bf0801b00141ab800d1bca0214022400d86ae001401093e9001a040c09b85331cf636b472a84912aa101c600280c7001200ac31f862d04ee31340288136808b01140384075a026010c0098087038a01d400290e70ce64ccc0f44075801210648ae80750cf618449484075800a2342021c0490026021c1ec80c70096002400e80210ce219d433c82972026037c0238075083221548cd87e7011a0d5c04a80a1008601e2050c357000a031c01080ad27d204dc93f853308f60be456d4095a75204b2046c26f01b209cc0fa81c901f605fa03ac04b052e011c06f90130cf201240028013018e021c1ec81c5003a002405180752666022e873872d036605fa03ac00501520f9c02e867500420d5c03a862f28fe04dc2998e7305f210440a48af102462bca03ac357000a008431f803d008a38346798043202206ac6ac93aa80930014009808707b2031c0258009050e013423f810d090e0174338867508ce37947bb8cf3009231bc6ad827506ae01d431f8044810f012c00e8005007202bc7a8867108fe056a025c04b007219bc10194788097012c045801280f34fa403bc19f24fd016e02d83570556246a03ac005052a14e409b4013800a004c06380b30175002606381e70396032c05781e7039600140044071807a008473f8e511c4a3994677825f0432337446f81c5231d011601e80050042011467780711c4203c410c8095231d01c6a4f8c4107121874312848b038a030c41a8b04808b001473680e51b6100f6010803b00890076002947703ba02bc01c80c722c2072c2cd800928e2099a002c01d019a01dc002822d044a00f2002c075003a07ac0639005049600142fb403d80ee01c400e81eb018e165411682d3007a39fc7288e250ca2028203bc075003a07ac0639161039601dc908831e80ef01c41334075855e0072038c01d03c207aa028c53300a101164c38e6c806303040c18876803b07ac06380af03ae01140fd807107b2021c000801d0fd2206c190805a803b01c40229005018e02bc043808d000207ec00e8aa100b5007680280c7015e01c4043808d000207ac02283d903f602ac00e8031034a016e067899a806301140389005018e02bc043808d00ee07ac1ec81d700f206cc40d83212666281a00ec07500ee075c0df8421037601e408b805b0952333c256803109e613d4153862f00390236a35901314be042a043c1eb008a01c41ec80af200a021ca358129202612240468539019102366fa8d551bee348c23d808c810f01140f5807107b2021c794867927f5021e043804500e201dc0fd80ab018e02bc0108001011202f4064844b0a6614e436e80d10ca2094c5aa8e2b0fce1062068ce191bd6085c28682191eee07d40938a84817b07ec0fe80dc811302bc4c9833f0896263442a8cfe810f01c4022807503fa3ec2038c04503fa07ec05580c700e2021c8e480011d1a02f404480cf01a203765cb823515c503460fd8021019214cc36e864910aa112c5aa40cf95d208d45d140bd808a07f40558087239248ac03880af018e401488e80bd019e042c04f89ad037d033e02281fd019e22b40fe80af171607f480284cb16c9033e05580872392401402281fd245644740fd8021019214cc36e80cf200e089c45740bd8156021c8e49005008a07f4915911d03f6031c057802101ba02f406880c9200e14cc11386dd115d037606e8c731866132c47840dd96d622cc26580b714ba01bc60740d1810e011401080bd019214cc36e80cf8156021c8e49005008a07f4915911d03f602bc0eb86491b224c6c00a922e819302bc06e8020817b07f4057900516ca2e2c0fe84cb08962322044cf29028a08fc64b4087808a07ec4cb80c71336) (ReplayFast.packedGroup 6 0x86415c8db30056404c77f86e3001602bc063932d1e2d00ae00583e48047004c010c0af1156112c451401d802e40145ba8013115a02bc25f8b8a802f004c005821f18e2005a00dcae9002622ca00cc0190c3a031c53240198686189430e80c71752288413b92d2802b132c05b400182f60002009c1e30001002e0d48000800b00040d48001015e004c005800502f60f94933831324ed002e000801302ee121a002c0c711aa0014a3b8001002605dc0058171003206c404c931f002a074c063894b0b590066000801303a605c40bb931f018e0014a3b80150b5a15242a9806d0002004c0bd83e50002074c005829700263a340029477018e05c40bb931f002a16b433a817b015e215400c83a519fa09bc11e4019a5b6410c0a5801916c62e545a8824902f205b474e4019824a0c4c5af401583a61544762401380020ca4002c001002a02bc0f181f30026001200ac0010016078c05780c703e6215400981930af9004e00080af03c64e9c0f9800b0026031c6ca847f200a074c33c8311086201ca009c0010016074c06380af03c607cc6ca93a722364dbc33d8db3164a0c4432288ce8017002c00984871eee0f92009c015001608e49ae8012802b000400582390651002e562800b002a132c6e34015815e25e2005c0af12f24bdc00080c7015e05ec00a924707c6002c1ce852d02ee05c40a980188017002c77c4019818e0b4c00c8b7f096628d200cc0830a1633546d28d690966035c01b80ef02261bac0354015818e000405782d30cb2006400d899b002a3bea00dc21d26590066106822919ad00561898978800b00141f24013800202bc0f193a7200a14b424380e3027a01b4771809c801f0ca4000400d85ba1a2c2de83350a8208d4049879d0106075c098400b896600a2004c1730031001680981291dc9000600080050012031c0f381cb05a602ea004c013015e0024019800d0002031c005833f00022a0c000822525ca000416980210dba013c70c82170a190036063800105a6001403e800d075e3cbc19f8f5107b24722006c441087e2b4c01980010042089451e81028013031c0ee8039038a00241ec8001044a0b4c8b08eb8801300040ee8039038a089405780c70012002c0178a3d1c4d002e0008225000a0b4c29982d11c4a029470c4009815e0004505800103ba031c169800500120b84005800d22c20c74190860d0ee2005404d8419026a2542006c2e1018a0774057800504f6092c18e84450c26379400a800e801702bc002802280130314057800105a60014004821105960f9c05440099c9207740009161087a4c04033831480030014010801d00120bd40ee80af000200e406385b7002607ec0e28189001a108c77a800b0c2a1104221863f0bfe006c054805d06ca017c3558e550fe21fcc14d879f0056122c13b8feb063a0b6c3de857f03fe01ec120402b86ca2ddc11b857f0eae1d743b18f3f104a27942b28b748037002c006843d0831002e00981fb000a002c282801b0062270200dc00b0a0a031c0068ef5000a02bc00d80a907ce111200dc00b00120774063800d1dea004c0fd8005015e00e400e800100421ecc1ec85330056006c742806119c639dc0e38eca80570034004801d04a209dc72480668037076c30e8c7e801700240ee80c7001a3bd400981fb007202bc002800b0f660f6421f8e811d12270405a400b815e00140058e891bca043400481dd001a00f4724800b1d1209dc21d8005003a0b8419084191d0a02bc6f2801b0fd233cc73b814d082223f200dc00903ba031c0068ef51cb200f41a48021000a004c0fd8189007207142db801d000202bc17a802d19c6006c015400b801207740108005002607ec0c4803d06921abc3f8800d1c9200e40e285b7018e010c02682770076002c677892d043217744b2404380120774063800d1dea108c01c8013038a07ec2db8005015e00740008021015201741b28583016a09046f282770eae00ec0058cef0ec6480c4b2403d80120774063800d1dea0314057801d000a48bc98080672b02184c011c3e707ee02a2006c00d004600bc018c0090026077401c83d903f60014057801d000200c448f87130dc200f48e88e7b020a36b201ec5331d3d00c6004801303ba00e41ec81fb003a000402c8005015e1fa4679848700a229745b1803108f6043c0888e6f1cee37d473984330546036c07a40319ae235d46b7848d0b062dda017c0af000a14b2011c01303f6031c316400d801a008c04d402d802607ec0638005015e0074000806100aa02e2015c99b132a20bc4d94023802607ec06380af003a001401087b300fe0ebc1b58047030a14b44c9803b02961424744400d8012077401c8013038a07ec063800501360ebc9ab802f030a3a34170881d1b7d002600e80050002004c063800d0046439c876800908463bd40a7905702a2054c07f833b0056261c66c8ddf1c9a35b414d80d5006e03cc0e68e69088603aa015d1c9199607149154009800a008c0a7802b21da008c00680c700120074002862d006200b41eb83af11aa010c01e898704e22f140834043800203f402a949e806300140a8402ba1da001401190e711a20cea011d0ed001a031c00e8001001200140119465015e00ac021888b006203043e581df0a6a22aa021c0050012008c00980c7015e00ac31f807f28ca1854006801d0002)))) (q (q (ReplayFast.packedGroup 5 0x1574547800d11062d62006ca07151e007400b899b15060024009855d004651dc0eb853100023a34915800d1746001459580251f7230ba00ac0150035000e00182248013005400d8009151e2e6c0078017002600040af88050442266c00e8a0704ee2d645d1863f1752006411a8e4b1376007c0808b6a803f009c053400990aa2a3a000c00115062a3c42a800f004200045478a83140e09dc00e8b9b195a15bc0578ba916b22e8c33a854d0032007c0044021801e00045478a83140e09dc00b899b16d60074009802104322ba45d4868b05ba150c42a8b59001a01bc90b8ba302121e740028ad7029900860008a64800f112c0a34001801e022400e8017002600a4019855d0b960004169881912a200841a18007007202bc4bc84b30626020c04b86dd143a51dc0164039801e157451e8343005228441be8e2c8003000442a800f005200cc00e8089007200ec1be85cb15be298c10c8e2c8077172c52a8b570432186469d4039807209dc0a34039801e02bc04480330b9600a400b801306fa09dc1ab8e8f006f112c6e54001a4d6022401985cb003a005c00980af04ee00049618d3d0fea00dc10c92a724ea379c29b9328806f4b0c00e80170026291452e8533265100ce0198575041500ce01b80330112007400b8013007221545a94039a17a32b442a8b5716aa0a9456c4037a5ca20644a890bd000d00ce044844b0066170c0578b8d195a2e2a019c089003a005c00980af17162b8485e8cad171e05a45c6402f8c323512016c01700820e7c6d54021947a27d40348e1e8007000c1894001802e004c00287e31a7200044eb401d94d22ec4057802d002e267c0098021174e074c002802f0b9600745ca92b7259600cc4bb8a4704ee51dc08b813e8067112c5ae4031802e3a340098977013e291c854802505ae0a9a017c02d173d00860168021133e170c00e81a3133e00bc3d5860b175a09dc965402f8f3e492c5cf401d81020072016c0af001e2e540168003005212cc5bf402d959a023c0c84021802e004c5764017802a371c0108855002d008600a8021002a22ca00bc015111e0d144368015801e005c0578015005100ae0078028802f003c00b80af036a2972011c4b30105005e057800f0052132c4bc800f0052264c93a8017171601bc42a8b50802f003c93a802910aa12e40418003002d00760768f16802f02c408a8b50801f005c00e801703de003a00ec239001d005e00b804d002604ec0058052802f007400b80c7200a2dea00ec01d018e005c05784bf1721007600b82f5018e006a00bc02304b602bc00b84bf1325005e011825b097e00742e580170026002c0578a5d16a2) (q (ReplayFast.packedGroup 4 0xd0c0018a1d04420d144958023a7ca0092001c00f0052005c0098001100a00840578007003a00242e18019046a392c31f946504ee38cc982800309663be2010c01700120074000800700260d5c0578e9f0042008c01b82aa8047001c14194f68043003c19e801315aa496c94981e929ee24640f282f7000a057c58b85cb004600846a04023962e2c341be8e8e803f4a9c9618649054a33fa003c007034d004600083e50406551a003c0090002084c00e80170026001c4a8926b19fe29143458011004e192401786ad0fe21e7c0af820b0b9645ac2b192c3043a14fc13d94de8023001c935895100020d2400f822100224f945f8401f803a005c0098007148a1a2c67f926b12a200240008213041609dc01a92c28023001c00b8013148a0074004800127ca003c4a8818724d6499c49e817504ee142475192c30f1e1fdc99440078a620004003822520c2282a003c009003a005c009801f24b600440138d91000a008c6a08006804f07945224023800a057c00b8013003e00440f4835724b6002400089cf0b9600860ab8e9309ea019200fc01d0012005c009802b003e061c0b98ea30a121e3c3fb802f0d561a2c522401f8002005c0ea801b84060d5400ac01321da3412004c00914c900360c381ae8013003c5b580e7000200540318a830012) (ReplayFast.packedGroup 3 0x4c2e186871c9608d40148ae1001a4a9a008c0050002000c11280210012007400c861904ee2e82002c00f015e00041098029000a008400b8003044a3a340088b8b24ee006c0188173030e2d4401f8277171d004600480110439003600d8173030e142495f8ea28007057c0078021015e001c00e80090006007c1a181e5005228745c6827717420d14495800d10aa2d545eb80a6803f00940018021015e001c00e8009002e004c2e1801924f21fd457086c52696112c5028ad904ee215400f4003802e004c1a4800315fe005c00980af0042001c0008221068a008c4894025802e004c57240038692008405780070002))) (q (ReplayFast.packedGroup 2 0x33fc0038e8d002226044c1897d0d0e0032008c00f0d1600a40068992800f005c000800319fe00840038c6b04424f9400a400780060cfa002c003004209dc19f400380420004001822504ee003c008801700260004002880500063a3401080af000e0074004863f003219240148ae5171a1a2c0064019801e) (q (ReplayFast.packedGroup 1 0x140018021015e00740048001002e001c19f815f1d1a004430c82771331001e00b8003002625ea002c00f00060084057801d0002005c009800501f2) (ReplayFast.packedGroup 0 0x31c005800319fe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34480 : (runProg 6 (evenMask 217) (s34480,get4 s34480 0) p34480).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4201 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4593 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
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
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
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
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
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
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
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
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h32 h40 h44 h64 h79 h84 h85 h90 h96 h98 h104 h108 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u21 := (R u85 Z1023 85)
  have u94 := (R u30 Z1500 30)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u69 := (R u85 (R u71 (R u65 Z232 65) 71) 85)
  have good : Claims4 f s34480 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4002,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z840 65),(R Z5205 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1911,Z5719,Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z7458,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z192 u84 84),(R (R Z4771 u32 32) u96 96),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u85 (R Z1073 u69 69) 85),(R Z5364 u90 90),(R u85 (R Z1073 u69 69) 85),(R u85 (R Z1073 u69 69) 85)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z5848,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7756 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4930,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z5496,Z1370,Z1370⟩,⟨(R (R Z2346 u110 110) u125 125),Z6892,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3443⟩,⟨⟨(R Z596 u108 108),(R Z5095 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1735,(R (R Z5625 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2630,Z7157,Z2630,Z2630⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4202 u32 32) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z909,(R (R Z5244 u32 32) u96 96),Z909,Z909⟩,⟨(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),Z5756,(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1976 u98 98) u104 104) u110 110) u118 118)⟩,⟨Z2832,(R Z7522 u28 28),Z2832,Z2832⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z4826 u32 32) u96 96),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u7 Z1146 7),(R Z5386 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2233,(R Z5868 u127 127),Z2233,Z2233⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7831,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z481,(R (R Z4981 u32 32) u96 96),Z481,Z481⟩,⟨Z1391,Z5521,Z1391,Z1391⟩,⟨Z2429,Z6935,Z2429,Z2429⟩,Z3508⟩,⟨⟨(R (R Z651 u69 69) u79 79),(R Z5127 u84 84),(R (R Z651 u69 69) u79 79),(R (R Z651 u69 69) u79 79)⟩,⟨Z1803,(R (R Z5643 u32 32) u96 96),Z1803,Z1803⟩,⟨Z2655,(R Z7240 u98 98),Z2655,Z2655⟩,Z3778⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4437 u32 32) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,Z5300,Z943,Z943⟩,⟨(R u71 Z2022 71),(R Z5785 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2873 u127 127),(R Z7596 u28 28),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨(R u71 Z328 71),Z4845,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1195,(R Z5406 u90 90),Z1195,Z1195⟩,⟨(R u44 Z2250 44),(R Z6783 u28 28),(R u44 Z2250 44),(R u44 Z2250 44)⟩,Z3326⟩,⟨⟨Z522,Z5015,Z522,Z522⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5593 u32 32) u96 96),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u57 Z2509 57),(R Z7009 u98 98),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩,⟨⟨(R u7 Z707 7),(R Z5154 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u44 Z1827 44),(R Z5662 u127 127),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2672,(R Z7270 u98 98),Z2672,Z2672⟩,Z3818⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4562,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z983,(R (R (R Z5347 u32 32) u90 90) u96 96),Z983,Z983⟩,⟨(R u57 Z2095 57),(R Z5810 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2939 57),Z7732,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4875 u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1274 121),(R (R Z5436 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2268 44),(R Z6846 u28 28),(R u44 Z2268 44),(R u44 Z2268 44)⟩,Z3385⟩,⟨⟨Z557,(R Z5064 u84 84),Z557,Z557⟩,⟨(R u1 Z1663 1),(R (R Z5609 u32 32) u96 96),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7097 u28 28),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3661⟩,⟨⟨(R Z782 u32 32),(R (R Z5182 u84 84) u127 127),(R Z782 u32 32),(R Z782 u32 32)⟩,⟨(R (R Z1868 u98 98) u108 108),Z5689,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨Z2692,(R (R Z7354 u28 28) u98 98),Z2692,Z2692⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4022,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u85 (R u65 Z849 65) 85),Z5225,(R u85 (R u65 Z849 65) 85),(R u85 (R u65 Z849 65) 85)⟩,⟨(R Z1921 u69 69),Z5730,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2745 u21 21) u61 61),(R Z7466 u98 98),(R (R Z2745 u21 21) u61 61),(R (R Z2745 u21 21) u61 61)⟩⟩,⟨⟨Z268,Z4777,Z268,Z268⟩,⟨(R u30 Z1087 30),(R Z5371 u90 90),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2189,Z5854,Z2189,Z2189⟩,⟨(R u57 Z3030 57),(R Z7767 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z440,(R Z4942 u90 90),Z440,Z440⟩,⟨Z1375,(R Z5508 u127 127),Z1375,Z1375⟩,⟨Z2404,Z6898,Z2404,Z2404⟩,Z3469⟩,⟨⟨Z609,(R Z5113 u84 84),Z609,Z609⟩,⟨Z1773,(R (R (R Z5631 u32 32) u96 96) u127 127),Z1773,Z1773⟩,⟨Z2637,(R Z7178 u28 28),Z2637,Z2637⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4270 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z914 u84 84) u90 90),Z5249,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z5769,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨Z2843,(R Z7529 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4830 u32 32) u96 96),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u71 Z1161 71),(R Z5393 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2237 u108 108),Z6713,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3231⟩,⟨⟨(R Z489 u90 90),(R (R Z4985 u32 32) u96 96),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5542,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2450 u79 79) u127 127),Z6943,(R (R Z2450 u79 79) u127 127),(R (R Z2450 u79 79) u127 127)⟩,Z3534⟩,⟨⟨Z657,(R Z5135 u84 84),Z657,Z657⟩,⟨Z1814,(R (R Z5647 u32 32) u96 96),Z1814,Z1814⟩,⟨Z2659,(R Z7248 u28 28),Z2659,Z2659⟩,Z3784⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4451 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z964 u84 84),(R (R (R Z5327 u32 32) u90 90) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z2042 40),Z5790,(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R Z2877 u127 127),Z7631,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z334,Z4853,Z334,Z334⟩,⟨(R Z1206 u32 32),(R Z5410 u90 90),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u44 Z2254 44),Z6804,(R u44 Z2254 44),(R u44 Z2254 44)⟩,Z3352⟩,⟨⟨(R Z540 u79 79),(R Z5020 u127 127),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1553,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z7034,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),(R Z5159 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u40 Z1831 40),Z5670,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2678,Z7282,Z2678,Z2678⟩,Z3824⟩⟩,⟨⟨⟨Z162,Z4595,Z162,Z162⟩,⟨(R Z994 u28 28),(R (R (R (R Z5351 u32 32) u90 90) u96 96) u127 127),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R u121 Z2119 121),Z5817,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),(R Z7738 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z368 71),Z4884,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 Z1280 121),(R (R Z5440 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6860 u98 98),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3412⟩,⟨⟨Z573,(R Z5070 u84 84),Z573,Z573⟩,⟨(R u65 Z1698 65),(R (R Z5613 u32 32) u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7125,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3689⟩,⟨⟨Z797,(R (R Z5186 u84 84) u127 127),Z797,Z797⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨Z2698,(R Z7413 u28 28),Z2698,Z2698⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4137 u32 32) u84 84) u96 96),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u85 (R u65 Z856 65) 85),(R (R Z5236 u32 32) u96 96),(R u85 (R u65 Z856 65) 85),(R u85 (R u65 Z856 65) 85)⟩,⟨(R u40 Z1925 40),Z5736,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u85 Z2764 85),Z7488,(R u85 Z2764 85),(R u85 Z2764 85)⟩⟩,⟨⟨Z284,(R Z4787 u90 90),Z284,Z284⟩,⟨(R u85 Z1105 85),(R Z5375 u90 90),(R u85 Z1105 85),(R u85 Z1105 85)⟩,⟨(R u44 Z2198 44),(R Z5859 u127 127),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u57 Z3034 57),Z7779,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,(R Z4949 u90 90),Z459,Z459⟩,⟨Z1379,(R (R Z5512 u32 32) u96 96),Z1379,Z1379⟩,⟨Z2415,Z6906,Z2415,Z2415⟩,Z3475⟩,⟨⟨Z625,(R (R (R Z5118 u32 32) u84 84) u96 96),Z625,Z625⟩,⟨Z1790,(R (R Z5635 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2644,(R Z7194 u98 98),Z2644,Z2644⟩,Z3750⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4298 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z922,Z5271,Z922,Z922⟩,⟨(R u7 Z1993 7),Z5775,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2852,(R Z7578 u28 28),Z2852,Z2852⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z4834 u32 32) u96 96),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u85 (R u71 Z1169 71) 85),(R Z5397 u90 90),(R u85 (R u71 Z1169 71) 85),(R u85 (R u71 Z1169 71) 85)⟩,⟨Z2241,Z6732,Z2241,Z2241⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z493,(R (R Z4989 u32 32) u96 96),Z493,Z493⟩,⟨Z1447,Z5574,Z1447,Z1447⟩,⟨Z2454,(R Z6982 u28 28),Z2454,Z2454⟩,Z3551⟩,⟨⟨Z680,(R Z5142 u84 84),Z680,Z680⟩,⟨Z1818,(R (R (R Z5651 u32 32) u96 96) u127 127),Z1818,Z1818⟩,⟨Z2663,(R Z7256 u28 28),Z2663,Z2663⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4467 u32 32) u96 96) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z969,(R Z5335 u90 90),Z969,Z969⟩,⟨(R u40 Z2052 40),Z5798,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R u40 Z2888 40),(R Z7690 u28 28),(R u40 Z2888 40),(R u40 Z2888 40)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4863,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5415 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2258 44),Z6816,(R u44 Z2258 44),(R u44 Z2258 44)⟩,Z3359⟩,⟨⟨(R Z545 u79 79),Z5033,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1579,(R (R Z5601 u32 32) u96 96),Z1579,Z1579⟩,⟨(R u121 Z2544 121),(R Z7058 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3637⟩,⟨⟨(R u7 Z723 7),(R Z5173 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u44 (R u40 Z1835 40) 44),Z5678,(R u44 (R u40 Z1835 40) 44),(R u44 (R u40 Z1835 40) 44)⟩,⟨Z2682,Z7298,Z2682,Z2682⟩,Z3829⟩⟩,⟨⟨⟨Z178,Z4742,Z178,Z178⟩,⟨(R u85 Z1053 85),(R Z5355 u90 90),(R u85 Z1053 85),(R u85 Z1053 85)⟩,⟨(R u121 Z2126 121),Z5838,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R (R Z7742 u28 28) u98 98),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4891,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u30 Z1305 30),Z5458,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2321 u61 61),Z6881,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3420⟩,⟨⟨Z578,(R (R Z5081 u84 84) u90 90),Z578,Z578⟩,⟨(R u65 Z1704 65),(R (R Z5617 u32 32) u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2610 u98 98) u122 122),(R Z7134 u28 28),(R (R Z2610 u98 98) u122 122),(R (R Z2610 u98 98) u122 122)⟩,Z3694⟩,⟨⟨(R Z806 u79 79),(R (R Z5191 u84 84) u127 127),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨Z1897,Z5705,Z1897,Z1897⟩,⟨Z2706,Z7437,Z2706,Z2706⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4162 u84 84),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z879,(R (R Z5240 u32 32) u96 96),Z879,Z879⟩,⟨(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R Z5751 u127 127),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118),(R (R (R (R Z1971 u98 98) u104 104) u110 110) u118 118)⟩,⟨Z2827,(R Z7512 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z290,(R Z4796 u90 90),Z290,Z290⟩,⟨Z1129,(R Z5380 u90 90),Z1129,Z1129⟩,⟨Z2226,Z5864,Z2226,Z2226⟩,⟨(R u121 Z3058 121),(R Z7806 u98 98),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z470,(R (R Z4966 u32 32) u96 96),Z470,Z470⟩,⟨Z1387,(R (R Z5516 u32 32) u96 96),Z1387,Z1387⟩,⟨Z2423,Z6911,Z2423,Z2423⟩,Z3501⟩,⟨⟨Z644,(R (R (R Z5123 u32 32) u84 84) u96 96),Z644,Z644⟩,⟨Z1794,(R (R Z5639 u32 32) u96 96),Z1794,Z1794⟩,⟨Z2648,Z7204,Z2648,Z2648⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4422 u32 32) u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z938,Z5278,Z938,Z938⟩,⟨(R u71 Z2016 71),Z5780,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2858,(R Z7590 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z317 7),Z4838,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1175 71),(R Z5401 u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2246 44),(R Z6754 u28 28),(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u128 (R (R Z3315 u96 96) u127 127) 128)⟩,⟨⟨Z515,Z5005,Z515,Z515⟩,⟨(R u85 Z1490 85),(R (R Z5588 u32 32) u96 96),(R u85 Z1490 85),(R u85 Z1490 85)⟩,⟨(R u44 (R u40 Z2472 40) 44),(R (R Z6993 u28 28) u98 98),(R u44 (R u40 Z2472 40) 44),(R u44 (R u40 Z2472 40) 44)⟩,Z3570⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5148 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u44 (R u40 Z1823 40) 44),Z5656,(R u44 (R u40 Z1823 40) 44),(R u44 (R u40 Z1823 40) 44)⟩,⟨Z2667,Z7264,Z2667,Z2667⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4485,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z976,(R (R (R Z5343 u32 32) u90 90) u96 96),Z976,Z976⟩,⟨(R u40 Z2056 40),Z5802,(R u40 Z2056 40),(R u40 Z2056 40)⟩,⟨Z2911,(R Z7696 u28 28),Z2911,Z2911⟩⟩,⟨⟨(R u7 Z342 7),Z4869,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5432 u32 32) u96 96),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u44 Z2262 44),(R Z6839 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,Z3376⟩,⟨⟨(R u44 Z550 44),Z5044,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R Z5605 u32 32) u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2551 121),Z7079,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3645⟩,⟨⟨Z771,(R (R Z5177 u84 84) u127 127),Z771,Z771⟩,⟨Z1854,Z5685,Z1854,Z1854⟩,⟨Z2686,(R Z7322 u28 28),Z2686,Z2686⟩,Z3837⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4758 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u85 Z1064 85),(R Z5360 u90 90),(R u85 Z1064 85),(R u85 Z1064 85)⟩,⟨(R u44 Z2138 44),Z5843,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z2963 121),(R Z7748 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4908 u32 32) u84 84) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1358,Z5468,Z1358,Z1358⟩,⟨Z2339,Z6887,Z2339,Z2339⟩,Z3427⟩,⟨⟨Z586,(R (R (R Z5087 u84 84) u90 90) u127 127),Z586,Z586⟩,⟨Z1724,(R (R Z5621 u32 32) u96 96),Z1724,Z1724⟩,⟨Z2619,(R Z7145 u98 98),Z2619,Z2619⟩,Z3713⟩,⟨⟨Z811,(R Z5201 u90 90),Z811,Z811⟩,⟨Z1902,Z5710,Z1902,Z1902⟩,⟨(R Z2716 u84 84),(R Z7450 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩,(R Z3903 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4010,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u85 (R u65 Z843 65) 85),(R (R Z5207 u90 90) u127 127),(R u85 (R u65 Z843 65) 85),(R u85 (R u65 Z843 65) 85)⟩,⟨Z1914,Z5722,Z1914,Z1914⟩,⟨(R (R (R Z2741 u21 21) u54 54) u61 61),Z7459,(R (R (R Z2741 u21 21) u54 54) u61 61),(R (R (R Z2741 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4774,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u85 (R Z1074 u69 69) 85),(R Z5366 u90 90),(R u85 (R Z1074 u69 69) 85),(R u85 (R Z1074 u69 69) 85)⟩,⟨(R (R (R Z2186 u98 98) u108 108) u122 122),(R Z5851 u127 127),(R (R (R Z2186 u98 98) u108 108) u122 122),(R (R (R Z2186 u98 98) u108 108) u122 122)⟩,⟨(R u57 Z3021 57),(R Z7757 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4931,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5502 u127 127),Z1372,Z1372⟩,⟨(R Z2347 u125 125),(R Z6893 u98 98),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3445⟩,⟨⟨(R Z597 u108 108),(R Z5097 u84 84),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1736,(R (R Z5628 u32 32) u96 96),Z1736,Z1736⟩,⟨Z2632,Z7160,Z2632,Z2632⟩,Z3730⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z4203 u32 32) u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5245 u32 32) u96 96),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1977,Z5759,Z1977,Z1977⟩,⟨Z2834,(R (R Z7523 u28 28) u98 98),Z2834,Z2834⟩⟩,⟨⟨(R Z295 u69 69),(R (R Z4827 u32 32) u96 96),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u7 Z1148 7),(R Z5388 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2234,Z5869,Z2234,Z2234⟩,⟨(R u128 Z3102 128),Z7841,(R u128 Z3102 128),(R u128 Z3102 128)⟩⟩,⟨⟨Z484,(R (R Z4982 u32 32) u96 96),Z484,Z484⟩,⟨Z1392,Z5529,Z1392,Z1392⟩,⟨Z2432,(R Z6936 u28 28),Z2432,Z2432⟩,Z3509⟩,⟨⟨Z652,(R Z5128 u84 84),Z652,Z652⟩,⟨Z1805,(R (R Z5644 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2656,Z7241,Z2656,Z2656⟩,Z3780⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4443 u32 32) u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z954,(R Z5302 u127 127),Z954,Z954⟩,⟨(R u71 Z2023 71),Z5786,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2874,(R Z7611 u98 98),Z2874,Z2874⟩⟩,⟨⟨(R u71 Z329 71),Z4846,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1201,(R (R Z5407 u90 90) u127 127),Z1201,Z1201⟩,⟨(R u44 Z2251 44),Z6793,(R u44 Z2251 44),(R u44 Z2251 44)⟩,Z3328⟩,⟨⟨Z523,Z5017,Z523,Z523⟩,⟨(R u62 (R u30 Z1518 30) 62),(R (R Z5594 u32 32) u96 96),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2512 57),(R Z7013 u98 98),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩,⟨⟨(R u7 Z710 7),(R Z5155 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1828,Z5663,Z1828,Z1828⟩,⟨Z2673,(R Z7271 u98 98),Z2673,Z2673⟩,Z3821⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4563,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z986,(R (R (R Z5348 u32 32) u90 90) u96 96),Z986,Z986⟩,⟨(R u121 Z2112 121),Z5812,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2940 57),(R (R Z7733 u28 28) u98 98),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4876,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),(R (R Z5437 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2295,(R Z6847 u28 28),Z2295,Z2295⟩,Z3386⟩,⟨⟨(R u44 Z559 44),(R Z5066 u84 84),(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u1 Z1666 1),(R (R Z5610 u32 32) u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z7118 u28 28),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3663⟩,⟨⟨(R Z783 u32 32),(R Z5183 u84 84),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R Z1869 u104 104) u108 108),Z5691,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2693,(R Z7360 u28 28),Z2693,Z2693⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4070 u32 32) u96 96),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z851 65),Z5229,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1922 u69 69),Z5732,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2757,(R Z7467 u98 98),Z2757,Z2757⟩⟩,⟨⟨Z269,Z4782,Z269,Z269⟩,⟨Z1088,(R (R Z5372 u90 90) u127 127),Z1088,Z1088⟩,⟨(R u44 Z2191 44),Z5855,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R u57 Z3031 57),(R Z7768 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z452,(R Z4943 u90 90),Z452,Z452⟩,⟨Z1376,(R (R Z5509 u32 32) u96 96),Z1376,Z1376⟩,⟨Z2407,Z6899,Z2407,Z2407⟩,Z3470⟩,⟨⟨Z620,(R (R (R Z5115 u32 32) u84 84) u96 96),Z620,Z620⟩,⟨Z1787,(R (R Z5632 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2640,Z7187,Z2640,Z2640⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4282 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z915 u90 90),Z5262,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z5772,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z2848,(R Z7530 u28 28),Z2848,Z2848⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4831 u32 32) u96 96),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1163 71),(R Z5394 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2238 u108 108),Z6715,(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R Z490 u90 90),(R (R Z4986 u32 32) u96 96),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),Z5544,(R (R (R Z1442 u84 84) u90 90) u96 96),(R (R (R Z1442 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2451 u79 79) u127 127),Z6945,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,Z3545⟩,⟨⟨Z663,(R Z5136 u84 84),Z663,Z663⟩,⟨Z1815,(R (R Z5648 u32 32) u96 96),Z1815,Z1815⟩,⟨Z2660,(R Z7250 u28 28),Z2660,Z2660⟩,Z3786⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4455 u32 32) u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z966 u84 84),(R Z5330 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z2044 40),Z5794,(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2878,Z7632,Z2878,Z2878⟩⟩,⟨⟨(R u7 Z335 7),Z4856,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u32 32),(R (R Z5411 u90 90) u127 127),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u44 Z2255 44),Z6807,(R u44 Z2255 44),(R u44 Z2255 44)⟩,Z3353⟩,⟨⟨(R Z541 u79 79),Z5022,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1566,(R (R Z5598 u32 32) u96 96),Z1566,Z1566⟩,⟨(R u121 Z2538 121),Z7038,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),(R Z5160 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u44 Z1832 44),(R Z5671 u127 127),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z2679,Z7290,Z2679,Z2679⟩,Z3825⟩⟩,⟨⟨⟨Z163,Z4665,Z163,Z163⟩,⟨(R Z996 u28 28),(R Z5352 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u121 Z2121 121),Z5821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2947 57),(R Z7739 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z386 u104 104),Z4886,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R Z1282 u90 90),(R (R Z5441 u32 32) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6861 u98 98),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3413⟩,⟨⟨Z574,(R (R Z5072 u84 84) u127 127),Z574,Z574⟩,⟨(R u65 Z1700 65),(R (R Z5614 u32 32) u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2590,Z7127,Z2590,Z2590⟩,Z3690⟩,⟨⟨Z799,(R Z5187 u84 84),Z799,Z799⟩,⟨Z1893,Z5699,Z1893,Z1893⟩,⟨Z2700,(R Z7434 u28 28),Z2700,Z2700⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4142 u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z864,(R (R Z5237 u32 32) u96 96),Z864,Z864⟩,⟨(R u40 Z1928 40),Z5741,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7490,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z287,(R Z4789 u90 90),Z287,Z287⟩,⟨(R u85 Z1108 85),(R Z5376 u90 90),(R u85 Z1108 85),(R u85 Z1108 85)⟩,⟨Z2204,Z5860,Z2204,Z2204⟩,⟨(R u121 Z3046 121),Z7794,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z462,(R (R Z4953 u32 32) u96 96),Z462,Z462⟩,⟨Z1381,(R (R Z5513 u32 32) u96 96),Z1381,Z1381⟩,⟨Z2417,(R Z6907 u28 28),Z2417,Z2417⟩,Z3491⟩,⟨⟨Z631,(R (R (R Z5120 u32 32) u84 84) u96 96),Z631,Z631⟩,⟨Z1791,(R (R Z5636 u32 32) u96 96),Z1791,Z1791⟩,⟨Z2645,Z7195,Z2645,Z2645⟩,Z3753⟩⟩,⟨⟨⟨Z35,(R (R Z4310 u90 90) u127 127),Z35,Z35⟩,⟨Z924,Z5275,Z924,Z924⟩,⟨(R u7 Z1995 7),Z5776,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2854,Z7586,Z2854,Z2854⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4835 u32 32) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u85 (R u71 Z1171 71) 85),(R Z5398 u90 90),(R u85 (R u71 Z1171 71) 85),(R u85 (R u71 Z1171 71) 85)⟩,⟨(R u44 Z2243 44),Z6733,(R u44 Z2243 44),(R u44 Z2243 44)⟩,(R u128 (R u126 Z3301 126) 128)⟩,⟨⟨Z499,(R (R (R Z4990 u32 32) u96 96) u127 127),Z499,Z499⟩,⟨(R u85 Z1484 85),Z5575,(R u85 Z1484 85),(R u85 Z1484 85)⟩,⟨(R u44 (R u40 Z2459 40) 44),Z6983,(R u44 (R u40 Z2459 40) 44),(R u44 (R u40 Z2459 40) 44)⟩,Z3564⟩,⟨⟨Z683,(R Z5144 u84 84),Z683,Z683⟩,⟨(R u40 Z1819 40),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2664,(R Z7257 u98 98),Z2664,Z2664⟩,Z3799⟩⟩,⟨⟨⟨(R Z87 u98 98),Z4469,(R Z87 u98 98),(R Z87 u98 98)⟩,⟨Z971,(R (R (R Z5340 u32 32) u90 90) u96 96),Z971,Z971⟩,⟨(R u40 Z2053 40),Z5799,(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u40 Z2897 40),(R Z7691 u28 28),(R u40 Z2897 40),(R u40 Z2897 40)⟩⟩,⟨⟨(R u7 Z339 7),Z4865,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1230 u84 84) u96 96),(R (R Z5417 u90 90) u127 127),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R u44 Z2259 44),(R Z6829 u28 28),(R u44 Z2259 44),(R u44 Z2259 44)⟩,Z3372⟩,⟨⟨Z546,Z5039,Z546,Z546⟩,⟨Z1590,(R (R Z5602 u32 32) u96 96),Z1590,Z1590⟩,⟨(R u121 Z2547 121),Z7059,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3641⟩,⟨⟨(R u7 Z725 7),(R Z5174 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u44 (R u40 Z1836 40) 44),(R Z5679 u127 127),(R u44 (R u40 Z1836 40) 44),(R u44 (R u40 Z1836 40) 44)⟩,⟨Z2683,Z7300,Z2683,Z2683⟩,Z3830⟩⟩,⟨⟨⟨Z180,Z4744,Z180,Z180⟩,⟨(R u85 Z1054 85),(R Z5356 u90 90),(R u85 Z1054 85),(R u85 Z1054 85)⟩,⟨(R u121 Z2128 121),Z5840,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),(R (R Z7745 u28 28) u98 98),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4893 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5459,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2332,Z6884,Z2332,Z2332⟩,Z3422⟩,⟨⟨Z580,(R (R Z5082 u84 84) u90 90),Z580,Z580⟩,⟨(R Z1706 u98 98),(R (R Z5618 u32 32) u96 96),(R Z1706 u98 98),(R Z1706 u98 98)⟩,⟨(R (R (R Z2611 u98 98) u118 118) u122 122),(R Z7135 u28 28),(R (R (R Z2611 u98 98) u118 118) u122 122),(R (R (R Z2611 u98 98) u118 118) u122 122)⟩,Z3696⟩,⟨⟨(R (R Z807 u79 79) u96 96),(R (R Z5192 u84 84) u127 127),(R (R Z807 u79 79) u96 96),(R (R Z807 u79 79) u96 96)⟩,⟨Z1898,(R Z5706 u127 127),Z1898,Z1898⟩,⟨Z2709,(R Z7444 u28 28),Z2709,Z2709⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4177 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z882,(R (R Z5241 u32 32) u96 96),Z882,Z882⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R Z5752 u127 127),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨Z2829,(R Z7514 u98 98),Z2829,Z2829⟩⟩,⟨⟨Z291,(R (R Z4800 u32 32) u96 96),Z291,Z291⟩,⟨(R u7 Z1135 7),(R (R Z5381 u90 90) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2228,(R Z5865 u127 127),Z2228,Z2228⟩,⟨(R u121 Z3059 121),(R Z7807 u98 98),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z473,Z4970,Z473,Z473⟩,⟨Z1388,(R (R Z5518 u32 32) u96 96),Z1388,Z1388⟩,⟨Z2425,Z6916,Z2425,Z2425⟩,Z3503⟩,⟨⟨(R (R Z646 u69 69) u79 79),(R (R (R Z5124 u32 32) u84 84) u96 96),(R (R Z646 u69 69) u79 79),(R (R Z646 u69 69) u79 79)⟩,⟨Z1796,(R (R Z5640 u32 32) u96 96),Z1796,Z1796⟩,⟨Z2649,Z7213,Z2649,Z2649⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4427 u32 32) u96 96),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z940,Z5292,Z940,Z940⟩,⟨(R u71 Z2018 71),(R Z5782 u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2863,(R Z7591 u28 28),Z2863,Z2863⟩⟩,⟨⟨(R u71 Z319 71),Z4839,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5402 u90 90) u127 127),Z1182,Z1182⟩,⟨(R u44 Z2247 44),Z6764,(R u44 Z2247 44),(R u44 Z2247 44)⟩,Z3317⟩,⟨⟨Z517,Z5009,Z517,Z517⟩,⟨(R (R Z1496 u94 94) u125 125),(R (R Z5589 u32 32) u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u128 Z2490 128),(R Z6995 u28 28),(R u128 Z2490 128),(R u128 Z2490 128)⟩,Z3572⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5150 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u40 Z1824 40),Z5657,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2668,(R Z7265 u98 98),Z2668,Z2668⟩,Z3805⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4486,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z977,(R (R (R Z5344 u32 32) u90 90) u96 96),Z977,Z977⟩,⟨Z2083,Z5803,Z2083,Z2083⟩,⟨(R u128 Z2913 128),Z7698,(R u128 Z2913 128),(R u128 Z2913 128)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z4870,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1235,(R (R Z5433 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u44 Z2264 44),(R (R Z6840 u28 28) u98 98),(R u44 Z2264 44),(R u44 Z2264 44)⟩,Z3380⟩,⟨⟨Z551,(R (R (R Z5060 u32 32) u84 84) u96 96),Z551,Z551⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R Z5606 u32 32) u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2556,Z7080,Z2556,Z2556⟩,Z3647⟩,⟨⟨(R Z779 u32 32),(R Z5178 u84 84),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R Z5686 u127 127),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨Z2687,(R Z7343 u28 28),Z2687,Z2687⟩,Z3854⟩⟩,⟨⟨⟨Z189,(R Z4761 u84 84),Z189,Z189⟩,⟨(R u85 Z1067 85),(R Z5361 u90 90),(R u85 Z1067 85),(R u85 Z1067 85)⟩,⟨(R u44 Z2151 44),Z5844,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7751 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4911 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1363 u28 28),Z5474,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6888,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3428⟩,⟨⟨Z589,(R (R (R Z5089 u32 32) u84 84) u96 96),Z589,Z589⟩,⟨Z1726,(R (R Z5622 u32 32) u96 96),Z1726,Z1726⟩,⟨Z2620,(R Z7149 u98 98),Z2620,Z2620⟩,Z3725⟩,⟨⟨(R u1 Z814 1),(R Z5202 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z5711,Z1903,Z1903⟩,⟨(R Z2717 u84 84),(R Z7451 u28 28),(R Z2717 u84 84),(R Z2717 u84 84)⟩,(R Z3978 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4014,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z845 65),(R (R Z5209 u32 32) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1919 u69 69),Z5723,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R (R Z2743 u21 21) u54 54) u61 61),(R Z7461 u98 98),(R (R (R Z2743 u21 21) u54 54) u61 61),(R (R (R Z2743 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4775,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u85 (R Z1075 u69 69) 85),(R Z5368 u90 90),(R u85 (R Z1075 u69 69) 85),(R u85 (R Z1075 u69 69) 85)⟩,⟨(R (R (R Z2187 u98 98) u110 110) u122 122),(R Z5852 u127 127),(R (R (R Z2187 u98 98) u110 110) u122 122),(R (R (R Z2187 u98 98) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),(R Z7758 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4932,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z5503,Z1373,Z1373⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,Z3446⟩,⟨⟨(R Z598 u108 108),(R Z5100 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1738,(R (R Z5629 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2634,Z7162,Z2634,Z2634⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z4262 u32 32) u90 90) u96 96),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z5246 u32 32) u96 96) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 (R u7 Z1981 7) 40),Z5762,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨Z2836,(R Z7524 u28 28),Z2836,Z2836⟩⟩,⟨⟨(R Z296 u69 69),(R (R Z4828 u32 32) u96 96),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u7 Z1149 7),(R (R Z5389 u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2235,(R Z5871 u127 127),Z2235,Z2235⟩,⟨(R u128 Z3115 128),Z7842,(R u128 Z3115 128),(R u128 Z3115 128)⟩⟩,⟨⟨(R Z487 u90 90),(R (R Z4983 u32 32) u96 96),(R Z487 u90 90),(R Z487 u90 90)⟩,⟨Z1393,Z5539,Z1393,Z1393⟩,⟨Z2438,Z6937,Z2438,Z2438⟩,Z3512⟩,⟨⟨Z653,(R Z5131 u84 84),Z653,Z653⟩,⟨Z1808,(R (R Z5645 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2657,Z7245,Z2657,Z2657⟩,Z3782⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4445 u32 32) u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z958,(R (R (R Z5314 u32 32) u90 90) u96 96),Z958,Z958⟩,⟨(R Z2024 u104 104),(R Z5787 u127 127),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R Z2875 u127 127),Z7615,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4847,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1203 u32 32),(R Z5408 u90 90),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u44 Z2252 44),Z6795,(R u44 Z2252 44),(R u44 Z2252 44)⟩,Z3335⟩,⟨⟨Z529,Z5018,Z529,Z529⟩,⟨(R u62 (R u30 Z1519 30) 62),(R (R Z5595 u32 32) u96 96),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2516 57),(R Z7014 u98 98),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3611⟩,⟨⟨(R u7 Z713 7),(R (R Z5156 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u44 (R u40 Z1829 40) 44),Z5665,(R u44 (R u40 Z1829 40) 44),(R u44 (R u40 Z1829 40) 44)⟩,⟨Z2675,Z7272,Z2675,Z2675⟩,Z3822⟩⟩,⟨⟨⟨Z141,Z4593,Z141,Z141⟩,⟨Z989,(R (R (R Z5349 u32 32) u90 90) u96 96),Z989,Z989⟩,⟨(R u121 Z2115 121),(R Z5815 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2941 57),(R Z7734 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z365 71),Z4877,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1277 121),(R (R Z5438 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2306,(R Z6856 u98 98),Z2306,Z2306⟩,Z3388⟩,⟨⟨(R u44 Z561 44),(R Z5067 u84 84),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u1 Z1672 1),(R (R Z5611 u32 32) u96 96),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2584 u58 58),Z7119,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3665⟩,⟨⟨(R Z784 u32 32),(R Z5184 u84 84),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5692 u127 127),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨Z2694,(R Z7375 u98 98),Z2694,Z2694⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4071 u32 32) u96 96),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z853 65),Z5230,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u69 69),Z5733,(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u85 Z2758 85),Z7473,(R u85 Z2758 85),(R u85 Z2758 85)⟩⟩,⟨⟨Z270,(R Z4783 u127 127),Z270,Z270⟩,⟨(R (R Z1099 u21 21) u54 54),(R Z5373 u90 90),(R (R Z1099 u21 21) u54 54),(R (R Z1099 u21 21) u54 54)⟩,⟨(R u44 Z2194 44),(R Z5856 u127 127),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u57 Z3032 57),(R Z7769 u98 98),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z453,(R Z4946 u90 90),Z453,Z453⟩,⟨Z1377,(R (R Z5510 u32 32) u96 96),Z1377,Z1377⟩,⟨Z2411,Z6900,Z2411,Z2411⟩,Z3471⟩,⟨⟨Z621,(R (R (R Z5116 u32 32) u84 84) u96 96),Z621,Z621⟩,⟨Z1788,(R (R Z5633 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2642,Z7191,Z2642,Z2642⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4286 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z916 u84 84) u90 90),Z5268,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),(R Z5773 u127 127),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2850,(R Z7544 u98 98),Z2850,Z2850⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4832 u32 32) u96 96),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5395 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2239 u108 108),Z6716,(R Z2239 u108 108),(R Z2239 u108 108)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z491 u90 90),(R (R Z4987 u32 32) u96 96),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R Z1445 u84 84) u96 96),Z5545,(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6957,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3547⟩,⟨⟨(R u30 Z669 30),(R Z5138 u84 84),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1816,(R (R (R Z5649 u32 32) u96 96) u127 127),Z1816,Z1816⟩,⟨Z2661,(R Z7254 u28 28),Z2661,Z2661⟩,Z3787⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4459 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z967 u84 84),(R Z5331 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z2047 40),Z5796,(R u40 Z2047 40),(R u40 Z2047 40)⟩,⟨(R u40 Z2884 40),(R Z7688 u28 28),(R u40 Z2884 40),(R u40 Z2884 40)⟩⟩,⟨⟨(R u7 Z336 7),Z4859,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1212,(R Z5412 u90 90),Z1212,Z1212⟩,⟨(R u44 Z2256 44),(R Z6808 u28 28),(R u44 Z2256 44),(R u44 Z2256 44)⟩,Z3355⟩,⟨⟨Z543,Z5027,Z543,Z543⟩,⟨Z1571,(R (R Z5599 u32 32) u96 96),Z1571,Z1571⟩,⟨(R u121 Z2541 121),(R Z7043 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),(R Z5163 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u44 Z1833 44),Z5672,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2680,Z7292,Z2680,Z2680⟩,Z3826⟩⟩,⟨⟨⟨Z164,(R (R Z4738 u32 32) u96 96),Z164,Z164⟩,⟨(R u85 Z1050 85),(R Z5353 u90 90),(R u85 Z1050 85),(R u85 Z1050 85)⟩,⟨(R u121 Z2123 121),(R Z5827 u127 127),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7740 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z387,Z4887,Z387,Z387⟩,⟨(R u30 Z1293 30),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6867,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3415⟩,⟨⟨Z575,(R (R (R (R Z5075 u32 32) u84 84) u90 90) u96 96),Z575,Z575⟩,⟨(R u65 Z1701 65),(R (R Z5615 u32 32) u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R (R Z2607 u98 98) u118 118) u122 122),(R Z7128 u28 28),(R (R (R Z2607 u98 98) u118 118) u122 122),(R (R (R Z2607 u98 98) u118 118) u122 122)⟩,Z3691⟩,⟨⟨Z802,(R (R Z5189 u84 84) u127 127),Z802,Z802⟩,⟨Z1894,Z5703,Z1894,Z1894⟩,⟨Z2703,Z7435,Z2703,Z2703⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4154 u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z875,(R (R Z5238 u32 32) u96 96),Z875,Z875⟩,⟨Z1931,Z5744,Z1931,Z1931⟩,⟨Z2825,(R Z7491 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z288,(R Z4790 u90 90),Z288,Z288⟩,⟨Z1114,(R Z5378 u90 90),Z1114,Z1114⟩,⟨Z2207,(R Z5861 u127 127),Z2207,Z2207⟩,⟨(R u121 Z3047 121),(R Z7801 u98 98),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z464,Z4962,Z464,Z464⟩,⟨Z1384,(R (R Z5514 u32 32) u96 96),Z1384,Z1384⟩,⟨Z2420,(R Z6909 u98 98),Z2420,Z2420⟩,Z3498⟩,⟨⟨Z632,(R (R (R Z5121 u32 32) u84 84) u96 96),Z632,Z632⟩,⟨Z1792,(R (R (R Z5637 u32 32) u96 96) u127 127),Z1792,Z1792⟩,⟨Z2646,Z7199,Z2646,Z2646⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4318 u32 32) u96 96),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z926,(R Z5276 u127 127),Z926,Z926⟩,⟨(R u7 Z1996 7),Z5777,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2855,(R Z7588 u28 28),Z2855,Z2855⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4836 u32 32) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u71 Z1172 71),(R Z5399 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u44 Z2244 44),(R Z6738 u28 28),(R u44 Z2244 44),(R u44 Z2244 44)⟩,(R u128 (R u126 Z3302 126) 128)⟩,⟨⟨Z503,Z4992,Z503,Z503⟩,⟨Z1485,Z5584,Z1485,Z1485⟩,⟨(R u44 Z2461 44),Z6985,(R u44 Z2461 44),(R u44 Z2461 44)⟩,Z3568⟩,⟨⟨Z689,(R Z5145 u84 84),Z689,Z689⟩,⟨(R u44 Z1820 44),Z5653,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2665,Z7258,Z2665,Z2665⟩,Z3800⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4474,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z973,(R (R (R Z5341 u32 32) u90 90) u96 96),Z973,Z973⟩,⟨(R u40 Z2054 40),Z5800,(R u40 Z2054 40),(R u40 Z2054 40)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7694 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),Z4866,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1231 u84 84),(R (R Z5418 u32 32) u96 96),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u44 Z2260 44),Z6836,(R u44 Z2260 44),(R u44 Z2260 44)⟩,Z3373⟩,⟨⟨Z547,Z5040,Z547,Z547⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z5603 u32 32) u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 Z2548 121),(R Z7072 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3642⟩,⟨⟨Z758,(R Z5175 u84 84),Z758,Z758⟩,⟨(R u40 Z1837 40),Z5680,(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨Z2684,Z7306,Z2684,Z2684⟩,Z3833⟩⟩,⟨⟨⟨Z182,Z4748,Z182,Z182⟩,⟨(R u85 Z1056 85),(R Z5358 u90 90),(R u85 Z1056 85),(R u85 Z1056 85)⟩,⟨Z2131,Z5841,Z2131,Z2131⟩,⟨(R u121 Z2961 121),(R (R Z7746 u28 28) u98 98),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4904 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1341,Z5462,Z1341,Z1341⟩,⟨Z2334,Z6885,Z2334,Z2334⟩,Z3424⟩,⟨⟨Z583,(R (R Z5085 u84 84) u90 90),Z583,Z583⟩,⟨Z1715,(R (R Z5619 u32 32) u96 96),Z1715,Z1715⟩,⟨(R (R (R Z2612 u98 98) u118 118) u122 122),(R Z7136 u28 28),(R (R (R Z2612 u98 98) u118 118) u122 122),(R (R (R Z2612 u98 98) u118 118) u122 122)⟩,Z3708⟩,⟨⟨(R (R Z808 u79 79) u96 96),(R (R (R Z5195 u32 32) u90 90) u96 96),(R (R Z808 u79 79) u96 96),(R (R Z808 u79 79) u96 96)⟩,⟨Z1899,(R Z5707 u127 127),Z1899,Z1899⟩,⟨(R Z2714 u84 84),(R (R Z7445 u28 28) u98 98),(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4179 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z887,(R (R Z5242 u32 32) u96 96),Z887,Z887⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z5754,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩,⟨Z2830,Z7515,Z2830,Z2830⟩⟩,⟨⟨Z292,Z4807,Z292,Z292⟩,⟨(R u7 Z1137 7),(R Z5382 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2230,Z5866,Z2230,Z2230⟩,⟨(R u121 Z3060 121),(R Z7815 u98 98),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z477,(R (R Z4979 u32 32) u96 96),Z477,Z477⟩,⟨Z1389,(R (R Z5519 u32 32) u96 96),Z1389,Z1389⟩,⟨Z2426,(R Z6922 u28 28),Z2426,Z2426⟩,Z3505⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R (R (R Z5125 u32 32) u84 84) u96 96),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨Z1797,(R (R Z5641 u32 32) u96 96),Z1797,Z1797⟩,⟨Z2651,(R Z7217 u28 28),Z2651,Z2651⟩,Z3775⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4429 u32 32) u96 96),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z941,Z5293,Z941,Z941⟩,⟨(R u71 Z2019 71),Z5783,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,(R Z7594 u28 28),Z2864,Z2864⟩⟩,⟨⟨(R u71 Z321 71),Z4840,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R Z5403 u90 90),Z1183,Z1183⟩,⟨(R u44 Z2248 44),(R Z6771 u98 98),(R u44 Z2248 44),(R u44 Z2248 44)⟩,Z3318⟩,⟨⟨Z518,Z5012,Z518,Z518⟩,⟨(R u62 (R u30 Z1507 30) 62),(R (R Z5591 u32 32) u96 96),(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R Z6998 u28 28),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,Z3575⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5151 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u40 Z1825 40),Z5660,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2670,(R Z7266 u98 98),Z2670,Z2670⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4487,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z980,(R (R (R Z5345 u32 32) u90 90) u96 96),Z980,Z980⟩,⟨(R u57 Z2086 57),(R Z5806 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u128 Z2922 128),(R Z7705 u98 98),(R u128 Z2922 128),(R u128 Z2922 128)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z4873,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u57 Z1239 57),(R (R Z5434 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u44 Z2266 44),(R Z6841 u28 28),(R u44 Z2266 44),(R u44 Z2266 44)⟩,Z3382⟩,⟨⟨(R u44 Z553 44),(R Z5061 u84 84),(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R (R Z1605 u79 79) u127 127),(R (R (R Z5607 u32 32) u96 96) u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2560,Z7081,Z2560,Z2560⟩,Z3649⟩,⟨⟨Z780,(R Z5180 u84 84),Z780,Z780⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),Z5687,(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨Z2689,Z7346,Z2689,Z2689⟩,Z3858⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4762 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u85 (R Z1070 u69 69) 85),(R (R Z5362 u90 90) u127 127),(R u85 (R Z1070 u69 69) 85),(R u85 (R Z1070 u69 69) 85)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5846 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3018,(R Z7752 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4924 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1365 u28 28),Z5479,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6890,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3430⟩,⟨⟨(R Z594 u108 108),(R Z5092 u84 84),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1729,(R (R Z5623 u32 32) u96 96),Z1729,Z1729⟩,⟨Z2623,(R Z7150 u98 98),Z2623,Z2623⟩,Z3726⟩,⟨⟨(R u1 Z825 1),(R Z5203 u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1905,Z5715,Z1905,Z1905⟩,⟨(R Z2718 u84 84),(R Z7452 u28 28),(R Z2718 u84 84),(R Z2718 u84 84)⟩,(R Z3979 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4021,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z847 65),(R (R Z5222 u32 32) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1920 u69 69),Z5729,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R (R Z2744 u21 21) u54 54) u61 61),(R Z7465 u98 98),(R (R (R Z2744 u21 21) u54 54) u61 61),(R (R (R Z2744 u21 21) u54 54) u61 61)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4776,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1076,(R Z5370 u90 90),Z1076,Z1076⟩,⟨(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),Z5853,(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2188 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3029 57),(R Z7766 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z436,(R (R (R Z4939 u32 32) u90 90) u96 96),Z436,Z436⟩,⟨Z1374,(R Z5507 u127 127),Z1374,Z1374⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,Z3449⟩,⟨⟨Z599,(R (R (R Z5102 u32 32) u84 84) u96 96),Z599,Z599⟩,⟨Z1765,(R (R Z5630 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2635,Z7170,Z2635,Z2635⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4263 u32 32) u90 90) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z913 u84 84),Z5248,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z5768,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨Z2838,(R Z7528 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z4829 u32 32) u96 96),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u85 (R u71 Z1158 71) 85),(R Z5390 u90 90),(R u85 (R u71 Z1158 71) 85),(R u85 (R u71 Z1158 71) 85)⟩,⟨(R Z2236 u108 108),(R Z5872 u127 127),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7852,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z488,(R (R Z4984 u32 32) u96 96),Z488,Z488⟩,⟨Z1430,(R Z5541 u127 127),Z1430,Z1430⟩,⟨(R Z2449 u79 79),Z6939,(R Z2449 u79 79),(R Z2449 u79 79)⟩,Z3515⟩,⟨⟨Z654,(R Z5132 u84 84),Z654,Z654⟩,⟨Z1813,(R (R (R Z5646 u32 32) u96 96) u127 127),Z1813,Z1813⟩,⟨Z2658,Z7247,Z2658,Z2658⟩,Z3783⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4450 u32 32) u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z961,(R Z5318 u90 90),Z961,Z961⟩,⟨(R u40 Z2041 40),(R Z5788 u127 127),(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R Z2876 u127 127),Z7630,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u79 79),Z4852,(R (R u71 (R Z333 u69 69) 71) u79 79),(R (R u71 (R Z333 u69 69) 71) u79 79)⟩,⟨Z1205,(R Z5409 u90 90),Z1205,Z1205⟩,⟨(R u44 Z2253 44),(R Z6796 u28 28),(R u44 Z2253 44),(R u44 Z2253 44)⟩,Z3351⟩,⟨⟨Z535,Z5019,Z535,Z535⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5596 u32 32) u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2518 57),Z7021,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u7 Z714 7),(R Z5158 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 Z1830 40),Z5666,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨Z2677,Z7277,Z2677,Z2677⟩,Z3823⟩⟩,⟨⟨⟨Z161,Z4594,Z161,Z161⟩,⟨(R Z992 u28 28),(R (R (R Z5350 u32 32) u90 90) u96 96),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R u121 Z2117 121),(R Z5816 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z7735 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4882 u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 Z1279 121),(R (R Z5439 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2310,(R Z6857 u98 98),Z2310,Z2310⟩,Z3390⟩,⟨⟨(R u44 Z564 44),(R Z5068 u84 84),(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u1 Z1674 1),(R (R Z5612 u32 32) u96 96),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7121,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3670⟩,⟨⟨Z795,(R Z5185 u84 84),Z795,Z795⟩,⟨Z1871,Z5695,Z1871,Z1871⟩,⟨Z2695,Z7409,Z2695,Z2695⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4131 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u85 (R u65 Z854 65) 85),(R (R Z5235 u32 32) u96 96),(R u85 (R u65 Z854 65) 85),(R u85 (R u65 Z854 65) 85)⟩,⟨Z1924,Z5735,Z1924,Z1924⟩,⟨(R u85 Z2761 85),Z7486,(R u85 Z2761 85),(R u85 Z2761 85)⟩⟩,⟨⟨Z271,(R (R (R Z4786 u32 32) u90 90) u96 96),Z271,Z271⟩,⟨(R u85 Z1103 85),(R Z5374 u90 90),(R u85 Z1103 85),(R u85 Z1103 85)⟩,⟨(R u44 Z2196 44),Z5857,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u57 Z3033 57),(R Z7774 u98 98),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,(R Z4947 u90 90),Z456,Z456⟩,⟨Z1378,(R (R Z5511 u32 32) u96 96),Z1378,Z1378⟩,⟨Z2413,Z6902,Z2413,Z2413⟩,Z3472⟩,⟨⟨Z624,(R (R (R Z5117 u32 32) u84 84) u96 96),Z624,Z624⟩,⟨Z1789,(R (R Z5634 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2643,(R Z7192 u28 28),Z2643,Z2643⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4294 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨(R u7 Z1992 7),Z5774,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2851,Z7555,Z2851,Z2851⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4833 u32 32) u96 96),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u85 (R u71 Z1167 71) 85),(R (R Z5396 u90 90) u127 127),(R u85 (R u71 Z1167 71) 85),(R u85 (R u71 Z1167 71) 85)⟩,⟨(R Z2240 u108 108),Z6731,(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R Z492 u90 90),(R (R Z4988 u32 32) u96 96),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R (R (R Z1446 u84 84) u90 90) u96 96),Z5552,(R (R (R Z1446 u84 84) u90 90) u96 96),(R (R (R Z1446 u84 84) u90 90) u96 96)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z6961 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,Z3550⟩,⟨⟨Z679,(R Z5141 u84 84),Z679,Z679⟩,⟨Z1817,(R (R Z5650 u32 32) u96 96),Z1817,Z1817⟩,⟨Z2662,(R Z7255 u28 28),Z2662,Z2662⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4463 u32 32) u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z968 u84 84),(R Z5334 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z2051 40),Z5797,(R u40 Z2051 40),(R u40 Z2051 40)⟩,⟨Z2885,(R (R Z7689 u28 28) u98 98),Z2885,Z2885⟩⟩,⟨⟨(R u7 Z337 7),Z4861,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1224,(R (R Z5414 u90 90) u127 127),Z1224,Z1224⟩,⟨(R u44 Z2257 44),Z6811,(R u44 Z2257 44),(R u44 Z2257 44)⟩,Z3357⟩,⟨⟨(R Z544 u79 79),Z5029,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1574 u32 32),(R (R Z5600 u32 32) u96 96),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u121 Z2542 121),Z7052,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3635⟩,⟨⟨(R u7 Z722 7),(R Z5172 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1834,Z5673,Z1834,Z1834⟩,⟨Z2681,(R Z7297 u28 28),Z2681,Z2681⟩,Z3827⟩⟩,⟨⟨⟨Z166,Z4741,Z166,Z166⟩,⟨(R u85 Z1051 85),(R Z5354 u90 90),(R u85 Z1051 85),(R u85 Z1051 85)⟩,⟨(R u121 Z2125 121),(R Z5837 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R (R Z7741 u28 28) u98 98),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4888 u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u30 Z1294 30),Z5447,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6872,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3417⟩,⟨⟨Z577,(R (R Z5079 u84 84) u90 90),Z577,Z577⟩,⟨(R u65 Z1703 65),(R (R (R Z5616 u32 32) u96 96) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7130 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3692⟩,⟨⟨(R (R Z805 u79 79) u96 96),(R Z5190 u84 84),(R (R Z805 u79 79) u96 96),(R (R Z805 u79 79) u96 96)⟩,⟨Z1895,(R Z5704 u127 127),Z1895,Z1895⟩,⟨Z2704,(R Z7436 u98 98),Z2704,Z2704⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4161 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R Z5239 u32 32) u96 96),Z877,Z877⟩,⟨(R u40 Z1937 40),Z5750,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2826,Z7499,Z2826,Z2826⟩⟩,⟨⟨Z289,(R Z4792 u90 90),Z289,Z289⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5379 u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2209,(R Z5862 u127 127),Z2209,Z2209⟩,⟨(R u121 Z3048 121),(R Z7802 u98 98),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z467,Z4964,Z467,Z467⟩,⟨Z1386,(R (R Z5515 u32 32) u96 96),Z1386,Z1386⟩,⟨Z2422,Z6910,Z2422,Z2422⟩,Z3500⟩,⟨⟨Z635,(R (R (R Z5122 u32 32) u84 84) u96 96),Z635,Z635⟩,⟨Z1793,(R (R Z5638 u32 32) u96 96),Z1793,Z1793⟩,⟨Z2647,Z7201,Z2647,Z2647⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4371 u32 32) u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,Z5277,Z935,Z935⟩,⟨(R u7 Z1997 7),Z5779,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2857,(R (R Z7589 u28 28) u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4837 u32 32) u96 96) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1174 71),(R Z5400 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2245 44),Z6749,(R u44 Z2245 44),(R u44 Z2245 44)⟩,(R u128 (R u126 Z3304 126) 128)⟩,⟨⟨Z514,Z4995,Z514,Z514⟩,⟨(R u85 Z1487 85),(R (R Z5587 u32 32) u96 96),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u40 Z2463 40),(R Z6992 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,Z3569⟩,⟨⟨(R Z699 u94 94),(R Z5146 u84 84),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1822,Z5655,Z1822,Z1822⟩,⟨Z2666,Z7262,Z2666,Z2666⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4478,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z974,(R (R (R Z5342 u32 32) u90 90) u96 96),Z974,Z974⟩,⟨(R u40 Z2055 40),(R Z5801 u127 127),(R u40 Z2055 40),(R u40 Z2055 40)⟩,⟨(R u128 Z2909 128),(R Z7695 u28 28),(R u128 Z2909 128),(R u128 Z2909 128)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z4868,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5431 u32 32) u96 96),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u44 Z2261 44),Z6837,(R u44 Z2261 44),(R u44 Z2261 44)⟩,Z3375⟩,⟨⟨Z548,(R Z5041 u127 127),Z548,Z548⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5604 u32 32) u96 96),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R u121 Z2550 121),Z7073,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3644⟩,⟨⟨Z765,(R Z5176 u84 84),Z765,Z765⟩,⟨(R u44 Z1838 44),Z5684,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2685,(R Z7310 u28 28),Z2685,Z2685⟩,Z3835⟩⟩,⟨⟨⟨Z185,(R (R (R Z4755 u32 32) u84 84) u96 96),Z185,Z185⟩,⟨(R u85 Z1058 85),(R Z5359 u90 90),(R u85 Z1058 85),(R u85 Z1058 85)⟩,⟨Z2136,(R Z5842 u127 127),Z2136,Z2136⟩,⟨(R u121 Z2962 121),(R (R Z7747 u28 28) u98 98),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4905 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,(R Z5463 u127 127),Z1355,Z1355⟩,⟨Z2336,Z6886,Z2336,Z2336⟩,Z3425⟩,⟨⟨Z584,(R (R Z5086 u84 84) u90 90),Z584,Z584⟩,⟨Z1723,(R (R Z5620 u32 32) u96 96),Z1723,Z1723⟩,⟨Z2613,(R Z7137 u98 98),Z2613,Z2613⟩,Z3710⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5198 u90 90),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1900,Z5708,Z1900,Z1900⟩,⟨(R Z2715 u84 84),(R Z7446 u28 28),(R Z2715 u84 84),(R Z2715 u84 84)⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4201 u32 32) u96 96),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R (R Z5243 u32 32) u96 96),Z897,Z897⟩,⟨(R (R (R Z1975 u98 98) u110 110) u118 118),Z5755,(R (R (R Z1975 u98 98) u110 110) u118 118),(R (R (R Z1975 u98 98) u110 110) u118 118)⟩,⟨Z2831,Z7520,Z2831,Z2831⟩⟩,⟨⟨Z293,(R (R Z4813 u32 32) u96 96),Z293,Z293⟩,⟨(R u7 Z1139 7),(R Z5383 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2232,(R Z5867 u127 127),Z2232,Z2232⟩,⟨Z3071,Z7830,Z3071,Z3071⟩⟩,⟨⟨Z479,(R (R Z4980 u32 32) u96 96),Z479,Z479⟩,⟨Z1390,(R (R (R Z5520 u32 32) u96 96) u127 127),Z1390,Z1390⟩,⟨Z2428,Z6923,Z2428,Z2428⟩,Z3506⟩,⟨⟨(R (R Z649 u69 69) u79 79),(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),(R (R Z649 u69 69) u79 79),(R (R Z649 u69 69) u79 79)⟩,⟨Z1799,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1799,Z1799⟩,⟨Z2652,Z7239,Z2652,Z2652⟩,Z3776⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4431 u32 32) u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z942,Z5296,Z942,Z942⟩,⟨(R u71 Z2021 71),Z5784,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2872 u127 127),(R Z7595 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨(R u71 Z322 71),Z4842,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1189,(R Z5405 u90 90),Z1189,Z1189⟩,⟨(R u44 Z2249 44),Z6777,(R u44 Z2249 44),(R u44 Z2249 44)⟩,Z3319⟩,⟨⟨Z519,Z5014,Z519,Z519⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5592 u32 32) u96 96),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2507,(R Z6999 u28 28),Z2507,Z2507⟩,Z3606⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5152 u84 84),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u44 Z1826 44),Z5661,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2671,(R Z7269 u98 98),Z2671,Z2671⟩,Z3808⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4501,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z982,(R (R (R Z5346 u32 32) u90 90) u96 96),Z982,Z982⟩,⟨(R u57 Z2089 57),Z5809,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z2927 u104 104) u118 118),(R Z7711 u98 98),(R (R Z2927 u104 104) u118 118),(R (R Z2927 u104 104) u118 118)⟩⟩,⟨⟨(R u71 Z361 71),Z4874,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u57 Z1248 57),(R (R Z5435 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u44 Z2267 44),(R Z6845 u28 28),(R u44 Z2267 44),(R u44 Z2267 44)⟩,Z3384⟩,⟨⟨(R u44 Z555 44),(R Z5063 u84 84),(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1659,(R (R Z5608 u32 32) u96 96),Z1659,Z1659⟩,⟨Z2576,Z7093,Z2576,Z2576⟩,Z3651⟩,⟨⟨(R Z781 u32 32),(R Z5181 u84 84),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R (R Z1867 u98 98) u104 104),Z5688,(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨Z2690,(R Z7353 u28 28),Z2690,Z2690⟩,Z3859⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4765 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u85 (R Z1072 u69 69) 85),(R Z5363 u90 90),(R u85 (R Z1072 u69 69) 85),(R u85 (R Z1072 u69 69) 85)⟩,⟨(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),Z5847,(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u98 98) u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3019 57),(R Z7753 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4927,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,Z5489,Z1369,Z1369⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z6891 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3441⟩,⟨⟨(R Z595 u108 108),(R Z5093 u84 84),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1734,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1734,Z1734⟩,⟨Z2629,(R Z7151 u98 98),Z2629,Z2629⟩,Z3727⟩,⟨⟨(R u1 Z827 1),(R Z5204 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1908,Z5718,Z1908,Z1908⟩,⟨Z2719,Z7454,Z2719,Z2719⟩,(R (R Z3999 u32 32) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34480 ok34480)
