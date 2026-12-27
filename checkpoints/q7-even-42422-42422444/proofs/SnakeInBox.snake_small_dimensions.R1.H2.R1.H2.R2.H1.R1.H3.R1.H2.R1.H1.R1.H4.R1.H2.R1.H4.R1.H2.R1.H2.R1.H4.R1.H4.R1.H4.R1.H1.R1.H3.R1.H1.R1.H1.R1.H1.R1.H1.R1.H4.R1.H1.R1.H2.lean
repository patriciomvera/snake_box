import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s11405 : Store4 := (node (node (node (node (node (lf 286739) (lf 13826097355) (lf 1032298) (lf 286739)) (node (lf 11879456905) (lf 14967029966) (lf 87971265249306) (lf 11879456905)) (node (lf 10625756950164884652048) (lf 3506485) (lf 13556842570) (lf 10625756950164884652048)) (node (lf 3959857203) (lf 10469851164) (lf 3959857203) (lf 3959857203))) (node (node (lf 1409392645) (lf 7449862223) (lf 87970057289736) (lf 1409392645)) (node (lf 46732801187861) (lf 61030076604459) (lf 111061412429856) (lf 46732801187861)) (node (lf 1026919682631049348) (lf 3408215) (lf 87967910117408) (lf 1026919682631049348)) (node (lf 12349530262) (lf 1035927976698921014) (lf 12349530262) (lf 12349530262))) (node (node (lf 1122313) (lf 1531270608053633044) (lf 90169349013516) (lf 1122313)) (node (lf 84628054252200188107210760) (lf 2039992) (lf 11140923430) (lf 84628054252200188107210760)) (node (lf 7046897713) (lf 3416479) (lf 7046897713) (lf 7046897713)) (node (lf 5033746499) (lf 786490) (lf 5033746499) (lf 5033746499))) (node (node (lf 81605370723245044590002182) (lf 53332287332425) (lf 96766955749396) (lf 81605370723245044590002182)) (node (lf 88521223397517) (lf 3211535) (lf 122057602613296) (lf 88521223397517)) (node (lf 95119232770189) (lf 14227767320) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729259987013) (lf 13691240524) (lf 57729259987013) (lf 57729259987013)))) (node (node (node (lf 1335429) (lf 42336231399437) (lf 117656200626262) (lf 1335429)) (node (lf 1450129) (lf 1876164) (lf 96767358402586) (lf 1450129)) (node (lf 2886000675) (lf 3359035) (lf 15972810856) (lf 2886000675)) (node (lf 1387139475112869924) (lf 1035913683316555804) (lf 1387139475112869924) (lf 1387139475112869924))) (node (node (lf 13221568645) (lf 14966972619) (lf 96766150443016) (lf 13221568645)) (node (lf 954862087519248516) (lf 69826438324303) (lf 96768029491236) (lf 954862087519248516)) (node (lf 100066766635142) (lf 3277151) (lf 100066766635142) (lf 100066766635142)) (node (lf 3825639449) (lf 117659958689846) (lf 3825639449) (lf 3825639449))) (node (node (lf 900799099506311300) (lf 14295793812) (lf 9395748876) (lf 900799099506311300)) (node (lf 50031738740763) (lf 69826438225983) (lf 11409014826) (lf 50031738740763)) (node (lf 90067113590792198824411146) (lf 9060728890) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 55531042086981) (lf 1032250) (lf 55531042086981) (lf 55531042086981))) (node (node (lf 1187857) (lf 136903762026697) (lf 84672461881366) (lf 1187857)) (node (lf 87971467575436) (lf 3227927) (lf 111063023042616) (lf 87971467575436)) (node (lf 96768634421388) (lf 1032216) (lf 96768634421388) (lf 96768634421388)) (node (lf 57729259970569) (lf 14362329174) (lf 57729259970569) (lf 57729259970569)))) (node (node (node (lf 1597575) (lf 13758931085) (lf 131948912394330) (lf 1597575)) (node (lf 1812127763) (lf 57731273252903) (lf 10335338522) (lf 1812127763)) (node (lf 3557138469) (lf 3195211) (lf 720650711867850760) (lf 3557138469)) (node (lf 12148048020) (lf 94565114003500) (lf 12148048020) (lf 12148048020))) (node (node (lf 13221798021) (lf 16174915785) (lf 9127378952) (lf 13221798021)) (node (lf 84023517438318590189256710) (lf 62129856913457) (lf 130852890460196) (lf 84023517438318590189256710)) (node (lf 2617548809) (lf 3285391) (lf 2617548809) (lf 2617548809)) (node (lf 16644513972) (lf 126456051843126) (lf 16644513972) (lf 16644513972))) (node (node (lf 352267) (lf 52232641372183) (lf 9396092940) (lf 352267)) (node (lf 10470252690) (lf 991329) (lf 122057199960106) (lf 10470252690)) (node (lf 1400994) (lf 9060728922) (lf 1400994) (lf 1400994)) (node (lf 125908377247941) (lf 7114276922) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 2214731785) (lf 1558297154224275530) (lf 93468555034646) (lf 2214731785)) (node (lf 4228112411) (lf 3178785) (lf 14898937918) (lf 4228112411)) (node (lf 4228243499) (lf 774704906270769180) (lf 4228243499) (lf 4228243499)) (node (lf 1663051) (lf 868448) (lf 1663051) (lf 1663051)))) (node (node (node (lf 873787397950718084) (lf 6375989323) (lf 76974940848136) (lf 873787397950718084)) (node (lf 84672462880915) (lf 15973802150) (lf 130852219371546) (lf 84672462880915)) (node (lf 125906229502117) (lf 3473749) (lf 720657311219318804) (lf 125906229502117)) (node (lf 34638307581975) (lf 12080463924) (lf 34638307581975) (lf 34638307581975))) (node (node (lf 581639) (lf 6107619411) (lf 130851011411976) (lf 581639)) (node (lf 18143619768341) (lf 1666396739890462770) (lf 11140579366) (lf 18143619768341)) (node (lf 7046750217) (lf 3252619) (lf 7046750217) (lf 7046750217)) (node (lf 69823216705591) (lf 13422362682) (lf 69823216705591) (lf 69823216705591))) (node (node (lf 81000834017446539126980612) (lf 14899929238) (lf 87970862596116) (lf 81000834017446539126980612)) (node (lf 18143888236557) (lf 3178765) (lf 107763951239216) (lf 18143888236557)) (node (lf 24741897609229) (lf 98963160465432) (lf 24741897609229) (lf 24741897609229)) (node (lf 98530627489893313900199942) (lf 8456585274) (lf 98530627489893313900199942) (lf 98530627489893313900199942))) (node (node (lf 10805715085) (lf 69825364451415) (lf 10066903062) (lf 10805715085)) (node (lf 6375858207) (lf 3195179) (lf 14898937926) (lf 6375858207)) (node (lf 7449600047) (lf 116558702215196) (lf 7449600047) (lf 7449600047)) (node (lf 58829979639883) (lf 15301689444) (lf 58829979639883) (lf 58829979639883))))) (node (node (node (node (lf 548883) (lf 13691871426) (lf 16107159664) (lf 548883)) (node (lf 1187977) (lf 53332690018337) (lf 90170288537626) (lf 1187977)) (node (lf 10805805200) (lf 3522869) (lf 130855440597066) (lf 10805805200)) (node (lf 3959873587) (lf 10470015004) (lf 3959873587) (lf 3959873587))) (node (node (lf 9463472261) (lf 1695947) (lf 90169080578056) (lf 9463472261)) (node (lf 117108525670547) (lf 62129856929895) (lf 130852622024736) (lf 117108525670547)) (node (lf 1368103) (lf 3424599) (lf 999889284209819684) (lf 1368103)) (node (lf 12282282134) (lf 100062672142390) (lf 12282282134) (lf 12282282134))) (node (node (lf 1677860873) (lf 119311307415701) (lf 91268860657676) (lf 1677860873)) (node (lf 1269787) (lf 8523735135) (lf 130853024677926) (lf 1269787)) (node (lf 7046832137) (lf 3383707) (lf 7046832137) (lf 7046832137)) (node (lf 13624713411) (lf 15301640250) (lf 13624713411) (lf 13624713411))) (node (node (lf 1695889) (lf 53332287332377) (lf 9932619796) (lf 1695889)) (node (lf 86322065875085) (lf 3244303) (lf 11812012080) (lf 86322065875085)) (node (lf 96768634470564) (lf 786456) (lf 96768634470564) (lf 96768634470564)) (node (lf 40136939708425) (lf 14227865684) (lf 40136939708425) (lf 40136939708425)))) (node (node (node (lf 1597573) (lf 182524098199620) (lf 126450951569498) (lf 1597573)) (node (lf 1204243) (lf 1876132) (lf 101165404979226) (lf 1204243)) (node (lf 11476967587) (lf 3277119) (lf 666607518621007880) (lf 11476967587)) (node (lf 1387139475112755220) (lf 810742497369554988) (lf 1387139475112755220) (lf 1387139475112755220))) (node (node (lf 10000375941) (lf 16040714443) (lf 101164197019656) (lf 10000375941)) (node (lf 1237015) (lf 132507192058063) (lf 11006361636) (lf 1237015)) (node (lf 126455045701766) (lf 3318163) (lf 126455045701766) (lf 126455045701766)) (node (lf 8120639513) (lf 12214550582) (lf 8120639513) (lf 8120639513))) (node (node (lf 109960357789828) (lf 1761367) (lf 9395814412) (lf 109960357789828)) (node (lf 85232590957989897477251082) (lf 1040505) (lf 107763548586026) (lf 85232590957989897477251082)) (node (lf 90068884532267569981440010) (lf 1035945568885194763) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 125907840311491) (lf 112156226453562) (lf 125907840311491) (lf 125907840311491))) (node (node (lf 1140957193) (lf 119311374647496) (lf 87970996813846) (lf 1140957193)) (node (lf 86321998758028) (lf 3277079) (lf 13153894462) (lf 86321998758028)) (node (lf 3288719403) (lf 116555346771992) (lf 3288719403) (lf 3288719403)) (node (lf 14564270277) (lf 786522) (lf 14564270277) (lf 14564270277)))) (node (node (node (lf 1335443) (lf 112713499443340) (lf 8456585306) (lf 1335443)) (node (lf 10134659219) (lf 61029808136231) (lf 111061009776666) (lf 10134659219)) (node (lf 6778363941) (lf 3457357) (lf 720650714149552136) (lf 6778363941)) (node (lf 1499191) (lf 11543593004) (lf 1499191) (lf 1499191))) (node (node (lf 73735) (lf 16174915729) (lf 111059801817096) (lf 73735)) (node (lf 84023517546408279781031942) (lf 16175194289) (lf 93469628776486) (lf 84023517546408279781031942)) (node (lf 3825606695) (lf 3482023) (lf 3825606695) (lf 3825606695)) (node (lf 34638576115739) (lf 12214681654) (lf 34638576115739) (lf 34638576115739))) (node (node (lf 614411) (lf 103367511432038939215151174) (lf 130851279847436) (lf 614411)) (node (lf 1269906) (lf 925793) (lf 11409358890) (lf 1269906)) (node (lf 1417261) (lf 126452897923174) (lf 1417261) (lf 1417261)) (node (lf 7822338331541218279556) (lf 8456454202) (lf 7822338331541218279556) (lf 7822338331541218279556))) (node (node (lf 3288473609) (lf 1558297154224275482) (lf 96767089967126) (lf 3288473609)) (node (lf 6375596059) (lf 3244321) (lf 852030) (lf 6375596059)) (node (lf 7449468971) (lf 918820090991296540) (lf 7449468971) (lf 7449468971)) (node (lf 58829174317131) (lf 16107044960) (lf 58829174317131) (lf 58829174317131)))) (node (node (node (lf 872488965) (lf 7449731147) (lf 81372987424776) (lf 872488965)) (node (lf 1220629) (lf 7047274597) (lf 93469226123296) (lf 1220629)) (node (lf 125905692565637) (lf 3490133) (lf 720658410730946582) (lf 125905692565637)) (node (lf 93696104730989123407855638) (lf 12080627764) (lf 93696104730989123407855638) (lf 93696104730989123407855638))) (node (node (lf 1122439) (lf 48933972254741) (lf 81373255860236) (lf 1122439)) (node (lf 13745439023113) (lf 8523800663) (lf 11140644902) (lf 13745439023113)) (node (lf 3288637449) (lf 3449251) (lf 3288637449) (lf 3288637449)) (node (lf 11732696719070832476190) (lf 13690830906) (lf 11732696719070832476190) (lf 11732696719070832476190))) (node (node (lf 112711552966797) (lf 1777753) (lf 90169885884436) (lf 112711552966797)) (node (lf 15944730714125) (lf 3195149) (lf 11811733552) (lf 15944730714125)) (node (lf 26941055082509) (lf 6040272920) (lf 26941055082509) (lf 26941055082509)) (node (lf 98531217785703672605851654) (lf 13422559304) (lf 98531217785703672605851654) (lf 98531217785703672605851654))) (node (node (lf 11879456909) (lf 105785658223678075989245982) (lf 111060741341206) (lf 11879456909)) (node (lf 1318945) (lf 3309867) (lf 15972810822) (lf 1318945)) (node (lf 132503030833297) (lf 10469720092) (lf 132503030833297) (lf 132503030833297)) (node (lf 99740291233317385788735498) (lf 15301853284) (lf 99740291233317385788735498) (lf 99740291233317385788735498))))) (node (node (node (node (lf 77978150488493595035746308) (lf 13826089154) (lf 16644030584) (lf 77978150488493595035746308)) (node (lf 11879587985) (lf 7181475939) (lf 91269800181786) (lf 11879587985)) (node (lf 1319056) (lf 3408183) (lf 14899019870) (lf 1319056)) (node (lf 1482805) (lf 954848890023739420) (lf 1482805) (lf 1482805))) (node (node (lf 10000343173) (lf 1827023) (lf 91268592222216) (lf 10000343173)) (node (lf 954848892909928580) (lf 69826572574827) (lf 91270471270436) (lf 954848892909928580)) (node (lf 88859811120685952352403462) (lf 3359067) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577))) (node (node (lf 79174032212100) (lf 14497259716) (lf 93467883945996) (lf 79174032212100)) (node (lf 50029725442067) (lf 8523735103) (lf 96768432144426) (lf 50029725442067)) (node (lf 7046897673) (lf 94561892663303) (lf 7046897673) (lf 7046897673)) (node (lf 46734412161093) (lf 15435874362) (lf 46734412161093) (lf 46734412161093))) (node (node (lf 1695879) (lf 136903762043093) (lf 111060607123476) (lf 1695879)) (node (lf 88521223348365) (lf 3260687) (lf 130853695766576) (lf 88521223348365)) (node (lf 96768634470540) (lf 15301640216) (lf 96768634470540) (lf 96768634470540)) (node (lf 48933166964745) (lf 14228111444) (lf 48933166964745) (lf 48933166964745)))) (node (node (node (lf 1204359) (lf 13758980293) (lf 1080990361923141722) (lf 1204359)) (node (lf 1543675923) (lf 1892455) (lf 10335272986) (lf 1543675923)) (node (lf 11476983971) (lf 3547567) (lf 675614717875765256) (lf 11476983971)) (node (lf 101716973625493) (lf 11543199788) (lf 101716973625493) (lf 101716973625493))) (node (node (lf 11074183301) (lf 16040845519) (lf 9127313416) (lf 11074183301)) (node (lf 47832447000599) (lf 16108085454) (lf 11006427172) (lf 47832447000599)) (node (lf 1035927981061849222) (lf 3514795) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 136901614297269) (lf 12214599734) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 109960827576454) (lf 52232641470535) (lf 111060070252556) (lf 109960827576454)) (node (lf 85232590957989897410068490) (lf 1040497) (lf 11409080362) (lf 85232590957989897410068490)) (node (lf 1409195) (lf 126452897726554) (lf 1409195) (lf 1409195)) (node (lf 125908377182403) (lf 116554273030202) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 2214731789) (lf 136354006204616) (lf 90170020102166) (lf 2214731789)) (node (lf 87971467526284) (lf 3375385) (lf 573502) (lf 87971467526284)) (node (lf 4228259887) (lf 8456454168) (lf 4228259887) (lf 4228259887)) (node (lf 13490495625) (lf 1032282) (lf 13490495625) (lf 13490495625)))) (node (node (node (lf 1597587) (lf 1695823) (lf 131949851967578) (lf 1597587)) (node (lf 10403094675) (lf 1949927) (lf 122056126218266) (lf 10403094675)) (node (lf 6778429477) (lf 3375445) (lf 8191093033839028895752) (lf 6778429477)) (node (lf 34638441930791) (lf 1026915279752134700) (lf 34638441930791) (lf 34638441930791))) (node (node (lf 188423) (lf 5839167571) (lf 122054918258696) (lf 188423)) (node (lf 118209782145171) (lf 16175186096) (lf 96768163708966) (lf 118209782145171)) (node (lf 3288653833) (lf 3391859) (lf 3288653833) (lf 3288653833)) (node (lf 34638576050203) (lf 12214845494) (lf 34638576050203) (lf 34638576050203))) (node (node (lf 80999653353768227677749252) (lf 103367511432038939215151126) (lf 82473304375316) (lf 80999653353768227677749252)) (node (lf 1286173) (lf 3195139) (lf 130853293113386) (lf 1286173)) (node (lf 26941055131685) (lf 10469212184) (lf 26941055131685) (lf 26941055131685)) (node (lf 8412634141899923931268) (lf 126450951569466) (lf 8412634141899923931268) (lf 8412634141899923931268))) (node (node (lf 3288604689) (lf 53332690034775) (lf 101165136543766) (lf 3288604689)) (node (lf 4228112407) (lf 3277089) (lf 15972810814) (lf 4228112407)) (node (lf 4228243495) (lf 85767947239452) (lf 4228243495) (lf 4228243495)) (node (lf 50032947060803) (lf 16643981408) (lf 50032947060803) (lf 50032947060803)))) (node (node (node (lf 1409359877) (lf 6375989319) (lf 82472499068936) (lf 1409359877)) (node (lf 29139004497941) (lf 7047258185) (lf 96767761055776) (lf 29139004497941)) (node (lf 810742502000967812) (lf 3539285) (lf 882793492593016864) (lf 810742502000967812)) (node (lf 93696104703966975552176150) (lf 1026919677798645812) (lf 93696104703966975552176150) (lf 93696104703966975552176150))) (node (node (lf 1237127) (lf 1531272257522516036) (lf 84671790792716) (lf 1237127)) (node (lf 18143619768329) (lf 7986667575) (lf 111061815083046) (lf 18143619768329)) (node (lf 7046832165) (lf 3187075) (lf 7046832165) (lf 7046832165)) (node (lf 11732696719070564040734) (lf 14362001466) (lf 11732696719070564040734) (lf 11732696719070564040734))) (node (node (lf 774704907479523460) (lf 48934106603545) (lf 91269397528596) (lf 774704907479523460)) (node (lf 18143888187405) (lf 3244301) (lf 111062486171696) (lf 18143888187405)) (node (lf 97318390292645) (lf 8456192024) (lf 97318390292645) (lf 97318390292645)) (node (lf 98531217821735768159698950) (lf 13422805064) (lf 98531217821735768159698950) (lf 98531217821735768159698950))) (node (node (lf 1187981) (lf 1827030) (lf 122055857782806) (lf 1187981)) (node (lf 53328528777241) (lf 3375413) (lf 118760812511306) (lf 53328528777241)) (node (lf 11879678096) (lf 10469769244) (lf 11879678096) (lf 11879678096)) (node (lf 113263389532354) (lf 15436071014) (lf 113263389532354) (lf 113263389532354))))) (node (node (node (node (lf 1204357) (lf 1679437) (lf 1035937872303833160) (lf 1204357)) (node (lf 1319057) (lf 13134550210374361710628) (lf 93468823470106) (lf 1319057)) (node (lf 1335331) (lf 3522871) (lf 130856782774366) (lf 1335331)) (node (lf 31339638464533) (lf 85770363420700) (lf 31339638464533) (lf 31339638464533))) (node (node (lf 11074084997) (lf 1958095) (lf 93467615510536) (lf 11074084997)) (node (lf 954862087519248530) (lf 69826438324327) (lf 93469494558756) (lf 954862087519248530)) (node (lf 127005875298467) (lf 3440987) (lf 127005875298467) (lf 127005875298467)) (node (lf 3825655833) (lf 112162400469046) (lf 3825655833) (lf 3825655833))) (node (node (lf 900799099506311300) (lf 14497259668) (lf 96766418878476) (lf 900799099506311300)) (node (lf 50031738724379) (lf 8523604031) (lf 101166478721066) (lf 50031738724379)) (node (lf 1400875) (lf 9060433978) (lf 1400875) (lf 1400875)) (node (lf 55531042054213) (lf 868410) (lf 55531042054213) (lf 55531042054213))) (node (node (lf 13825605766) (lf 136903762043081) (lf 130851816718356) (lf 13825605766)) (node (lf 87971467575444) (lf 3293455) (lf 12348538936) (lf 87971467575444)) (node (lf 95119165653132) (lf 868376) (lf 95119165653132) (lf 95119165653132)) (node (lf 57729259986953) (lf 14362083414) (lf 57729259986953) (lf 57729259986953)))) (node (node (node (lf 1335431) (lf 13758980237) (lf 126452293746778) (lf 1335431)) (node (lf 1812111379) (lf 61029942616135) (lf 107762474844186) (lf 1812111379)) (node (lf 1351717) (lf 3227975) (lf 7231844327605877866504) (lf 1351717)) (node (lf 12349513876) (lf 94564040261676) (lf 12349513876) (lf 12349513876))) (node (node (lf 13221666949) (lf 16174932169) (lf 107761266884616) (lf 13221666949)) (node (lf 84022336846697872777953286) (lf 16040902862) (lf 111061680865316) (lf 84022336846697872777953286)) (node (lf 3288653861) (lf 3457381) (lf 3288653861) (lf 3288653861)) (node (lf 12416630964) (lf 125356540198966) (lf 12416630964) (lf 12416630964))) (node (node (lf 221195) (lf 65427317907527) (lf 122055186694156) (lf 221195)) (node (lf 1278107) (lf 1040481) (lf 111062083518506) (lf 1278107)) (node (lf 11544125602) (lf 7114276871) (lf 11544125602) (lf 11544125602)) (node (lf 117111747322053) (lf 126450683035706) (lf 117111747322053) (lf 117111747322053))) (node (node (lf 3288473613) (lf 52232909840411) (lf 91269531746326) (lf 3288473613)) (node (lf 2214846491) (lf 3195163) (lf 13556596798) (lf 2214846491)) (node (lf 3154468903) (lf 7527046286976412385308) (lf 3154468903) (lf 3154468903)) (node (lf 14564270217) (lf 15301640288) (lf 14564270217) (lf 14564270217)))) (node (node (node (lf 1597603) (lf 5302214727) (lf 1080990361923174502) (lf 1597603)) (node (lf 10403111059) (lf 1892518) (lf 10335617050) (lf 10403111059)) (node (lf 125905692565667) (lf 3391829) (lf 675621314945531924) (lf 125905692565667)) (node (lf 34638441930775) (lf 12080382004) (lf 34638441930775) (lf 34638441930775))) (node (node (lf 319495) (lf 6107603027) (lf 9127657480) (lf 319495)) (node (lf 117657878806662) (lf 811091) (lf 101166210285606) (lf 117657878806662)) (node (lf 7046832167) (lf 3539315) (lf 7046832167) (lf 7046832167)) (node (lf 1414164371814629402) (lf 1035927978309894198) (lf 1414164371814629402) (lf 1414164371814629402))) (node (node (lf 81000833945388945089052676) (lf 14497276054) (lf 84672327663636) (lf 81000833945388945089052676)) (node (lf 18143888236565) (lf 3547567) (lf 11811668016) (lf 18143888236565)) (node (lf 26941055131661) (lf 85769020735512) (lf 26941055131661) (lf 26941055131661)) (node (lf 56630687899719) (lf 126452293746746) (lf 56630687899719) (lf 56630687899719))) (node (node (lf 9731940489) (lf 69825498701915) (lf 10066837526) (lf 9731940489)) (node (lf 6375596055) (lf 3227943) (lf 13556596806) (lf 6375596055)) (node (lf 7449468967) (lf 85769020981276) (lf 7449468967) (lf 7449468967)) (node (lf 58829979623499) (lf 1032288) (lf 58829979623499) (lf 58829979623499)))) (node (node (node (lf 2483101701) (lf 7449731143) (lf 84671522357256) (lf 2483101701)) (node (lf 46732801155093) (lf 61030076801099) (lf 10737926176) (lf 46732801155093)) (node (lf 1026919682631049378) (lf 3359063) (lf 882793494874718240) (lf 1026919682631049378)) (node (lf 101717107859607) (lf 1116991671688314932) (lf 101717107859607) (lf 101717107859607))) (node (node (lf 1368199) (lf 1531272257522515988) (lf 87970325725196) (lf 1368199)) (node (lf 18143619751945) (lf 2040024) (lf 122056931524646) (lf 18143619751945)) (node (lf 3825606665) (lf 3219847) (lf 3825606665) (lf 3825606665)) (node (lf 1597507) (lf 737338) (lf 1597507) (lf 1597507))) (node (node (lf 918828891648401540) (lf 53332287348761) (lf 93468420816916) (lf 918828891648401540)) (node (lf 88521223397525) (lf 3162383) (lf 118759067680816) (lf 88521223397525)) (node (lf 97318390292621) (lf 13422362648) (lf 97318390292621) (lf 97318390292621)) (node (lf 1646665) (lf 13690994764) (lf 1646665) (lf 1646665))) (node (node (lf 10805715081) (lf 1827022) (lf 130851950936086) (lf 10805715081)) (node (lf 10625473221738958618640) (lf 3473717) (lf 122059347443786) (lf 10625473221738958618640)) (node (lf 16107577488) (lf 125354795368476) (lf 16107577488) (lf 16107577488)) (node (lf 113263389532354) (lf 16643981418) (lf 113263389532354) (lf 113263389532354))))))
set_option maxRecDepth 524288 in
private def p11405 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16202bc2c9056606c402780f302ee00cc03082df067a0b640bf8299099a12cc14983d7018e05ac111801b073e015a00fc04f09aa05340a88153002e042c10184b1040e083c00f805908a505fe159826f0a0615c40bf84ef099e06d4164834900ce02242a7417f856609bc2818571099e05cc0d880f3009e00cc031857500c201cc26e84ef036a0b240bf84f7030a140414783d68aeb0acc1378571099e13bc17283310616140c0b980f3036a06ee16481ba8ae715cc281457184de15c22b9c2990aba0f5a2b8c10d02a212f40858131095d15ae1158205002211b623682ac8567089c2b582ad056613840a185048adf01cc03584468ad709bc11382ad0ac60814008846c8ac7089c15682b309ba050c28045598286134a235c151001e11aa2a7c4dd099e01f42a6c44d02ca0d5e0ab835688db11b4100446b829a0544033810b08d514ee0ec848b849602da240c01100cd11b6119806688d701f40b4445b844e04340d54459855a0acc26d44578a0e094423f440984b2132423884d109aa0944164840888ab14f422743ff8a7a114a1acc4f1089209bc1ac416b89a21114137816a85870b0c27743b385920fb21c0c1b507010eae12384c902e613d20c4c0e503120f4c06680910a9906260c481b508e21344164825104f509b6121826c873f081c1004399817602c21c9c0eb071b15a424c4387889a114c13781fb854207ea1c2c2c904de0e1a123c171048d08861718339061e06fc00b803303c608840ed438185420b141ec436b8672153a1b3c55909f6085c28143598a7a13ba1abc1b507190cae03c816d099105de195817702f212e2195c4c302ea13d217dc4c9099e0b24137840e85870a8416142e787560fb40dc83be855704e4271426989aa053c258416b8a7a133a03cc17102d6135a00ec01b003a110c03c845c848f05e426a4221851a04aa0d8c2210a7506ae14b82ae834f135c0cc8472831f0b9c0a4832b05f506260c48498829f042c0a74189836a13520afc15f0299057626281b509ad053e0ae814e821f0214069800d0026025c0c781a281d7043c0c0804b031203ac04b80d301c200340d1810d02ca02140c7c17f00ce0614095418781a60254076410f8096025c087818708da03ac06780df0356116a0c3c04b0302158c0c4811d030e03ac06780df031e06b41ff41898026034a0c3c2cb080106161558294821f043c02580eb019e034c07080df002606441cc8111072605440b340eb80960d9c04b80eb017e02f406e845481d7025c23580bb01ba1162025c18101d612240c284810096107c09f8135091612140cf8469017a0d9a025c04b08ae00ec0128440830b012c22b8185083e00ec0128244830b03ac0a2c3b3091103ae025845701d600ec0c440eb883e05141238181033e03aa0a2c36708d202f40c2848081d7122c0a284968097026c02580eb031e069a075c1870906026c134841f007603ac01385410a5a035c1c04185810a0412025c18506ae122c0d882690096107a1abc1a906cd09a60c08367017611a40cf8247890a04e424b418781360604087819106ae061c24581b10096107c0988485033e11a40d5c0bb06cd012e04d803b01d606ac123824904d200a402540eb807603ac2ad854086af026c0878191073106ae0d5809d013e0e120d5c36b01420d5a0d3c48b06b206ac160839e830306040d3454d88fa0b2423f43f9800e008c068c0ed01a10ece0a18496836f0acc15641a7878e0ecc0c183f9021e069c0d2854d036e0e622a6c1a708ee0634231854d06cd069e27381a706cd0fe61fc856b032115b609e84968ad7037424643f9873212ac08a828b07f115362a680bb004e10b22a6c0b90176127c296842c88ef123404b8476862f0d0418b4189810215320c0c3c7076606e420040e38302062203cc09501c60342015c079005515a624382a1092514a60138568894b14a420f443f844e019a21ec22d04fd10ee10e84ba827704ec25240dd812a034a06bc43f01ba10ec06b843c81bb037406c8456887f116424080db087d15a601d8441810601120adc15b088211122b3c47108be109c2b2c0bb015d108e039806f083104be09781350845056e0ad8157094d158e00380d2816700d4030854901650c261258251050212fa0dbc189061206da2b0c0870209112e100820f0895105e14784168abf01d4039842088830554220455d897a0a4c27b42c38586104a2adc023004a03aa29ec2230a79156610d821f09ed155e08381508aab070412881dc8aa7034c00981508aa3038424e454f85d202ba29fc07f0a7d153601280448a97088c033454985d20ce41714547852a04aa072c04f00a2121a015c0e500551516011803f00890436086815081c30384067454382d2042c0a84229845209fa2a0c077008914fe01380448a7b083c10041218046011208fc11f0012048204bc09701a500ae015805c8a77087427d43438076012a183c02903d9091603f8044839f073c12242d785ae0c1a184c343061114e613482be86870d0c17e419b815a066a192c343064914de042817c863f0d0c18f425f857a097c05682548a6b08d411e45338076020402245318076021c0f7c1ef008d14be03f81028a5b01fc01d80448a57149c294c43304de10d20fec1c303f9149e112827e83db00ec04181ed008d07f6106822303f9149613a823904e1) (ReplayFast.packedGroup 6 0xbe09284db0002049410b821d09ba08a4270401f8002007c0d8802d043e0ffa016c5270a0d007e0008125005a133410e801f04521342016c21508d5000e23584c4800300bc0928005009e00cc0b58057021a0cac03082e1067e0bbc17c80a50122000c276839f065605ac02781b507a203340658001011e03540a4815302ae0554225802d054213da001c091014a05ac0278033005e049402b810d06560184170833f06220b7c19e82d9000a000c27a81fb09de14f4111835d0891000e04880a502d6013c019802f024a015c086832b00c20b8c19c830f05c20cfc18882f905de00140da83d107a6033406580030002023c06a814902a6055c0aa805d005a0e14153810703ba092c140402d88ce114c258802d02f1017600281b507a6013c03182250446041c1c382c900ba119c01684b0812300bc02b810d0156024426640ab827e131a048c0ab00ae043426480a502d600bc092832b000a0b9c086804f0326067c2048471050202440b940ab80ae043426480a509aa05ac0278033005e0494195806105ca0cc4194830b05c20cfc18882ef0246001406182250446062408384cf015609ec164824f049a0f4c20981b3053e0ae419a8341037a0c1409f819c814b05ac0278033005e049402b810d06560184170833f05f20bbc0528147028613ca0a3c03f000a013c0da80cd000205240ab822700ce01f40a18450814b04342ac4057814a00bc0a38057036a057202bc299024a00141e883d3079e0a9c02b417980fa01720aec1350971051e017814702fe12ca0a3c135005d029611381aa805f049426d812509ae03c40278033005e13940bc806105c20cfc1888005014a043426283d70a4e041a052c527082900be09284d701e2089c017810d08b213140a381e709c500be09284d701e2013c019801b00c20b8419f82ef09b6049426b80f1000a013c22d84c502ba051c06680cb03ca078c045808f01aa137c26c8461005e090c05244158532135c25a84e509c20d1e1648293081d051e0278033024a01e403082e306720c3c170833f05de051c002815d068e03340458003012207642458472882313841288472881b105420882a708190f5e26b838509c904961eb812487ff06ec27c43d7842a01a40db8366824b04940b5c52701e504960b58125021a00fc0028349073f0894266835909da13e41c2c1b505920f4a1acc22709f505ae092816b007e0d220b5c125021a013c019816b044e0eac0308359044a13c21acc2e1067e0c441138125021a0894083416b824a0434002804f0066089c1d5806105c20cfc188816b099213d403481fb09dd05ae00282c7000a0ecc0b54107800a013c28384d1020e13fc0fdc1c103f505ee29384d081e703c407984f0824b0014092808902f608541ac417b824a0224002817b09e208941ac417b824a022400280f302f60d660db84ed06a313d425c829305320d34033417b824a12e402780330446089c27784ed02ee13d40e0829300c20b8c19c830f03b6079c2794125800a049410a827f042a05ec0d88507043e0a8a0bdc215035504962938005024a06ac0bd84bf09860b24044835100cd05ee09281ab02f50d26044806685ef03641c2417b800a0a64151835905260d3420583cf081e06d416482a509a205ec2064125844e05dc16a80050532049425f84c305920d24207412581e2013c019806105c60ce417b800506b20a4c1e7840f036a06e416484d10aae04921acc0050a0e05ac163c1b5058e0f4a151c4f909f60a64164840f07a6104c1a882a3036a1054266817b829a05ec033427b859209ea16ac00509f212ec27d82c907a606d4266814f026212b2159c4b302be110a148c4c3051f0a4428442698892057c264410580c60412110c0610a9202c20fac4d502be114a0ddc21504fd05fe0a8810b02750016293800482e7092c059416b89aa0434261813104d1052e00f845b0999007e10b845b099d006e0b6817509690016159801f000a006c27881078296013c0788106829701ac22a41078a0e05cc27c821f0066018416f833d05b201a4270853d04460d74227401b803e0014268810d097e01a400d40058566007c28384ff000a01cc03584e1089e13c40af84d1054206d427c82950a0a0a3c1ea40c5897e141c27c829900b30a4c1ea4005803e13fc27882b3003e141c002810d07021342002c2b3003e141c10d804f01e200cc0bc806105c20cfc17c84bf000a134415081b50212052a002c01f097e0acc283821b009e03c4019817900c2001400dc13509c10016170833f05aa0b7c19e82d9003e013c019815f029a05442278153020e006c02c805503ea0314002401f856605fc00f81bb0442007c159817f037613d40b981b101e6013c019806105be0cf416c816b09ae0f5c1ac435d82ae0e7a0ddc0f3009e06d40dd806b07fe0b24021835c837705c40d8803300c20b94198830b00d206ec0d881710066018416f833d05b213941ff83d782ae088c1cfc39f00b10d2614784c0844301ac1ac416b82fe01a611180890902081200fc01f069205fa00fc01f0991015e261813509c9007e0bf82b3036203cc027803300ae007c01f810d099a091c03081fd0446132c110820480af01a4035816b02a2003c2a5401f856605dc0bf81b101e6013c019806105be0cf416c801f00ae0d260a88017040f088c10240598036)) (q (ReplayFast.packedGroup 6 0x3c427784b9099213d4150829909da010c14980c907a9000e028848d000a000a028c00501e50076028802f0096000414c801d085a13bc25c84ed09ea00ec0408293054201a4021401d805e0a64028804b003a068c0da8059097a11ec281855d03320e8202cc051005e012c00e81a3036a017414c805909860a841e34059833211e423f80b300b1017614c83a307420a84261828f09f50146017801d034613242598471033213542668299014a0b141db403388de065423a401d803a00bc025805d053200cc040803d00a213bc25c84ed09ea0d4414982a100d30f5406383890ab60112028c1b500a2140c2b982c904fe13fa028c27f036a014415083d905920312028c29909f6141c137805080970e34025405d805e0074112805d09de13fc28181b5059215ca02ec05d09e2141c0da82a10189017614c826f073e014402182a109e901460da838505220f3a019c001084a10b42198439036a0a8414c8059086100b61378001058e10b200ec01d0002109c01e801f848a156c297401d899e00bc26a821b096600dc00084270102121c01e801d01ca126c00f802d00c201b40908444805b135410d84b3006e0b8c19c830f005a0a04266824b038202940ee402d89aa12cc268826f00ba133200fc4d5099a089405284d105320bea00ec01d02e205bc25c401d80f61322002c22d035500060008005091a034c00a80690002001423b848d01a6025423180bb01160034009801f00e2014c00e84b9021a018c020802d01ee149c278402d806600b40304041842e13b2016c0330081007600f8005026a135a002c01f00020014016803f021a018c028801d0452000a00ec00100d60074248406b80d600740008033091211a4072849900e6087c03082e306720c3c1118205037e070c24781e303b2092c1288281092901ae0008033012e1224072849900e6087c03082e306720c3c1118205002a06fc0e1848f03c614ea028c03f045611b2016c01f000a01f400ec0d3002a081a002c00509ee01e400e810d003e00040758091000a0004075810d005a0a84266402d8286142200ec005020e025c00e80f508f1007600f8005003a04c426d401d80f205dc00f8005020e014400e8219043600b200ec14d02a6014c06980950116033c06a8071012e00cc03082df05c60cf419c82d905d201ac09a801d00aa110c0b0813a80d700cc2398461019612d2028c06b0249001603c801f000203ac002810d0156025c03880f9048e149c05580d3012a022c04b8367000203ac019805100a60184171833905d202cc04782a108ae0e64233408f8066117c04784d08167033423f40518066133c23d846509fe014405d82510441024626e84c505421392002c001000a000c1128122800b007c03c817700fa034c04a808b0026025c038800504fe01e40bb801f00fa025c03880d30026022c04a800506ce00cc09c806105c60ce4174809100f2007c0bb807d012e034c045807106ce04d4059413984b20a64029850308f613fc2ae8251069502ce26e81a708e6104402980b2800b0544002407d800212140008135091101e61138079019e034c006809500ce021c03e80ec826304d425e4123800209fc001407180e201cc2a8856e812311bc22e8309073101e600f80010289018e03c832b0989007e00080eb005e018c24684f501a6005400f82a100d3081c277401f803e018e01780910246043403180688247048c0488063020d049626181390a1101ae06980950116025c00080eb0066014c10d82a10966117c23880bb033202bc175833105ca0184038806b093603842224123812209fc017809100c60a640008499090a125404482c905260d4c03340ab80020e4a048c09100ca00bc086806901a6004c2a34069800203ac24c80690ad10246000822501d602441ac849101a6004c0a884cd054201a427b409180d20004001802f02ee03ac091809701a6068c009808b012a0544002807100d6024405582a1094203842264091853213440528090824700040758499090a15a40a781310905010609482e303260daa002c215000203ac019800500a20184171833905d2010415084bd08f6032c2324041806611fc23380cb0985001610a803300820014259847100a6066403085490acd041e000849081f303d423f847b019b0a8423840cb83321592055c4a301c2114a052c4d5052612ca048c4d5096611c41648199076d023e128839880f705d42594063819e034c006809500ce01ec04280ec805f089c0db401f800212342a984c8800b00042498553099d000e07a80f908fa025c24a4001805e0014000806b0006007c293844909ea13c429e82c2808712e427a829909da0a4c205401f803e00be0008073005e131408684b5000201cc155402f800a0004035800303ea149c134802f021a1344164804306d900be000806b0566149c00181f5000a00bc151805d85260a641a68348805f0014001829905aa0a4c207802f0592079c282402f8816103c20382a5045e1032001c227036e0004039800309ae007e0da8001000a010c1ad40018002001400f802f036201740da83d107a60aa4016405d800200bc0d881bb09e100be00f8001005e00fc2b5805d09da085c277405d842a0ab42b58005036a158c1e881f300ce08cc1e5402f8a4e01740178135097d0176000802f026a10ea02bc157071d) (ReplayFast.packedGroup 6 0x8601d8048803f07c4001401d800210ca00dc0010861004e000842e801f0004215400d800210b2004c001086d001613382be80070014004800309ba13a40a085008007000c0618097001206840c080050002014c00780e1019e034c06a80df0026003400d8477085a135c2248463006a01fc0378021003a043426482a102ae13d402a804105ba019c09684ed067208b4146830f0aaa13c200ec01b0972002400d84e7000a04cc26b401b8006025c00481a10036034c00680130251006e00180c3012e00240d08181000a003c00d80e1003a007c1838212801f000c002800f000210b4214816d00590026002800300020024069800d000e0914219842d0037014c06780df01aa038404b8001085210742118419083605b401a80f50042006c02a82db067e0b8403082190a4e10d200dc00102a6055c0a684268013000c00080290006000400d8005001204340318003001e00b604b80010852157c20e842101ea037420d808d0172000404b841d006a014c06780d501fe0bcc17a833906620ba417280b100c2092c10a8219050210d2004c00300020024014c00f0859002600180010012006e00784328013000c04b81a3000a0024007c0dd005a00ec2a0802880130b9c061818103f2014c00d80970012000421284290abe1074210819901ea0184171812f06720ba4007841b031a06ba007c08d017202ba002c005007e000c00780d30026043c094400f800a00fc0018001005e003c216402f800a00fc001802f001f0204007402f800a043401f80010866109c01784390542014421a82c90801001600180d3002605440018005012e068c0698007001a030c01b8180803f007c173401d803a00ca01bc085008a00042198427054200bc21c402d804a0fe2014c0ed019d001600180970346001200fc1f7074d00760cb8199096d001600280810076003e0228121000e00940684009806a00dc2374005818606040008433005e10e41508553084d000e00280030002107c29484890ada120a001c00500060434017804a800b003c00180050012135c000842d00fe043426484ef007e016402284ab02c60094011855b005205542318449003a13aa004c001085a01fc086803f0011003e0028003007e007c00781b5077e0004295400f801e000c01f810d000a0004213807f099e131402c804502c60094011855b0052117c222815b0996007610980db04120dba007c0050006043401f8085005e00740168009801e002429b402d800210cc1c08438803b00140428003021a00fc00084270242000c0028001021a109c007808502ce05f2007c03f0a7d0016001810d01ca001400784ef0992007427a82a109ea135c15a84f3052a13b41588416803b135c24f807501de0004216810d00c601042768039038201841718339061e089c157828d09e6076c0f0830709d5003e0028003021a00040078433005a008c027400f80060014007801d008e06d4021804f807e1102023c10d09aa04340bd826f076500760018005001e03c4086806301ca00fc1138083055e0a3400e81b50882010e01280230ab600a406b821306ea0ddc0fb8372803b131424d814b099a134c03a8039038201841718339061e076c09e81df00ae129a007c10d0002109c0388047036a003c11683c7077e0ab421881f7077610dc1188211077207842174005800a000c01f8050800b000c08680e5007e00040798005085a13bc264849f09e2020410c826f005e13d41d582a1069e13b40fd8311067e0b84030806d02421122002c00509fe00bc28182c90006043426784a1000210cc0278043089a03a40b384af01b205641b84005800600bc00e8081007e0a54002812a809f02042a240098242059a001c009090a000c2448137092d00260048003009e12e202bc0270091013e26b813709e500262b080030012006c02e84bd09ba128401b807500ae0004219803b0942140c078804f03620b2403083ed07920b7c063833d07060bc42ad80e9020201dc14181ef09f9017602e85270006002402f8069000210e425283b30869017e2a1814c80bb149c039402b859e0e0a007c00108720e042134009800600ac0a68151021605a4007800900ba1504000812f08490176000842900ee10fa023c1650002109c03c8428805700ac02340578a4e13fa023c4cf036a10f41df83c909fe09dc1e0402d899e153426e402b800601ec293807d0056011c0358527000200b421a4047836a000c00d80f1009e0594023805d02ae01bc1c78345072209bc0fc84bf00c204240c740478002129402b8418805706d40438527000210a4270803b04de01640b184a9071e0564223802300be00ac02381ed0a62073c23084d909be08ec1e6407d8002109c04381030ab614b203dc22704fe01ca03cc00106ae1062039c00300e201a40b280e900e606d403c83bf04de0d5c2274079893a111c27080d904de0dd2039c4450936134406c826f06f501c60008427094a06d41df406b804614b2034c0230076150202ec165088e113c137838f02b60166013852c8087009c299401d800210e4252843508420e14213815f01d20bdc20c4003808600042168003003a0542021c00302a2003c0218051811208940334043805e000c0a88043003b020400e4043853200042128439086212941a38434803b003c002c0090089000e00e80030096))) (q (q (ReplayFast.packedGroup 5 0x95a01ac0b504ae06b4136402f872e038c1e0401d80160072016c1ad0a7209940124011814204540c5803500220c02013c0270059006605b8018805b148428f81e30a25005e144820d0005005602d807d016e000c0828204802300e4016400b80160d0c01780030016005400b8011011a006a017c00b0686029c0064027804e07840f48510804b00940018295052e08ac0178204804f14740f3850e804b009400680270035011606780988033011400c811b051500c6144828b052e00c4043406980d2018a04dc0b3072d009e01380a703ae023a042c09b07ed01d604280750a15009e1f483a903720ef2012c027004a0642046c01303c20022042c0af017e023203ac0850a1900b615b8240804300b4010802500e9017602e809d06c100ee01d83ee813f0aec04f40b983920f8205bc1cb0511029e1d280a7077101ee04582488023004403d40198022006204ac1d10511024e0498094808f090c02340b383520d8a04cc0b5013102c616783e0815f1464042851a81570da4054c2cf06c5029605283fa813f08e413c8252807f097401f404b8306012a04ec09d013e0de2053c1b907b900d608a818b006a0a1a013c0270685020e041802c814b0ebc0dc83c281370eb40dc83c0812f0f7416783da812b0e74089838a812704540888394805f005c0174091803a070c001408f87fa0f140dc83b0811b02f428b408b800e00540ea408987ee0da407e8382810f049c08e4085817602e42894081812600a203fc1cd051101f60c380e880f7070c00c404f83d60afa01fc235057a02b401f825501860c840738317009d00fe15e80ad007e09ca032c1f700c901e60d682c080ef0984131835e80eb01fc076403f807e0952039c1f7041501c60d782c080df08e413a825e80db07dc10580370631019611c8064807f00fc193405f8446017c0ff406b84d60afa015c02b06f901a60d282c080cf02240be406584f209c201dc03b06fd018e03182d105960fda031c405059e0fd2030c25b057d017e0e1828880bb028404f835480b30fec16783ee80af0f8c16783e480ab015416782cd07e5015620182d307ed014e1f482cf07cd008e011839680a30fc41678400807703f41b24023859e0e6a00fc2370479007610280028023019401d8011040a007c00e4021804601dc0104025804a0d0a021c28b051200c4021404f813608fa01ac03505fd013613282be80970af40cd404980b603b2023c0a9000e029a022c1170515010e0e181d280670b5c01940418002129201fc33b064500f6186830280730cb418d403786660c4a01ac333065d00ce19b82b8805f00fc094402d80760132014c03d016d) (ReplayFast.packedGroup 4 0x9c018803a80830124073807d00f6034a00dc0830035004e02f82430025006e082801a8027020c00940358ac201040018083006a009a020c561008201a403c8223040101e610780e880d307f40348248808301040348003049101a605180d280830114010804d04fa0102008c0690021012e034804a80ef01a4060407180d2062a00dc0910027002400d8012802b026c00a406384ea09e41fb4007800e018a002c00500c50186030806280d70134029402f8a72018a00dc02f0035019e14d80a4804b009403b801e809b0134031400383fa000a02fc2bf00c500b603182c1057e00b40d7404383ce025a018c29d012d00be0f08096804f009c04b4025838a025a00ec081049100660e380968017000c005818504090056049802e800f00540038066802b0afc00c801d000e00c400a401d80e2006603c8019051207ac0124019856a01e411382670039005615a8227055d001e145811900e2013c14482bf000e07ac0354007802a013c14480070032010a027c07f012a017a00ac015009e01f603f805f8406000a027c01500860a24027806a80870014021800280b701e4031404787f602e41f2404587da0b3c1f540398106002201ac2cf0111005e001801700bd001e02280b504ae001c007c26700c5001e003834300d2003c05a8035008e)) (q (ReplayFast.packedGroup 3 0x15411880590062002200dc01b008a0074001800500a6015c02f825b0a6a0c54192801f07be0fdc03283f0803f0b3c29283e103ee100200ec00300b2015c0e48047059e0f7a00dc00300b2015c00c801b07be017c12d83f1008a01b400f401b80b202c40018057003201140018057004a0c6401b807300a1005601e807080130084004401380ae000e017802d006a000c00982fd063e017c12d804d008a09f41fb808300b601ac031809f009e047c049852300861452009c05b009e0052001c0830026006c020801d012a000c004401d8026006c020803507ee02a403e8083009a000c03a802901160072001c0830006) (q (ReplayFast.packedGroup 2 0x14c1fb805b076a001c07d8089008a09d401f4007802e000c02d83b5015a01dc176831f00de0112002c055010600240068007000a016c047806700710026002805b0015001600b80038006008c02b8059022a017c12d8009000a00640188011005500160018057000a014c02e8235047e005418e40098036) (ReplayFast.packedGroup 1 0x40308017000a017c00780ab000e004c001805300b60aec11a82cf07de0eb41f88285010a0f040c180330095001e00b80050156017c00780130006)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11405 : (runProg 5 (evenMask 217) (s11405,get4 s11405 0) p11405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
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
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  intro h20 h32 h64 h69 h76 h79 h84 h87 h94 h96 h99 h104 h112 h116 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u125 (R u121 Z2950 121) 125)
  have u113 := (R u125 (R u121 Z2958 121) 125)
  have u105 := (R u125 (R u121 Z2959 121) 125)
  have u89 := (R u125 (R u121 Z2960 121) 125)
  have u61 := (R u125 Z3124 125)
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u126 (R u125 Z3195 125) 126)
  have u118 := (R u126 (R u125 Z3197 125) 126)
  have u110 := (R u126 (R u125 Z3198 125) 126)
  have u127 := (R u126 (R u125 (R u121 Z3151 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3155 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3156 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3157 121) 125) 126)
  have u95 := (R (R (R (R (R Z1603 u79 79) u87 87) u93 93) u96 96) u127 127)
  have good : Claims4 f s11405 := ⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z1921 u69 69) u109 109) u117 117),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u1 Z15 1)⟩,⟨(R u71 Z366 71),(R (R (R Z2453 u79 79) u109 109) u127 127),(R u125 Z6236 125),(R u71 Z366 71)⟩,⟨(R Z782 u32 32),Z3569,(R u125 (R Z6668 u116 116) 125),(R Z782 u32 32)⟩,⟨(R u57 Z1242 57),(R (R (R Z4987 u32 32) u96 96) u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩⟩,⟨⟨(R u1 Z40 1),(R u7 Z1997 7),(R u125 Z5972 125),(R u1 Z40 1)⟩,⟨Z459,Z2735,(R u125 Z6328 125),Z459⟩,⟨(R Z916 u84 84),Z3718,(R (R Z7472 u99 99) u116 116),(R Z916 u84 84)⟩,⟨(R (R (R Z1390 u89 89) u95 95) u123 123),(R Z5426 u93 93),(R (R (R Z1390 u89 89) u95 95) u123 123),(R (R (R Z1390 u89 89) u95 95) u123 123)⟩⟩,⟨⟨Z141,(R (R Z2161 u46 46) u58 58),(R u125 Z6048 125),Z141⟩,⟨Z571,(R (R (R (R Z3119 u116 116) u122 122) u123 123) u128 128),(R u125 (R Z6444 u116 116) 125),Z571⟩,⟨(R u20 Z988 20),Z3875,(R u20 Z988 20),(R u20 Z988 20)⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5514 u32 32) u93 93) u96 96) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩⟩,⟨⟨(R u7 Z317 7),Z2253,(R u125 Z6128 125),(R u7 Z317 7)⟩,⟨Z680,Z3384,(R u125 Z6524 125),Z680⟩,⟨Z1108,(R (R (R Z4828 u32 32) u76 76) u96 96),Z1108,Z1108⟩,⟨Z1821,(R (R (R Z5607 u32 32) u96 96) u127 127),Z1821,Z1821⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1931,(R (R Z5795 u109 109) u127 127),(R u65 Z22 65)⟩,⟨(R u104 (R u71 Z370 71) 104),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R u125 Z6252 125),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u1 Z823 1),Z3589,(R u125 (R Z6712 u116 116) 125),(R u1 Z823 1)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5047 u117 117),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z65 65),(R u71 Z2018 71),(R u125 Z5988 125),(R u65 Z65 65)⟩,⟨(R Z492 u76 76),Z2839,(R u125 Z6360 125),(R Z492 u76 76)⟩,⟨(R (R Z964 u84 84) u87 87),Z3754,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨(R u20 Z1408 20),(R (R Z5434 u32 32) u96 96),(R u20 Z1408 20),(R u20 Z1408 20)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z2187 u105 105) u110 110) u122 122),(R u125 (R Z6068 u95 95) 125),(R Z190 u84 84)⟩,⟨Z615,Z3231,(R u125 (R Z6460 u95 95) 125),Z615⟩,⟨Z1044,(R (R Z4418 u93 93) u127 127),Z1044,Z1044⟩,⟨Z1729,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z1729,Z1729⟩⟩,⟨⟨Z334,Z2282,(R u125 Z6172 125),Z334⟩,⟨(R (R Z702 u94 94) u110 110),Z3425,(R u125 Z6548 125),(R (R Z702 u94 94) u110 110)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R (R (R Z4837 u32 32) u76 76) u96 96) u127 127),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z1834,(R (R (R Z5624 u32 32) u96 96) u127 127),Z1834,Z1834⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u104 Z1963 104),(R (R Z5832 u109 109) u117 117),(R u65 Z27 65)⟩,⟨(R u1 Z398 1),Z2623,(R u125 (R Z6268 u99 99) 125),(R u1 Z398 1)⟩,⟨(R u20 Z875 20),Z3663,(R Z6786 u99 99),(R u20 Z875 20)⟩,⟨(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R Z5231 u93 93) u117 117),(R (R (R Z1339 u89 89) u94 94) u122 122),(R (R (R Z1339 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z71 65),(R u104 Z2068 104),(R u125 (R Z6004 u99 99) 125),(R u65 Z71 65)⟩,⟨Z515,Z2885,(R u125 Z6400 125),Z515⟩,⟨(R u20 Z973 20),Z3823,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R Z5438 u32 32) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96),(R (R (R Z1446 u76 76) u84 84) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z2207,(R u125 (R Z6096 u116 116) 125),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z650 u69 69) u93 93) u109 109),(R u64 (R u62 Z3276 62) 64),(R u125 Z6484 125),(R (R (R Z650 u69 69) u93 93) u109 109)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R Z4646 u109 109) u127 127),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1755,(R (R (R Z5562 u93 93) u109 109) u117 117),Z1755,Z1755⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z2316 u46 46) u61 61),(R u125 Z6188 125),(R u7 Z339 7)⟩,⟨(R u7 Z719 7),Z3469,(R u125 (R Z6592 u95 95) 125),(R u7 Z719 7)⟩,⟨(R u7 Z1143 7),(R Z4936 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1871,(R (R (R (R Z5634 u32 32) u96 96) u112 112) u117 117),Z1871,Z1871⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u7 Z1992 7),(R u125 Z5956 125),(R (R u65 Z34 65) u69 69)⟩,⟨(R (R Z436 u89 89) u105 105),(R (R (R Z2665 u99 99) u113 113) u123 123),(R u125 Z6292 125),(R (R Z436 u89 89) u105 105)⟩,⟨Z908,Z3712,(R Z7080 u116 116),Z908⟩,⟨Z1358,(R (R (R Z5348 u32 32) u96 96) u117 117),Z1358,Z1358⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z2095 57),(R u125 Z6028 125),(R u7 (R u1 Z101 1) 7)⟩,⟨Z547,(R (R (R u57 Z2948 57) u58 58) u61 61),(R u125 (R Z6416 u95 95) 125),Z547⟩,⟨(R u20 Z980 20),Z3854,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z1566,(R (R (R Z5509 u32 32) u93 93) u96 96),Z1566,Z1566⟩⟩,⟨⟨Z270,(R (R (R Z2241 u99 99) u105 105) u123 123),(R u125 Z6112 125),Z270⟩,⟨Z654,Z3372,(R u125 Z6504 125),Z654⟩,⟨Z1082,(R (R Z4795 u76 76) u117 117),Z1082,Z1082⟩,⟨Z1787,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1787,Z1787⟩⟩,⟨⟨(R u71 Z362 71),Z2413,(R u125 (R Z6208 u99 99) 125),(R u71 Z362 71)⟩,⟨(R u7 Z725 7),Z3519,(R u125 (R Z6644 u99 99) 125),(R u7 Z725 7)⟩,⟨(R u7 Z1149 7),(R (R Z4981 u32 32) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1885,(R (R (R Z5639 u32 32) u96 96) u117 117),Z1885,Z1885⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z1922 u69 69) u109 109) u117 117),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u1 Z16 1)⟩,⟨(R u104 (R u71 Z367 71) 104),Z2461,(R u125 Z6240 125),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R Z806 u76 76) u79 79) u112 112),Z3570,(R u125 Z6672 125),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨(R u57 Z1248 57),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩⟩,⟨⟨(R u65 Z62 65),(R u104 (R u71 Z2007 71) 104),(R u125 Z5976 125),(R u65 Z62 65)⟩,⟨Z473,Z2826,(R u125 Z6348 125),Z473⟩,⟨Z917,Z3719,(R Z7564 u116 116),Z917⟩,⟨(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R Z5427 u93 93) u117 117),(R (R (R Z1393 u89 89) u95 95) u123 123),(R (R (R Z1393 u89 89) u95 95) u123 123)⟩⟩,⟨⟨(R u20 Z158 20),Z2177,(R u125 Z6052 125),(R u20 Z158 20)⟩,⟨Z599,(R u64 Z3219 64),(R u125 Z6448 125),Z599⟩,⟨(R u20 Z989 20),Z3881,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u65 Z1692 65),(R (R (R Z5515 u32 32) u93 93) u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩⟩,⟨⟨(R u71 Z322 71),Z2255,(R u125 (R Z6136 u95 95) 125),(R u71 Z322 71)⟩,⟨Z683,Z3385,(R u125 (R Z6528 u116 116) 125),Z683⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R (R (R Z4831 u32 32) u76 76) u96 96) u112 112),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z1822,(R (R (R Z5610 u32 32) u96 96) u112 112),Z1822,Z1822⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R Z5828 u109 109) u117 117),(R u65 Z23 65)⟩,⟨Z387,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R u125 Z6256 125),Z387⟩,⟨(R u65 Z843 65),Z3610,(R Z6746 u116 116),(R u65 Z843 65)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5201 u112 112),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩⟩,⟨⟨(R u65 Z66 65),(R u71 Z2019 71),(R u125 Z5992 125),(R u65 Z66 65)⟩,⟨Z493,Z2857,(R u125 (R Z6368 u95 95) 125),Z493⟩,⟨(R (R Z966 u84 84) u87 87),Z3756,(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u20 Z1414 20),(R (R (R Z5435 u32 32) u96 96) u109 109),(R u20 Z1414 20),(R u20 Z1414 20)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z2189,(R u125 (R Z6076 u99 99) 125),(R (R Z191 u76 76) u84 84)⟩,⟨Z623,(R u64 (R u62 Z3265 62) 64),(R u125 Z6464 125),Z623⟩,⟨Z1049,Z4603,Z1049,Z1049⟩,⟨Z1744,(R (R Z5534 u93 93) u109 109),Z1744,Z1744⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z2290 u76 76) u112 112),(R u125 Z6176 125),(R u7 Z335 7)⟩,⟨(R (R Z703 u94 94) u110 110),Z3427,(R u125 (R Z6572 u95 95) 125),(R (R Z703 u94 94) u110 110)⟩,⟨(R u7 Z1132 7),(R (R Z4864 u76 76) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u104 Z1855 104),(R (R (R (R Z5625 u32 32) u96 96) u109 109) u112 112),(R u104 Z1855 104),(R u104 Z1855 104)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z1975 u110 110) u118 118),(R (R (R Z5834 u109 109) u117 117) u127 127),(R u65 Z31 65)⟩,⟨(R u65 Z415 65),Z2632,(R u125 Z6272 125),(R u65 Z415 65)⟩,⟨(R u20 Z877 20),Z3675,(R Z6791 u116 116),(R u20 Z877 20)⟩,⟨Z1341,(R (R (R Z5243 u32 32) u96 96) u117 117),Z1341,Z1341⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R u104 Z2072 104),(R u125 Z6008 125),(R u7 (R u1 Z89 1) 7)⟩,⟨Z519,(R u104 Z2914 104),(R u125 Z6404 125),Z519⟩,⟨(R u20 Z975 20),Z3830,(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1459,(R (R (R Z5439 u32 32) u96 96) u117 117),Z1459,Z1459⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z2210,(R u125 Z6100 125),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109),(R u64 (R u62 Z3278 62) 64),(R u125 (R Z6488 u116 116) 125),(R (R (R (R Z651 u69 69) u79 79) u93 93) u109 109)⟩,⟨Z1076,(R Z4706 u127 127),Z1076,Z1076⟩,⟨Z1760,(R (R (R Z5565 u93 93) u109 109) u127 127),Z1760,Z1760⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z2318 u46 46) u61 61),(R u125 Z6192 125),(R u7 Z340 7)⟩,⟨(R u7 Z720 7),Z3471,(R u125 (R (R Z6596 u95 95) u116 116) 125),(R u7 Z720 7)⟩,⟨(R u7 Z1145 7),(R Z4968 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1874,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1874,Z1874⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u7 Z1993 7),(R u125 Z5960 125),(R u1 Z36 1)⟩,⟨Z440,(R u20 Z2670 20),(R u125 Z6304 125),Z440⟩,⟨Z909,Z3713,(R Z7200 u116 116),Z909⟩,⟨Z1364,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1364,Z1364⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2151,(R u125 Z6032 125),(R u71 (R u65 Z115 65) 71)⟩,⟨Z548,(R u57 Z3030 57),(R u125 (R Z6424 u99 99) 125),Z548⟩,⟨(R u20 Z982 20),Z3861,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1577 u32 32),(R (R (R Z5510 u32 32) u93 93) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩⟩,⟨⟨Z293,Z2242,(R u125 Z6116 125),Z293⟩,⟨Z657,Z3373,(R u125 (R Z6508 u99 99) 125),Z657⟩,⟨Z1088,(R (R (R Z4818 u76 76) u93 93) u109 109),Z1088,Z1088⟩,⟨Z1788,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1788,Z1788⟩⟩,⟨⟨(R u71 Z363 71),Z2427,(R u125 Z6212 125),(R u71 Z363 71)⟩,⟨Z758,Z3524,(R u125 (R Z6652 u99 99) 125),Z758⟩,⟨Z1224,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1224,Z1224⟩,⟨Z1897,(R (R (R Z5642 u32 32) u96 96) u127 127),Z1897,Z1897⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z1923 u69 69) u109 109) u117 117),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u1 Z18 1)⟩,⟨(R u71 Z368 71),(R u57 Z2512 57),(R u125 Z6244 125),(R u71 Z368 71)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),Z3574,(R u125 (R Z6704 u116 116) 125),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1288,(R Z5017 u117 117),Z1288,Z1288⟩⟩,⟨⟨(R u65 Z63 65),(R u104 (R u71 Z2012 71) 104),(R u125 Z5980 125),(R u65 Z63 65)⟩,⟨(R Z488 u76 76),Z2827,(R u125 Z6352 125),(R Z488 u76 76)⟩,⟨Z943,Z3733,Z943,Z943⟩,⟨Z1394,(R (R Z5431 u32 32) u96 96),Z1394,Z1394⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z2183 u105 105) u110 110) u122 122),(R u125 Z6056 125),(R (R Z188 u76 76) u84 84)⟩,⟨Z606,(R u64 Z3220 64),(R u125 Z6452 125),Z606⟩,⟨(R u20 Z990 20),(R Z4197 u93 93),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1723,(R (R (R Z5516 u32 32) u93 93) u96 96),Z1723,Z1723⟩⟩,⟨⟨(R u71 Z329 71),Z2271,(R u125 Z6148 125),(R u71 Z329 71)⟩,⟨Z689,Z3386,(R u125 Z6532 125),Z689⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R (R Z4832 u32 32) u76 76) u96 96),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z1827,(R (R (R Z5616 u32 32) u96 96) u127 127),Z1827,Z1827⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u104 Z1951 104),(R Z5829 u109 109),(R u65 Z25 65)⟩,⟨(R u1 Z389 1),Z2613,(R u125 (R Z6260 u95 95) 125),(R u1 Z389 1)⟩,⟨(R u65 Z849 65),Z3620,(R Z6762 u116 116),(R u65 Z849 65)⟩,⟨Z1328,(R (R (R Z5222 u32 32) u93 93) u96 96),Z1328,Z1328⟩⟩,⟨⟨(R u65 Z69 65),(R u71 Z2023 71),(R u125 (R Z5996 u95 95) 125),(R u65 Z69 65)⟩,⟨Z503,(R (R (R Z2875 u87 87) u117 117) u127 127),(R u125 (R Z6376 u99 99) 125),Z503⟩,⟨(R Z969 u87 87),Z3763,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1424,(R (R (R Z5436 u32 32) u96 96) u112 112),Z1424,Z1424⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z2200,(R u125 Z6080 125),(R (R Z192 u76 76) u84 84)⟩,⟨Z625,(R u64 (R u62 Z3266 62) 64),(R u125 (R Z6468 u99 99) 125),Z625⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z4630 u109 109),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z1746,(R (R Z5543 u93 93) u109 109),Z1746,Z1746⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z2294 u76 76) u112 112),(R u125 Z6180 125),(R u7 Z336 7)⟩,⟨(R (R Z704 u94 94) u110 110),Z3432,(R u125 (R (R Z6576 u95 95) u99 99) 125),(R (R Z704 u94 94) u110 110)⟩,⟨(R u7 Z1137 7),(R (R (R Z4882 u76 76) u109 109) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u104 Z1857 104),(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),(R u104 Z1857 104),(R u104 Z1857 104)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1977,(R (R Z5836 u109 109) u127 127),(R u65 Z32 65)⟩,⟨(R u65 Z418 65),(R (R (R (R Z2660 u99 99) u113 113) u116 116) u123 123),(R u125 Z6284 125),(R u65 Z418 65)⟩,⟨(R u20 Z879 20),Z3707,Z6803,(R u20 Z879 20)⟩,⟨Z1346,(R Z5292 u112 112),Z1346,Z1346⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z2086 57),(R u125 Z6020 125),(R u7 (R u1 Z99 1) 7)⟩,⟨Z535,(R (R (R Z2926 u116 116) u118 118) u128 128),(R u125 Z6408 125),Z535⟩,⟨(R u20 Z976 20),Z3835,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1461,(R (R (R Z5442 u32 32) u96 96) u127 127),Z1461,Z1461⟩⟩,⟨⟨Z268,Z2212,(R u125 Z6104 125),Z268⟩,⟨Z652,Z3319,(R u125 Z6492 125),Z652⟩,⟨Z1077,(R (R (R Z4738 u32 32) u76 76) u96 96),Z1077,Z1077⟩,⟨Z1761,(R (R Z5577 u93 93) u117 117),Z1761,Z1761⟩⟩,⟨⟨(R u7 Z342 7),Z2402,(R u125 Z6196 125),(R u7 Z342 7)⟩,⟨(R u7 Z722 7),Z3472,(R u125 (R Z6600 u95 95) 125),(R u7 Z722 7)⟩,⟨(R u7 Z1146 7),(R (R Z4971 u93 93) u109 109),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1876,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1876,Z1876⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u7 Z1995 7),(R u125 Z5964 125),(R u1 Z37 1)⟩,⟨Z452,(R u20 Z2682 20),(R u125 Z6308 125),Z452⟩,⟨(R Z911 u84 84),Z3715,(R Z7461 u99 99),(R Z911 u84 84)⟩,⟨Z1365,(R Z5397 u112 112),Z1365,Z1365⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2157 u46 46) u58 58),(R u125 Z6040 125),(R u71 (R u65 Z125 65) 71)⟩,⟨Z551,(R u57 Z3034 57),(R u125 Z6428 125),Z551⟩,⟨(R u20 Z983 20),Z3866,(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R Z1578 u32 32),(R (R (R Z5512 u32 32) u93 93) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩⟩,⟨⟨(R Z294 u69 69),Z2246,(R u125 Z6120 125),(R Z294 u69 69)⟩,⟨Z663,Z3375,(R u125 Z6512 125),Z663⟩,⟨Z1103,(R (R (R Z4825 u76 76) u93 93) u127 127),Z1103,Z1103⟩,⟨Z1791,(R (R (R Z5597 u32 32) u96 96) u127 127),Z1791,Z1791⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R (R (R Z2450 u79 79) u109 109) u112 112) u127 127),(R u125 Z6224 125),(R u104 (R u71 Z364 71) 104)⟩,⟨Z771,Z3563,(R u125 Z6660 125),Z771⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z4984 u32 32) u96 96) u112 112),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨(R (R Z1919 u69 69) u109 109),(R (R (R Z5646 u32 32) u96 96) u127 127),(R (R Z1919 u69 69) u109 109),(R (R Z1919 u69 69) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1924,(R Z5682 u109 109),(R u65 Z21 65)⟩,⟨(R u104 (R u71 Z369 71) 104),(R Z2584 u58 58),(R u125 Z6248 125),(R u104 (R u71 Z369 71) 104)⟩,⟨Z811,Z3579,(R u125 Z6708 125),Z811⟩,⟨Z1302,(R (R Z5035 u109 109) u127 127),Z1302,Z1302⟩⟩,⟨⟨(R u65 Z64 65),(R u104 (R u71 Z2013 71) 104),(R u125 Z5984 125),(R u65 Z64 65)⟩,⟨(R Z489 u76 76),Z2836,(R u125 Z6356 125),(R Z489 u76 76)⟩,⟨Z958,Z3737,Z958,Z958⟩,⟨(R u20 Z1402 20),(R (R Z5432 u32 32) u96 96),(R u20 Z1402 20),(R u20 Z1402 20)⟩⟩,⟨⟨(R Z189 u76 76),(R (R (R Z2185 u105 105) u110 110) u122 122),(R u125 Z6060 125),(R Z189 u76 76)⟩,⟨Z609,(R u64 Z3221 64),(R u125 Z6456 125),Z609⟩,⟨Z1023,(R (R Z4390 u93 93) u109 109),Z1023,Z1023⟩,⟨Z1726,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z1726,Z1726⟩⟩,⟨⟨(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87),Z2276,(R u125 Z6168 125),(R (R (R u71 (R Z333 u69 69) 71) u79 79) u87 87)⟩,⟨(R (R Z701 u94 94) u110 110),Z3388,(R u125 (R Z6536 u95 95) 125),(R (R Z701 u94 94) u110 110)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R (R Z4834 u32 32) u76 76) u96 96) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z1828,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1828,Z1828⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u104 Z1954 104),(R (R Z5831 u109 109) u127 127),(R u65 Z26 65)⟩,⟨(R u1 Z392 1),Z2619,(R u125 Z6264 125),(R u1 Z392 1)⟩,⟨Z864,Z3645,Z6785,Z864⟩,⟨(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R Z5227 u93 93) u109 109),(R (R (R Z1337 u89 89) u94 94) u122 122),(R (R (R Z1337 u89 89) u94 94) u122 122)⟩⟩,⟨⟨(R u65 Z70 65),(R u104 Z2062 104),(R u125 Z6000 125),(R u65 Z70 65)⟩,⟨Z514,(R (R (R Z2877 u87 87) u117 117) u127 127),(R u125 Z6380 125),Z514⟩,⟨(R u20 Z971 20),Z3780,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5437 u32 32) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2206,(R u125 Z6092 125),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109),(R u64 (R u62 Z3267 62) 64),(R u125 Z6472 125),(R (R (R (R Z649 u69 69) u79 79) u93 93) u109 109)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R Z4633 u109 109) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1749,(R (R Z5561 u93 93) u109 109),Z1749,Z1749⟩⟩,⟨⟨(R u7 Z337 7),Z2310,(R u125 Z6184 125),(R u7 Z337 7)⟩,⟨(R u7 Z707 7),Z3443,(R u125 (R Z6580 u95 95) 125),(R u7 Z707 7)⟩,⟨(R u7 Z1141 7),Z4926,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u104 Z1862 104),(R (R (R Z5632 u32 32) u96 96) u112 112),(R u104 Z1862 104),(R u104 Z1862 104)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u7 Z1990 7),(R Z5863 u117 117),(R u65 Z33 65)⟩,⟨(R u65 Z424 65),(R (R (R (R Z2663 u99 99) u113 113) u116 116) u123 123),(R u125 (R Z6288 u116 116) 125),(R u65 Z424 65)⟩,⟨Z897,Z3708,(R Z7051 u116 116),Z897⟩,⟨Z1347,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1347,Z1347⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z2089 57),(R u125 (R Z6024 u116 116) 125),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z541 u76 76) u79 79),(R u57 Z2945 57),(R u125 Z6412 125),(R (R Z541 u76 76) u79 79)⟩,⟨(R u20 Z977 20),Z3841,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩⟩,⟨⟨Z269,(R (R (R Z2239 u99 99) u105 105) u123 123),(R u125 Z6108 125),Z269⟩,⟨Z653,Z3339,(R u125 (R Z6500 u95 95) 125),Z653⟩,⟨Z1079,(R (R Z4747 u76 76) u117 117),Z1079,Z1079⟩,⟨Z1773,(R (R Z5580 u93 93) u127 127),Z1773,Z1773⟩⟩,⟨⟨(R u71 Z361 71),Z2404,(R u125 (R Z6200 u95 95) 125),(R u71 Z361 71)⟩,⟨(R u7 Z723 7),Z3501,(R u125 (R Z6632 u99 99) 125),(R u7 Z723 7)⟩,⟨(R u7 Z1148 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1879,(R (R (R (R Z5637 u32 32) u96 96) u112 112) u127 127),Z1879,Z1879⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u7 Z1996 7),(R u125 Z5968 125),(R u1 Z38 1)⟩,⟨Z456,Z2731,(R u125 (R Z6316 u95 95) 125),Z456⟩,⟨(R Z912 u84 84),Z3716,(R Z7466 u116 116),(R Z912 u84 84)⟩,⟨Z1375,(R Z5413 u117 117),Z1375,Z1375⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z2159 u46 46) u58 58),(R u125 Z6044 125),(R u71 (R u65 Z126 65) 71)⟩,⟨Z557,(R (R (R (R Z3118 u116 116) u122 122) u123 123) u128 128),(R u125 Z6440 125),Z557⟩,⟨(R u20 Z987 20),Z3868,(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1659,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z1659,Z1659⟩⟩,⟨⟨(R Z296 u69 69),Z2249,(R u125 Z6124 125),(R Z296 u69 69)⟩,⟨Z679,Z3382,(R u125 Z6520 125),Z679⟩,⟨Z1105,(R (R (R Z4826 u32 32) u76 76) u96 96),Z1105,Z1105⟩,⟨Z1818,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1818,Z1818⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R (R Z2451 u79 79) u109 109) u112 112) u127 127),(R u125 Z6232 125),(R u71 Z365 71)⟩,⟨(R Z779 u32 32),Z3568,(R u125 Z6664 125),(R Z779 u32 32)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R Z4985 u32 32) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨(R (R Z1920 u69 69) u117 117),(R (R (R Z5648 u32 32) u96 96) u117 117),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11405 ok11405)
