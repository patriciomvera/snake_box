import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def s42391 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195179) (lf 1044953872617635888) (lf 57349)) (node (lf 106113677893777) (lf 136348502523990) (lf 106113677893777) (lf 106113677893777)) (node (lf 6644392003) (lf 900825484362317888) (lf 6644392003) (lf 6644392003)) (node (lf 7181492323) (lf 1044943974596919308) (lf 7181492323) (lf 7181492323))) (node (node (lf 9740205152082650513412) (lf 3277145) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1400875) (lf 102266795671606) (lf 1400875) (lf 1400875)) (node (lf 119310502125765) (lf 127552476585992) (lf 119310502125765) (lf 119310502125765)) (node (lf 128108541542600) (lf 1044957169273520148) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 5436219409) (lf 3539325) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 981870486713958428) (lf 12550856883) (lf 12550856883)) (node (lf 14966972615) (lf 828747002958528520) (lf 14966972615) (lf 14966972615)) (node (lf 958565) (lf 1044953870872805398) (lf 958565) (lf 958565))) (node (node (lf 102815008776339) (lf 102258474024971) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548475) (lf 100061329932340) (lf 1548475) (lf 1548475)) (node (lf 104576584825608357357961290) (lf 1044946173351772168) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3318163) (lf 127555698196516) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1335429) (lf 3408183) (lf 972886383511928902) (lf 1335429)) (node (lf 3422871587) (lf 1053965467167572064) (lf 3422871587) (lf 3422871587)) (node (lf 13490495683) (lf 9150639008433912496192) (lf 13490495683) (lf 13490495683)) (node (lf 13134604253569890156580) (lf 7305604288900155785236) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 12684976293) (lf 126456320278586) (lf 12684976293) (lf 12684976293)) (node (lf 119311039013001) (lf 122058139721822) (lf 119311039013001) (lf 119311039013001)) (node (lf 130857656139978) (lf 7305631311597431685142) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 5570207763) (lf 1105960) (lf 5570207763) (lf 5570207763)) (node (lf 105015777091763) (lf 8043645193033766928412) (lf 105015777091763) (lf 105015777091763)) (node (lf 1008921229322158224) (lf 1044923083607244808) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1693419988264583256) (lf 127555698114586) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10478164982626875817996) (lf 9060401204) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 106115691405487) (lf 1117002666804314164) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510321693) (lf 7010429357724455305228) (lf 6510321693) (lf 6510321693)) (node (lf 3244301) (lf 891813892429758502) (lf 3244301) (lf 3244301)))) (node (node (node (lf 4630585349) (lf 3473729) (lf 7969930293024530235454) (lf 4630585349)) (node (lf 10773132748219717271556) (lf 105563585773596) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 47834058006599) (lf 9150611991234194735176) (lf 47834058006599) (lf 47834058006599)) (node (lf 61029808136231) (lf 7674593213570546450452) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 3539307) (lf 253963) (lf 253963)) (node (lf 7449485359) (lf 128656283091016) (lf 7449485359) (lf 7449485359)) (node (lf 14698504387) (lf 5534689829625983565832) (lf 14698504387) (lf 14698504387)) (node (lf 131407411994831) (lf 7969741119849947774998) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10182836931262867980292) (lf 1138774) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9076653869361651925158) (lf 8634058096983858167836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 118761350267028) (lf 8191102041038283653128) (lf 118761350267028) (lf 118761350267028)) (node (lf 1007675) (lf 828759099197227040) (lf 1007675) (lf 1007675))) (node (node (lf 846764701413179532) (lf 1116992771199516683) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 35738356162593) (lf 8265042165009354391606) (lf 35738356162593) (lf 35738356162593)) (node (lf 1008928926708908190) (lf 7674521151578461880332) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3227927) (lf 1044943976341749798) (lf 3227927) (lf 3227927)))) (node (node (node (lf 13221798021) (lf 3457353) (lf 8191327257303536304202) (lf 13221798021)) (node (lf 88859811120685952352403462) (lf 15033172008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1646665) (lf 8634103167064992415834) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 7674728321559367811092) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 3252619) (lf 1433735) (lf 1433735)) (node (lf 16040583343) (lf 136354475212896) (lf 16040583343) (lf 16040583343)) (node (lf 5436465223) (lf 5682272789415183171592) (lf 5436465223) (lf 5436465223)) (node (lf 974931) (lf 7674701301061115166742) (lf 974931) (lf 974931))) (node (node (lf 819742003734659206) (lf 85770966990876) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104751532957909018) (lf 1026926274868150312) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287348809) (lf 999900281473581064) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753998954686) (lf 1044942876427452448) (lf 140753998954686) (lf 140753998954686))) (node (node (lf 10671579287) (lf 1116998269764829248) (lf 10671579287) (lf 10671579287)) (node (lf 141300197695665) (lf 8043645209526441345082) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025179297) (lf 7305676342096147333132) (lf 123710025179297) (lf 123710025179297)) (node (lf 3211553) (lf 936849889374634032) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548869) (lf 3326251) (lf 972881985465417790) (lf 548869)) (node (lf 864779649745649808) (lf 1026940571136852058) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14161584323) (lf 9150485886046581620800) (lf 14161584323) (lf 14161584323)) (node (lf 15369789635) (lf 5903633724897170210836) (lf 15369789635) (lf 15369789635))) (node (node (lf 900799099506311300) (lf 3440987) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 119858981978166) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035271) (lf 891789699885613068) (lf 128107132035271) (lf 128107132035271)) (node (lf 1925227) (lf 828747003898052630) (lf 1925227) (lf 1925227))) (node (node (lf 14026940557) (lf 85770966892555) (lf 14026940557) (lf 14026940557)) (node (lf 12550824083) (lf 6863008536317934354460) (lf 12550824083) (lf 12550824083)) (node (lf 53331750412361) (lf 7674539163777948139528) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 7231844337501482516506) (lf 8121147479) (lf 8121147479))) (node (node (lf 8043618172539944263818) (lf 9060401192) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1548445) (lf 102260353220660) (lf 1548445) (lf 1548445)) (node (lf 104576584825607806998102042) (lf 1044953869933281288) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3482023) (lf 1044943976207532068) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597575) (lf 3440955) (lf 972888582535184458) (lf 1597575)) (node (lf 12013838499) (lf 1035953265466703883) (lf 12013838499) (lf 12013838499)) (node (lf 1646789) (lf 1035937872303800392) (lf 1646789) (lf 1646789)) (node (lf 128108474425509) (lf 7231844334202947633172) (lf 128108474425509) (lf 128108474425509))) (node (node (lf 1206980094371930122) (lf 3424613) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11879620749) (lf 12885606464) (lf 11879620749) (lf 11879620749)) (node (lf 8560226109437932765320) (lf 127556637384774) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1071985919098699946) (lf 1044923084546768918) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 10134659219) (lf 1138740) (lf 10134659219) (lf 10134659219)) (node (lf 135802505339063) (lf 900805693153017884) (lf 135802505339063) (lf 135802505339063)) (node (lf 5839151123) (lf 7305649318299359805448) (lf 5839151123) (lf 5839151123)) (node (lf 141303956300009) (lf 7969885237237047148570) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 103914654638235) (lf 119852807651339) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691372703) (lf 1026940568519524404) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690001999) (lf 7674512144379207122956) (lf 53332690001999) (lf 53332690001999)) (node (lf 3162383) (lf 999900283486847014) (lf 3162383) (lf 3162383)))) (node (node (node (lf 2483200005) (lf 3457347) (lf 1044943978355015748) (lf 2483200005)) (node (lf 125355399856260) (lf 123155772080156) (lf 125355399856260) (lf 125355399856260)) (node (lf 98531217785703672605851654) (lf 1035947767908483158) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777123) (lf 7305703368091958116372) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 647199) (lf 3342703) (lf 647199) (lf 647199)) (node (lf 4228243495) (lf 15301640278) (lf 4228243495) (lf 4228243495)) (node (lf 8634058124478159274122) (lf 6124985639985762959368) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911023) (lf 7305703369191469744150) (lf 16040911023) (lf 16040911023))) (node (node (lf 10537312389) (lf 15033491552) (lf 10537312389) (lf 10537312389)) (node (lf 9076653868811560468630) (lf 8486529180390187106332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232775720983) (lf 7969759126551875895304) (lf 52232775720983) (lf 52232775720983)) (node (lf 2105533) (lf 1044931881311010848) (lf 2105533) (lf 2105533))) (node (node (lf 4228128799) (lf 981886979388424203) (lf 4228128799) (lf 4228128799)) (node (lf 175926222913568) (lf 1035927976699150390) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332689952801) (lf 828747003226963980) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 1044953871946547238) (lf 3162395) (lf 3162395)))) (node (node (node (lf 188423) (lf 3244363) (lf 1044957173836922968) (lf 188423)) (node (lf 127005875364007) (lf 16643981352) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852103) (lf 9150612004428334268512) (lf 48933703852103) (lf 48933703852103)) (node (lf 9076870068535266394310) (lf 7969885233938512265236) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1695919) (lf 3449251) (lf 1695919) (lf 1695919)) (node (lf 4362477615) (lf 136354877866086) (lf 4362477615) (lf 4362477615)) (node (lf 6375989323) (lf 6272568599774962565128) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 7969876227838769135638) (lf 811091) (lf 811091))) (node (node (lf 819742003734659206) (lf 837755296490422283) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105016045559963) (lf 1117002666804314152) (lf 105016045559963) (lf 105016045559963)) (node (lf 1549291054346977352) (lf 7969849198544423469064) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 2105569) (lf 7969930276531855818784) (lf 2105569) (lf 2105569))) (node (node (lf 14966579351) (lf 981894675969933323) (lf 14966579351) (lf 14966579351)) (node (lf 9445602264933595545776) (lf 8043681238323460374586) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345441489) (lf 1044931879968833548) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195173) (lf 7305766433879904206896) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 548875) (lf 3260721) (lf 891820490707484740) (lf 548875)) (node (lf 1008911880453079184) (lf 1117012562409111559) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235342531) (lf 8412697187890150195264) (lf 15235342531) (lf 15235342531)) (node (lf 15504007331) (lf 7231799298206673846292) (lf 15504007331) (lf 15504007331))) (node (node (lf 106507) (lf 3178845) (lf 106507) (lf 106507)) (node (lf 15771984035) (lf 128655075131446) (lf 15771984035) (lf 15771984035)) (node (lf 128106595147913) (lf 972859991139221526) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609034) (lf 8191048005539336503318) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 11879587985) (lf 102263641554955) (lf 11879587985) (lf 11879587985)) (node (lf 11363716796102272647188) (lf 8486322014807327686684) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 53331750363153) (lf 6125039683181291503624) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986667575) (lf 828753601236353050) (lf 7986667575) (lf 7986667575))) (node (node (lf 18143888236565) (lf 125353654517800) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738356211759) (lf 900825483422728244) (lf 35738356211759) (lf 35738356211759)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (node (lf 3178761) (lf 1071984265669754916) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3162431) (lf 127557308973136) (lf 1335443)) (node (lf 15235080355) (lf 1053968763756265483) (lf 15235080355) (lf 15235080355)) (node (lf 13490495621) (lf 8486484168583169130568) (lf 13490495621) (lf 13490495621)) (node (lf 127558718603428) (lf 1044923084412551188) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 1187981) (lf 3408231) (lf 1187981) (lf 1187981)) (node (lf 96768433094796) (lf 126456722931776) (lf 96768433094796) (lf 96768433094796)) (node (lf 58829174300739) (lf 5682227753418909384712) (lf 58829174300739) (lf 58829174300739)) (node (lf 1957999) (lf 7674584207470803320854) (lf 1957999) (lf 1957999))) (node (node (lf 10403111059) (lf 12483354682) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841255) (lf 8486403079600620503068) (lf 105015642841255) (lf 105015642841255)) (node (lf 14698569923) (lf 6272640657369000624136) (lf 14698569923) (lf 14698569923)) (node (lf 141303956185273) (lf 1044925284241145888) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 88521223348365) (lf 136348502523956) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015911309471) (lf 1035953265466703924) (lf 105015911309471) (lf 105015911309471)) (node (lf 12913153249393488019486) (lf 8781316788803793485836) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3293455) (lf 7305793449980110340134) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10000343173) (lf 3260741) (lf 8191327254005001420868) (lf 10000343173)) (node (lf 56628003282983) (lf 136349911810076) (lf 56628003282983) (lf 56628003282983)) (node (lf 113812943986883) (lf 1035953265466703958) (lf 113812943986883) (lf 113812943986883)) (node (lf 131407277777095) (lf 1044931880505704468) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 1187975) (lf 3457393) (lf 1187975) (lf 1187975)) (node (lf 11879702695) (lf 123159932829786) (lf 11879702695) (lf 11879702695)) (node (lf 14027366541) (lf 7231790284410349322248) (lf 14027366541) (lf 14027366541)) (node (lf 7449747505) (lf 1044931880639922198) (lf 7449747505) (lf 7449747505))) (node (node (lf 47832446984211) (lf 15301640203) (lf 47832446984211) (lf 47832446984211)) (node (lf 136352328261814) (lf 1008906378532012072) (lf 136352328261814) (lf 136352328261814)) (node (lf 47834326425623) (lf 7969786148149640167432) (lf 47834326425623) (lf 47834326425623)) (node (lf 17248936127) (lf 972878685319921696) (lf 17248936127) (lf 17248936127))) (node (node (lf 6375596059) (lf 1053944576715079738) (lf 6375596059) (lf 6375596059)) (node (lf 106115691389105) (lf 8486484158687564480566) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332287299617) (lf 7969687071156861091852) (lf 53332287299617) (lf 53332287299617)) (node (lf 3293467) (lf 936849888971980842) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1237127) (lf 3211601) (lf 1237127) (lf 1237127)) (node (lf 1035927981531652230) (lf 13422362676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 44535120437257) (lf 666607519896076296) (lf 44535120437257) (lf 44535120437257)) (node (lf 9076870068535266164902) (lf 8191264177221939052564) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 2214731789) (lf 3187075) (lf 2214731789) (lf 2214731789)) (node (lf 12953460911) (lf 981870486713860124) (lf 12953460911) (lf 12953460911)) (node (lf 7449862223) (lf 7305586267904576503816) (lf 7449862223) (lf 7449862223)) (node (lf 2023651) (lf 7674737329858134196246) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 981870486713761803) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 105015911211163) (lf 1008926169741606952) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711950553) (lf 8191237149027105013768) (lf 16711950553) (lf 16711950553)) (node (lf 17248821441) (lf 1044926384021225508) (lf 17248821441) (lf 17248821441))) (node (node (lf 53328528777233) (lf 1035937872303685643) (lf 53328528777233) (lf 53328528777233)) (node (lf 1597507) (lf 9150485882748046737466) (lf 1597507) (lf 1597507)) (node (lf 1153045214564909264) (lf 972878683977744396) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3227943) (lf 7453376415266868084784) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424565) (lf 999906881764573252) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1026943867054456839) (lf 2885984291) (lf 2885984291)) (node (lf 1459221259681833026) (lf 8412724209487914467392) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 1876069) (lf 8191029990041315360788) (lf 1876069) (lf 1876069))) (node (node (lf 1155211) (lf 3318163) (lf 1155211) (lf 1155211)) (node (lf 8633913991695749628042) (lf 12482953274) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 128107668906181) (lf 101166210834470) (lf 128107668906181) (lf 128107668906181)) (node (lf 131407411962059) (lf 6493974572352735019030) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1204243) (lf 10469212167) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 8264979100320919928860) (lf 34638307581975) (lf 34638307581975)) (node (lf 15101206729) (lf 7305631303900850290696) (lf 15101206729) (lf 15101206729)) (node (lf 2023655) (lf 7305703371390492999706) (lf 2023655) (lf 2023655))) (node (node (lf 18143888187405) (lf 136348502523944) (lf 18143888187405) (lf 18143888187405)) (node (lf 11732417495893935505438) (lf 1026926274868150324) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 120410617757850) (lf 6124985642184786214924) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293449) (lf 7969786164642314584102) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1089541) (lf 3350935) (lf 8191237178713918963774) (lf 1089541)) (node (lf 1351717) (lf 10469310492) (lf 1351717) (lf 1351717)) (node (lf 15369543813) (lf 8486511190180933402696) (lf 15369543813) (lf 15369543813)) (node (lf 1892455) (lf 7674584206371291693076) (lf 1892455) (lf 1892455))) (node (node (lf 1286285) (lf 3391851) (lf 1286285) (lf 1286285)) (node (lf 1433647) (lf 119860189937736) (lf 1433647) (lf 1433647)) (node (lf 99740291233317385788735498) (lf 7305541231908302716936) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7449927727) (lf 828753600967917590) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 12885426187) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322663) (lf 1008892084881113116) (lf 135802505322663) (lf 135802505322663)) (node (lf 14161584277) (lf 7231871349203642138632) (lf 14161584277) (lf 14161584277)) (node (lf 1153058410315186360) (lf 7305658338692754096160) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 720662262378037388) (lf 1008906381149601846) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12819292335) (lf 8264979114614571089974) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 828744804203675660) (lf 15101321423) (lf 15101321423)) (node (lf 3227925) (lf 7453376409769309945894) (lf 3227925) (lf 3227925)))) (node (node (node (lf 11074117765) (lf 3227975) (lf 8191291226307494019142) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 12885426216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 8486511200076538052698) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 128108608413863) (lf 7674701299961603538964) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 1302667) (lf 3359091) (lf 1302667) (lf 1302667)) (node (lf 12819226795) (lf 136354072559706) (lf 12819226795) (lf 12819226795)) (node (lf 13557596300) (lf 7969660047360073564168) (lf 13557596300) (lf 13557596300)) (node (lf 202317522141232) (lf 936849887629803542) (lf 202317522141232) (lf 202317522141232))) (node (node (lf 10256777044238822162438) (lf 15704612970) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 1531963) (lf 981886979388424232) (lf 1531963) (lf 1531963)) (node (lf 65426780905495) (lf 891813890416492552) (lf 65426780905495) (lf 65426780905495)) (node (lf 16577716415) (lf 7305793446681575456800) (lf 16577716415) (lf 16577716415))) (node (node (lf 10805829787) (lf 105558888153099) (lf 10805829787) (lf 10805829787)) (node (lf 106115557171377) (lf 8634103147273783115830) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738332016672) (lf 7969714092754625363980) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3440925) (lf 855785096081817648) (lf 3440925) (lf 3440925)))) (node (node (node (lf 40134926016521) (lf 3359063) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 15301640244) (lf 26940786663433) (lf 26940786663433)) (node (lf 12101460469257547055112) (lf 891787500862357512) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835915977) (lf 1044949472692011028) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 3288473609) (lf 3416479) (lf 3288473609) (lf 3288473609)) (node (lf 3691421747) (lf 837755296490618908) (lf 3691421747) (lf 3691421747)) (node (lf 16040730831) (lf 8191029983444245594120) (lf 16040730831) (lf 16040730831)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763))) (node (node (lf 120407194837147) (lf 1035913683047514123) (lf 120407194837147) (lf 120407194837147)) (node (lf 855787295844155546) (lf 1117012562409111592) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1794139) (lf 8191246156226359771144) (lf 1794139) (lf 1794139)) (node (lf 3227907) (lf 7969786163542802956324) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652048) (lf 125351037157387) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5033746499) (lf 9150566947541339553850) (lf 5033746499) (lf 5033746499)) (node (lf 1153045214162190496) (lf 7453376395475658784780) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3408169) (lf 1044943977012838448) (lf 3408169) (lf 3408169)))))) (node (node (node (node (node (lf 90117) (lf 3244331) (lf 1071984266475061296) (lf 90117)) (node (lf 123705863938193) (lf 136347495612427) (lf 123705863938193) (lf 123705863938193)) (node (lf 97322144410151951708749891) (lf 8043681241621995257920) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7181459523) (lf 7969930265536739541004) (lf 7181459523) (lf 7181459523))) (node (node (lf 9740205152083120300038) (lf 3342681) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 10994520702000933650442) (lf 105565330604086) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 128106595147973) (lf 127552476635144) (lf 128106595147973) (lf 128106595147973)) (node (lf 1117020816129425608) (lf 5903651740395191353366) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 9731940489) (lf 3383707) (lf 9731940489) (lf 9731940489)) (node (lf 12282388643) (lf 1008892084880834588) (lf 12282388643) (lf 12282388643)) (node (lf 16040714439) (lf 7010456377123196321800) (lf 16040714439) (lf 16040714439)) (node (lf 958517) (lf 1044957169407737878) (lf 958517) (lf 958517))) (node (node (lf 120409073868947) (lf 102263909990440) (lf 120409073868947) (lf 120409073868947)) (node (lf 12685107357) (lf 981884780365135924) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 7969930263337716285448) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3326211) (lf 1044942876695887908) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1597573) (lf 3522871) (lf 999907981276201030) (lf 1597573)) (node (lf 6644097059) (lf 1053965465221333003) (lf 6644097059) (lf 6644097059)) (node (lf 1614019) (lf 981894675970048072) (lf 1614019) (lf 1614019)) (node (lf 107598678076771388835266596) (lf 8191048004439824875540) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 9887580933094851559428) (lf 3514795) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11476967565) (lf 128655343566906) (lf 11476967565) (lf 11476967565)) (node (lf 128107132035209) (lf 15570763899) (lf 128107132035209) (lf 128107132035209)) (node (lf 130857656139946) (lf 7674566193072293806102) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1812127763) (lf 327691) (lf 1812127763) (lf 1812127763)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728595) (lf 6125057697579801018376) (lf 1728595) (lf 1728595)) (node (lf 206716307161204) (lf 7305793443383040573466) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 10478164982626875768844) (lf 5771788299) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115691405471) (lf 119852807929908) (lf 106115691405471) (lf 106115691405471)) (node (lf 1567305453124927516) (lf 7231790286609372577804) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3260685) (lf 909828290939273254) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1409392645) (lf 3506497) (lf 7674737355146901635140) (lf 1409392645)) (node (lf 10773348921001831055364) (lf 109961632350236) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 56630151028807) (lf 9150639012831959007304) (lf 56630151028807) (lf 56630151028807)) (node (lf 65427854647335) (lf 7969741118750436147220) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385035) (lf 3260783) (lf 385035) (lf 385035)) (node (lf 3154468903) (lf 136352864600136) (lf 3154468903) (lf 3154468903)) (node (lf 15772246211) (lf 5682263782215928414216) (lf 15772246211) (lf 15772246211)) (node (lf 16040943823) (lf 8191102048734865047574) (lf 16040943823) (lf 16040943823))) (node (node (lf 1243008891726479364) (lf 14630838362) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 9076653869361651925142) (lf 9150566931048665137180) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14094467220) (lf 1044926382142177288) (lf 14094467220) (lf 14094467220)) (node (lf 1007725) (lf 7231916398394055458848) (lf 1007725) (lf 1007725))) (node (node (lf 1302559) (lf 864793387331960843) (lf 1302559) (lf 1302559)) (node (lf 175926223028272) (lf 8412616117599299239990) (lf 175926223028272) (lf 175926223028272)) (node (lf 1843297) (lf 7969669056758351577100) (lf 1843297) (lf 1843297)) (node (lf 3277079) (lf 7969930279830390702118) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7231862348606289805445) (lf 3490121) (lf 8191327260602071187536) (lf 7231862348606289805445)) (node (lf 100617059360931) (lf 15301640232) (lf 100617059360931) (lf 100617059360931)) (node (lf 44535120453701) (lf 9150612001129799385178) (lf 44535120453701) (lf 44535120453701)) (node (lf 135805726941351) (lf 8191237155624174780436) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3375481) (lf 1695879) (lf 1695879)) (node (lf 1450033) (lf 126459138850916) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 5903633718300100444168) (lf 6376005711) (lf 6376005711)) (node (lf 974899) (lf 8191210135125922136086) (lf 974899) (lf 974899))) (node (node (lf 86871553228934) (lf 85764591550475) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957843482) (lf 981894675969933352) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 66526963769431) (lf 127555697967112) (lf 66526963769431) (lf 66526963769431)) (node (lf 140753462083774) (lf 7674737335355692335136) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 12819095707) (lf 1116998268757737483) (lf 12819095707) (lf 12819095707)) (node (lf 141300197695649) (lf 8265006138411358617658) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490641) (lf 828759097855049740) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244321) (lf 972878686393663536) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 999903583229689918) (lf 155655)) (node (lf 1008894837821505680) (lf 1035947767908483083) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15235326147) (lf 981890277923536960) (lf 15235326147) (lf 15235326147)) (node (lf 15369789603) (lf 6124994653782087483412) (lf 15369789603) (lf 15369789603))) (node (node (lf 109960357789828) (lf 3473755) (lf 109960357789828) (lf 109960357789828)) (node (lf 12550791339) (lf 123157516910646) (lf 12550791339) (lf 12550791339)) (node (lf 114912455614601) (lf 891789700288266252) (lf 114912455614601) (lf 114912455614601)) (node (lf 61030211084363) (lf 7231817313704694988822) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 10805715081) (lf 9060024331) (lf 10805715081) (lf 10805715081)) (node (lf 837769598262853778) (lf 7379517370382741323804) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 5436465225) (lf 7969687068957837836296) (lf 5436465225) (lf 5436465225)) (node (lf 8121147447) (lf 7305631313796454940698) (lf 8121147447) (lf 8121147447))) (node (node (lf 8043618171440365453450) (lf 5771689995) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1564735) (lf 981886979388424244) (lf 1564735) (lf 1564735)) (node (lf 122610245066955) (lf 8781623031379431981064) (lf 122610245066955) (lf 122610245066955)) (node (lf 3514795) (lf 7969930278730879074340) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1204363) (lf 3473723) (lf 127556906319946) (lf 1204363)) (node (lf 15235063971) (lf 1053967664244621323) (lf 15235063971) (lf 15235063971)) (node (lf 15369576645) (lf 1117002666804428872) (lf 15369576645) (lf 15369576645)) (node (lf 125909316706469) (lf 7305631310497920057364) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1206980094170578948) (lf 3457381) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12685025421) (lf 119859653066816) (lf 12685025421) (lf 12685025421)) (node (lf 8560262138234951729288) (lf 127557308473424) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 893035) (lf 6125057705276382412822) (lf 893035) (lf 893035))) (node (node (lf 10403094675) (lf 12214919222) (lf 10403094675) (lf 10403094675)) (node (lf 101717107859607) (lf 8043681221830785957916) (lf 101717107859607) (lf 101717107859607)) (node (lf 1794259) (lf 7674584199774221926408) (lf 1794259) (lf 1794259)) (node (lf 136905775456473) (lf 7969930273233320935450) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 86322065875085) (lf 123154362794036) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575607) (lf 1117012562409111604) (lf 12953575607) (lf 12953575607)) (node (lf 53332690001951) (lf 7969660049559096819724) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211535) (lf 127555698212902) (lf 3211535) (lf 3211535)))) (node (node (node (lf 4630683653) (lf 3178821) (lf 7969930296323065118788) (lf 4630683653)) (node (lf 1368103) (lf 125354795368476) (lf 1368103) (lf 1368103)) (node (lf 98531217821732469624815622) (lf 1117012562409111638) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608643271) (lf 7453277320681902964756) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 647215) (lf 3375473) (lf 647215) (lf 647215)) (node (lf 7449468967) (lf 15435874390) (lf 7449468967) (lf 7449468967)) (node (lf 14027415749) (lf 6493920521460625080328) (lf 14027415749) (lf 14027415749)) (node (lf 1076488969238724782) (lf 7674638250666331865110) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 85771907383428) (lf 15033171979) (lf 85771907383428) (lf 85771907383428)) (node (lf 136902151184567) (lf 8634103132980131954716) (lf 136902151184567) (lf 136902151184567)) (node (lf 48934106488855) (lf 828759097586614280) (lf 48934106488855) (lf 48934106488855)) (node (lf 2097340) (lf 882806692772347936) (lf 2097340) (lf 2097340))) (node (node (lf 6375612447) (lf 1026922976333217803) (lf 6375612447) (lf 6375612447)) (node (lf 106115691421881) (lf 1116992771199778870) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332555800657) (lf 7231817308207136849932) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195163) (lf 1071984265803972646) (lf 3195163) (lf 3195163)))) (node (node (node (lf 319495) (lf 3260747) (lf 319495) (lf 319495)) (node (lf 819750800901554310) (lf 12214255668) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120453641) (lf 9150621013826612281444) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266394278) (lf 8191246162823429537812) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600842271574581133446) (lf 3473785) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 4362477609) (lf 136355146301546) (lf 4362477609) (lf 4362477609)) (node (lf 7449731147) (lf 6493929528659879837704) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 8191237156723686408214) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 900805696709787676) (lf 1269787) (lf 1269787)) (node (lf 103916399583387) (lf 119852807929896) (lf 103916399583387) (lf 103916399583387)) (node (lf 1549304248486510664) (lf 7305793433487435923464) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 2105537) (lf 828753601907441700) (lf 2105537) (lf 2105537))) (node (node (lf 14966841503) (lf 981894679258415176) (lf 14966841503) (lf 14966841503)) (node (lf 9445602264933595545760) (lf 8265042167208377647162) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 123709622460577) (lf 855785093665898508) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309861) (lf 7674728336952530599984) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 286739) (lf 3309873) (lf 909834889216999492) (lf 286739)) (node (lf 1008911880453062800) (lf 1117012563415990362) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 14161633475) (lf 8486484164185122619456) (lf 14161633475) (lf 14161633475)) (node (lf 15772442819) (lf 7305586274501646270484) (lf 15772442819) (lf 15772442819))) (node (node (lf 221195) (lf 3162463) (lf 221195) (lf 221195)) (node (lf 15772115115) (lf 136351656640566) (lf 15772115115) (lf 15772115115)) (node (lf 119311039013061) (lf 909811795379175450) (lf 119311039013061) (lf 119311039013061)) (node (lf 109412288176133265261609002) (lf 1044919786011836438) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 14027071633) (lf 9060401163) (lf 14027071633) (lf 14027071633)) (node (lf 1387172460461588500) (lf 7084387479601361141788) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 12396644407632502259728) (lf 6493974564656153624584) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2040055) (lf 7305658335394219212826) (lf 2040055) (lf 2040055))) (node (node (lf 18143888236557) (lf 126452897726504) (lf 18143888236557) (lf 18143888236557)) (node (lf 35738356211743) (lf 105558888153140) (lf 35738356211743) (lf 35738356211743)) (node (lf 122060489244874) (lf 5682263784414951669772) (lf 122060489244874) (lf 122060489244874)) (node (lf 3211529) (lf 828755801064947750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3244351) (lf 999917876880851032) (lf 1597587)) (node (lf 12013887651) (lf 1117019160485757030) (lf 12013887651) (lf 12013887651)) (node (lf 1876165) (lf 8634058121173113978952) (lf 1876165) (lf 1876165)) (node (lf 1044961022799544484) (lf 6125057704176870785044) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 10537246853) (lf 3424615) (lf 10537246853) (lf 10537246853)) (node (lf 103365905563788) (lf 128655746220096) (lf 103365905563788) (lf 103365905563788)) (node (lf 12175256455500754599946) (lf 5903588682303826657288) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7449960551) (lf 7969732112650693017622) (lf 7449960551) (lf 7449960551))) (node (node (lf 12013723795) (lf 12482723851) (lf 12013723795) (lf 12013723795)) (node (lf 105015642841239) (lf 8633977032190565351452) (lf 105015642841239) (lf 105015642841239)) (node (lf 14698569875) (lf 6494001586253917896712) (lf 14698569875) (lf 14698569875)) (node (lf 141303956054201) (lf 6494001599448057430048) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 103914654638229) (lf 136347495333899) (lf 103914654638229) (lf 103914654638229)) (node (lf 12819325111) (lf 1117018059967332404) (lf 12819325111) (lf 12819325111)) (node (lf 12913148743045081579550) (lf 5903633720499123699724) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3326223) (lf 7674728331454972461094) (lf 3326223) (lf 3326223)))) (node (node (node (lf 11074084997) (lf 3342661) (lf 1044953873959813188) (lf 11074084997)) (node (lf 56628540153895) (lf 426024) (lf 56628540153895) (lf 56628540153895)) (node (lf 127007486189767) (lf 1117018059967332438) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407277777063) (lf 891813891221798932) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1302673) (lf 3482023) (lf 1302673) (lf 1302673)) (node (lf 12819243183) (lf 125358956118106) (lf 12819243183) (lf 12819243183)) (node (lf 13960298692) (lf 7305577260705321746440) (lf 13960298692) (lf 13960298692)) (node (lf 7315529777) (lf 855785094336987158) (lf 7315529777) (lf 7315529777))) (node (node (lf 47832447049751) (lf 15436144742) (lf 47832447049751) (lf 47832447049751)) (node (lf 16644513974) (lf 1026920777309929512) (lf 16644513974) (lf 16644513974)) (node (lf 65427317907527) (lf 1044931879700398088) (lf 65427317907527) (lf 65427317907527)) (node (lf 17248805055) (lf 999900283084193824) (lf 17248805055) (lf 17248805055))) (node (node (lf 4228112407) (lf 1116994970222805003) (lf 4228112407) (lf 4228112407)) (node (lf 106115691389089) (lf 9150566945342316298294) (lf 106115691389089) (lf 106115691389089)) (node (lf 12986944728738600517712) (lf 828750301761896460) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3326235) (lf 127555698245674) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1368199) (lf 3244369) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 704564) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 48933166948361) (lf 675614718748180488) (lf 48933166948361) (lf 48933166948361)) (node (lf 9076870067985174806694) (lf 1044946174157078548) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3288473613) (lf 3219847) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1008892084880736284) (lf 12953460881) (lf 12953460881)) (node (lf 14027448523) (lf 7453160220494521352200) (lf 14027448523) (lf 14027448523)) (node (lf 2023635) (lf 7969885235038023893014) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 1008892087498440732) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816351084699) (lf 1026940568519524392) (lf 102816351084699) (lf 102816351084699)) (node (lf 16711885001) (lf 1044942874816839688) (lf 16711885001) (lf 16711885001)) (node (lf 3162371) (lf 828759099465662500) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293661) (lf 1117002668079775816) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1026922976333447226) (lf 4765294659) (lf 4765294659)) (node (lf 1013431976446263456) (lf 999900281742016524) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260711) (lf 7674737344151785357360) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1106053) (lf 3473717) (lf 127556503666756) (lf 1106053)) (node (lf 3422855203) (lf 1026943869403299936) (lf 3422855203) (lf 3422855203)) (node (lf 1459205866317692932) (lf 8486511185782886891584) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 55531981545509) (lf 6125012668180596998164) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1269899) (lf 3342687) (lf 1269899) (lf 1269899)) (node (lf 11879669925) (lf 119859250413626) (lf 11879669925) (lf 11879669925)) (node (lf 119310502109321) (lf 127554489901094) (lf 119310502109321) (lf 119310502109321)) (node (lf 131407411962027) (lf 828750302432985110) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1543675923) (lf 10470088732) (lf 1543675923) (lf 1543675923)) (node (lf 65424633159703) (lf 8412553052910864777244) (lf 65424633159703) (lf 65424633159703)) (node (lf 14027399313) (lf 7674566185375712411656) (lf 14027399313) (lf 14027399313)) (node (lf 2023607) (lf 882806692369694746) (lf 2023607) (lf 2023607))) (node (node (lf 51129505521685) (lf 100064618266676) (lf 51129505521685) (lf 51129505521685)) (node (lf 11732417495893667069982) (lf 981894675969933364) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3326217) (lf 1044931881713664038) (lf 3326217) (lf 3326217)))) (node (node (node (lf 872488965) (lf 3375425) (lf 7453376422963449479230) (lf 872488965)) (node (lf 55528894275619) (lf 10469408796) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 8634085142770878251080) (lf 1630279) (lf 1630279)) (node (lf 61029808365639) (lf 6494001592850987663380) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 253969) (lf 3441003) (lf 253969) (lf 253969)) (node (lf 3288719403) (lf 123158724870216) (lf 3288719403) (lf 3288719403)) (node (lf 13893198019) (lf 7674476113383164837896) (lf 13893198019) (lf 13893198019)) (node (lf 61030076833839) (lf 7231871356900223533078) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 7748434236364146507923) (lf 13422878792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505322647) (lf 1026906483659030556) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564237461) (lf 7305658325498614562824) (lf 14564237461) (lf 14564237461)) (node (lf 1153058410315055288) (lf 7674593220167616217120) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 846764701413228692) (lf 1026920779659116598) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 12819292319) (lf 8043645207327418089526) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 7231799293808627335180) (lf 15101321375) (lf 15101321375)) (node (lf 3277077) (lf 7674737338654227218470) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221601413) (lf 3260743) (lf 1044949476047454278) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 13422362664) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1035937878814244998) (lf 8634085152666482901082) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407143526599) (lf 7969849205141493235732) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3391859) (lf 1433739) (lf 1433739)) (node (lf 16040452267) (lf 125359358771296) (lf 16040452267) (lf 16040452267)) (node (lf 13960249484) (lf 8191020976244990836744) (lf 13960249484) (lf 13960249484)) (node (lf 202317387923504) (lf 972878684648833046) (lf 202317387923504) (lf 202317387923504))) (node (node (lf 10256777044239291965446) (lf 16644104312) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 34638576115755) (lf 1026922976333217832) (lf 34638576115755) (lf 34638576115755)) (node (lf 103367511432038939215151174) (lf 909828288926007304) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16040845503) (lf 7674728328156437577760) (lf 16040845503) (lf 16040845503))) (node (node (lf 10805829783) (lf 1008911878707740736) (lf 10805829783) (lf 10805829783)) (node (lf 106115557171361) (lf 9150611981338590085174) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944727638820388896) (lf 828753600296828940) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3490077) (lf 882806693846089776) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740061023700435124228) (lf 3490135) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 26940786647049) (lf 15435874356) (lf 26940786647049) (lf 26940786647049)) (node (lf 12101460473106039095304) (lf 891787501265010696) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 136904835899593) (lf 8781587009179482718228) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5435957257) (lf 3441021) (lf 5435957257) (lf 5435957257)) (node (lf 3959857203) (lf 864776894657495068) (lf 3959857203) (lf 3959857203)) (node (lf 13893198023) (lf 1044917586049024008) (lf 13893198023) (lf 13893198023)) (node (lf 1728691) (lf 7969930271034297679894) (lf 1728691) (lf 1728691))) (node (node (lf 102814874558611) (lf 1053928081825431563) (lf 102814874558611) (lf 102814874558611)) (node (lf 846779546229620890) (lf 1026943867054456872) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 51133398212635) (lf 1044943974328483848) (lf 51133398212635) (lf 51133398212635)) (node (lf 3252619) (lf 1044931881579446308) (lf 3252619) (lf 3252619))) (node (node (lf 87046201075363972919820304) (lf 126450683002891) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5570617411) (lf 8486511182484352008250) (lf 5570617411) (lf 5570617411)) (node (lf 1859683) (lf 7674737324360576057356) (lf 1859683) (lf 1859683)) (node (lf 3457321) (lf 7969930285327948841008) (lf 3457321) (lf 3457321)))))) (node (node (node (node (node (lf 155653) (lf 3260715) (lf 891817192172601406) (lf 155653)) (node (lf 123708011454621) (lf 1008926172627337306) (lf 123708011454621) (lf 123708011454621)) (node (lf 13356277955) (lf 8265042170506912530496) (lf 13356277955) (lf 13356277955)) (node (lf 15504023779) (lf 8191327223218675843084) (lf 15504023779) (lf 15504023779))) (node (node (lf 79174032212100) (lf 3359067) (lf 79174032212100) (lf 79174032212100)) (node (lf 10994736874783047434250) (lf 109963377180726) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 110514274869385) (lf 666609718516678668) (lf 110514274869385) (lf 110514274869385)) (node (lf 136355080093896) (lf 6051225692985136201750) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 10805715085) (lf 1105931) (lf 10805715085) (lf 10805715085)) (node (lf 12282388627) (lf 1026906483658752028) (lf 12282388627) (lf 12282388627)) (node (lf 16040845519) (lf 7305604282303086018568) (lf 16040845519) (lf 16040845519)) (node (lf 2023543) (lf 6125039693076896153626) (lf 2023543) (lf 2023543))) (node (node (lf 6862900449933387776138) (lf 109960223064104) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1581245) (lf 1008906378532012084) (lf 1581245) (lf 1581245)) (node (lf 104576584825608357357895706) (lf 1044949471886704648) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3350935) (lf 7674737337554715590692) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1204359) (lf 3359035) (lf 127556637884486) (lf 1204359)) (node (lf 11208532131) (lf 1117015861950873696) (lf 11208532131) (lf 11208532131)) (node (lf 15369543875) (lf 1008916274136924232) (lf 15369543875) (lf 15369543875)) (node (lf 13134604257418382180388) (lf 1044919785877618708) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 9887580933094851559428) (lf 3375461) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 12684976269) (lf 136351925076026) (lf 12684976269) (lf 12684976269)) (node (lf 128107668906121) (lf 972886379418288198) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857655943338) (lf 7969714098252183502870) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 3422740499) (lf 1138728) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091751) (lf 8412580074508629049372) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107619411) (lf 6493992579054663139336) (lf 6107619411) (lf 6107619411)) (node (lf 1693419988264583256) (lf 7453376403172240179226) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 88521223397525) (lf 9328836660) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575611) (lf 126450683002932) (lf 12953575611) (lf 12953575611)) (node (lf 1826911) (lf 7305577262904345001996) (lf 1826911) (lf 1826911)) (node (lf 3293453) (lf 936849888703545382) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2483134469) (lf 3522881) (lf 7969885260326791331908) (lf 2483134469)) (node (lf 15369281699) (lf 10469687324) (lf 15369281699) (lf 15369281699)) (node (lf 56630687899719) (lf 1008926169741606998) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219142) (lf 8191102047635353419796) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 385031) (lf 3285391) (lf 385031) (lf 385031)) (node (lf 4228243499) (lf 14630469718) (lf 4228243499) (lf 4228243499)) (node (lf 15772377291) (lf 5903624711100845686792) (lf 15772377291) (lf 15772377291)) (node (lf 16040943791) (lf 1044926383081701398) (lf 16040943791) (lf 16040943791))) (node (node (lf 1243022085866012676) (lf 14630469643) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 9076626847213796245654) (lf 8412724189696705167388) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14497120404) (lf 828755799051681800) (lf 14497120404) (lf 14497120404)) (node (lf 893021) (lf 7305703374689027883040) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 102263641784378) (lf 2214846491) (lf 2214846491)) (node (lf 175926223028256) (lf 9150485880549023481910) (lf 175926223028256) (lf 175926223028256)) (node (lf 53332690018385) (lf 8191029985643268849676) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293463) (lf 1044949473899970598) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1105927) (lf 3162443) (lf 1044953874765119568) (lf 1105927)) (node (lf 127005338427555) (lf 15435874344) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964805) (lf 9150639022727563657306) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407143297191) (lf 7453376399873705295892) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3408249) (lf 1433759) (lf 1433759)) (node (lf 35737416622121) (lf 128658162139236) (lf 35737416622121) (lf 35737416622121)) (node (lf 7449747535) (lf 6051207670890045292552) (lf 7449747535) (lf 7449747535)) (node (lf 1007715) (lf 7305793441184017317910) (lf 1007715) (lf 1007715))) (node (node (lf 100065692762246) (lf 85770967089180) (lf 100065692762246) (lf 100065692762246)) (node (lf 11585104749883086422042) (lf 1008916274136809512) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 66526426882121) (lf 1071957875511640072) (lf 66526426882121) (lf 66526426882121)) (node (lf 135255903944894) (lf 7969885240535582031904) (lf 135255903944894) (lf 135255903944894))) (node (node (lf 14966579355) (lf 109960223178824) (lf 14966579355) (lf 14966579355)) (node (lf 141300197630113) (lf 8412580091001303466042) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 7231916387398939181068) (lf 123710025113761) (lf 123710025113761)) (node (lf 3277089) (lf 127555698294832) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 155659) (lf 3211569) (lf 127556101013566) (lf 155659)) (node (lf 1008911880453079196) (lf 1035947770391609434) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 13624729795) (lf 1026926274868330560) (lf 13624729795) (lf 13624729795)) (node (lf 15772475619) (lf 6493929535256949604372) (lf 15772475619) (lf 15772475619))) (node (node (lf 109960827576454) (lf 3490139) (lf 109960827576454) (lf 109960827576454)) (node (lf 15772016811) (lf 125356540198966) (lf 15772016811) (lf 15772016811)) (node (lf 128107668906183) (lf 936830094205911060) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076604459) (lf 7305604289999667413014) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456905) (lf 9060122635) (lf 11879456905) (lf 11879456905)) (node (lf 1387172460461703204) (lf 8043600157037493141532) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6510223439) (lf 8191047997842755108872) (lf 6510223439) (lf 6510223439)) (node (lf 7986798679) (lf 7969714100451206758426) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043618172539877081226) (lf 119856096297000) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 1008908577555300404) (lf 35738356244535) (lf 35738356244535)) (node (lf 122610245066907) (lf 1044957168468213768) (lf 122610245066907) (lf 122610245066907)) (node (lf 3547567) (lf 1044949473765752868) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1335435) (lf 3506491) (lf 972891881070067792) (lf 1335435)) (node (lf 11476983971) (lf 1117018060974129252) (lf 11476983971) (lf 11476983971)) (node (lf 13490495621) (lf 8265123239698251857992) (lf 13490495621) (lf 13490495621)) (node (lf 128108474179749) (lf 7674566191972782178324) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10537279629) (lf 3539301) (lf 10537279629) (lf 10537279629)) (node (lf 12684927117) (lf 123158187999296) (lf 12684927117) (lf 12684927117)) (node (lf 8560262142083443753096) (lf 5460866824533992112136) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7315742821) (lf 6493992586751244533782) (lf 7315742821) (lf 7315742821))) (node (node (lf 12013707411) (lf 12214951990) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669479) (lf 8265042150715703230492) (lf 135802102669479) (lf 135802102669479)) (node (lf 1728707) (lf 7969732104954111623176) (lf 1728707) (lf 1728707)) (node (lf 136905775456441) (lf 6125057710773940551712) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 103914386186389) (lf 125351036878859) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575599) (lf 1026943867054456884) (lf 12953575599) (lf 12953575599)) (node (lf 105784551419033653416149022) (lf 8191020978444014092300) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3244303) (lf 1071957877524906022) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4630814725) (lf 3195205) (lf 8191291225207982391364) (lf 4630814725)) (node (lf 30239321546787) (lf 126454307012636) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217821735768226848774) (lf 1026943867054456918) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 128108608643239) (lf 7674638249566820237332) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 81605370723245044590002182) (lf 3408241) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449600047) (lf 15704342614) (lf 7449600047) (lf 7449600047)) (node (lf 14027415693) (lf 828743704423596040) (lf 14027415693) (lf 14027415693)) (node (lf 7449976913) (lf 7969786155846221561878) (lf 7449976913) (lf 7449976913))) (node (node (lf 1237015) (lf 15301640199) (lf 1237015) (lf 1237015)) (node (lf 12886417590) (lf 119852807651368) (lf 12886417590) (lf 12886417590)) (node (lf 52232641470535) (lf 7305703361494888349704) (lf 52232641470535) (lf 52232641470535)) (node (lf 17249001695) (lf 891813892027105312) (lf 17249001695) (lf 17249001695))) (node (node (lf 2080595991) (lf 1035930175722176523) (lf 2080595991) (lf 2080595991)) (node (lf 106115691421873) (lf 8265123229802647207990) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332555800609) (lf 7305604284502109274124) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244315) (lf 828759099868315690) (lf 3244315) (lf 3244315)))) (node (node (node (lf 581639) (lf 3342667) (lf 581639) (lf 581639)) (node (lf 1035923583015338118) (lf 12482723892) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166964745) (lf 9150639028225121796196) (lf 48933166964745) (lf 48933166964745)) (node (lf 8781695141208057757862) (lf 1044943975133790228) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 1187857) (lf 3506553) (lf 1187857) (lf 1187857)) (node (lf 4362477585) (lf 837755296490520604) (lf 4362477585) (lf 4362477585)) (node (lf 6375989319) (lf 828744803935240200) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 1044942875756363798) (lf 679987) (lf 679987))) (node (node (lf 50031738724379) (lf 85770967367708) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015911276715) (lf 125351037157416) (lf 105015911276715) (lf 105015911276715)) (node (lf 1549304248956297288) (lf 7674728314962298044424) (lf 1549304248956297288) (lf 1549304248956297288)) (node (lf 17249018081) (lf 7305658340891777351716) (lf 17249018081) (lf 17249018081))) (node (node (lf 1318945) (lf 1026930675532202056) (lf 1318945) (lf 1318945)) (node (lf 9445602264933595480224) (lf 8412616119798322495546) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 141302345441441) (lf 891813890684928012) (lf 141302345441441) (lf 141302345441441)) (node (lf 3162407) (lf 7969876242132420296752) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548883) (lf 3375413) (lf 936856486981271620) (lf 548883)) (node (lf 1335331) (lf 1117012562409111563) (lf 1335331) (lf 1335331)) (node (lf 15235375299) (lf 8634058116775067467840) (lf 15235375299) (lf 15235375299)) (node (lf 15772442787) (lf 7674521155976508391444) (lf 15772442787) (lf 15772442787))) (node (node (lf 352267) (lf 3211615) (lf 352267) (lf 352267)) (node (lf 129205167055019) (lf 105565599039546) (lf 129205167055019) (lf 129205167055019)) (node (lf 128107132035269) (lf 891800695404544032) (lf 128107132035269) (lf 128107132035269)) (node (lf 109412288176133265261412394) (lf 6051252714582900473878) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14027202705) (lf 123154362793995) (lf 14027202705) (lf 14027202705)) (node (lf 1499191) (lf 7379535384781250838556) (lf 1499191) (lf 1499191)) (node (lf 14027448521) (lf 828750301493461000) (lf 14027448521) (lf 14027448521)) (node (lf 16712130791) (lf 7969741122048971030554) (lf 16712130791) (lf 16712130791))) (node (node (lf 51129505521691) (lf 126453166161960) (lf 51129505521691) (lf 51129505521691)) (node (lf 34638576148527) (lf 981890277923356724) (lf 34638576148527) (lf 34638576148527)) (node (lf 122060489244826) (lf 5903624713299868942348) (lf 122060489244826) (lf 122060489244826)) (node (lf 3227913) (lf 828759099599880230) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3277119) (lf 127557845844056) (lf 1597603)) (node (lf 15235113123) (lf 1117019159478976523) (lf 15235113123) (lf 15235113123)) (node (lf 1613957) (lf 9150566955237920948296) (lf 1613957) (lf 1613957)) (node (lf 125909249589412) (lf 6493992585651732906004) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 10537246853) (lf 3457383) (lf 10537246853) (lf 10537246853)) (node (lf 103365502861452) (lf 136352327729216) (lf 103365502861452) (lf 103365502861452)) (node (lf 12175328513094792527882) (lf 6124949611188743929864) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7449960527) (lf 8191093041535610290198) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161207443) (lf 12483387450) (lf 14161207443) (lf 14161207443)) (node (lf 100617327796375) (lf 9150485866255372320796) (lf 100617327796375) (lf 100617327796375)) (node (lf 14564352197) (lf 828753600028393480) (lf 14564352197) (lf 14564352197)) (node (lf 136904835801273) (lf 828753601639006240) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 103914654638221) (lf 900819990092513334) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819325103) (lf 837769592020877366) (lf 12819325103) (lf 12819325103)) (node (lf 15101321435) (lf 6124994649384040972300) (lf 15101321435) (lf 15101321435)) (node (lf 3178773) (lf 7969876236634862157862) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13221568645) (lf 3162439) (lf 1044946177512521798) (lf 13221568645)) (node (lf 30239724199971) (lf 12214255656) (lf 30239724199971) (lf 30239724199971)) (node (lf 127007486173379) (lf 1117019159478976598) (lf 127007486173379) (lf 127007486173379)) (node (lf 135805324288199) (lf 936849887495585812) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1433745) (lf 3506545) (lf 1433745) (lf 1433745)) (node (lf 16040468655) (lf 126458467762266) (lf 16040468655) (lf 16040468655)) (node (lf 114362766885004) (lf 7453151213295266594824) (lf 114362766885004) (lf 114362766885004)) (node (lf 202317522370640) (lf 882806692101259286) (lf 202317522370640) (lf 202317522370640))) (node (node (lf 10256632915856606773254) (lf 15436177510) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 136352328261814) (lf 864793387331960872) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232641372183) (lf 855785093397463048) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577847519) (lf 127555698163744) (lf 16577847519) (lf 16577847519))) (node (node (lf 6375596055) (lf 900825483422728203) (lf 6375596055) (lf 6375596055)) (node (lf 106115691323553) (lf 8412724203990356328502) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517664) (lf 7231844329804901122060) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3375389) (lf 7453376411968333201450) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1630343) (lf 3260753) (lf 1630343) (lf 1630343)) (node (lf 26940786663461) (lf 14630469684) (lf 26940786663461) (lf 26940786663461)) (node (lf 48933703852041) (lf 675614719150833672) (lf 48933703852041) (lf 48933703852041)) (node (lf 136904835916005) (lf 7969930269934786052116) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 5435957261) (lf 3375485) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 1026906483658653724) (lf 105564995960976) (lf 105564995960976)) (node (lf 14027448519) (lf 7674521149379438624776) (lf 14027448519) (lf 14027448519)) (node (lf 2023603) (lf 8191246163922941165590) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897410068490) (lf 1008892084880637963) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 855787295844221098) (lf 1035947767908483112) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 136904298930377) (lf 7674737322161552801800) (lf 136904298930377) (lf 136904298930377)) (node (lf 3187075) (lf 7231916400593078714404) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293649) (lf 123154362794070) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 8265123232001670463546) (lf 5033730115) (lf 5033730115)) (node (lf 1153045214564909216) (lf 127555697999884) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309863) (lf 7969885249331675054128) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1138821) (lf 3522869) (lf 909835988728627270) (lf 1138821)) (node (lf 6644080675) (lf 1035951068658057312) (lf 6644080675) (lf 6644080675)) (node (lf 11953940559313576148996) (lf 8486529200181396406336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 13134604257418382426180) (lf 828747003763834900) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1400971) (lf 3408225) (lf 1400971) (lf 1400971)) (node (lf 12685025451) (lf 123157785346106) (lf 12685025451) (lf 12685025451)) (node (lf 128106595131529) (lf 127555160989744) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411765419) (lf 7010483406417541988374) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1812111379) (lf 10469212171) (lf 1812111379) (lf 1812111379)) (node (lf 11437512784544503578662) (lf 8486340029205837201436) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15101206673) (lf 7969714090555602108424) (lf 15101206673) (lf 15101206673)) (node (lf 16577781943) (lf 891813891624452122) (lf 16577781943) (lf 16577781943))) (node (node (lf 51129237020685) (lf 102263641554996) (lf 51129237020685) (lf 51129237020685)) (node (lf 11732412989545260630046) (lf 1008916274136809524) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6510321755) (lf 6493920523659648335884) (lf 6510321755) (lf 6510321755)) (node (lf 3178765) (lf 855785095410728998) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1409359877) (lf 3408193) (lf 7674737351848366751806) (lf 1409359877)) (node (lf 55528894308389) (lf 100066027552796) (lf 55528894308389) (lf 55528894308389)) (node (lf 47833655337027) (lf 9150593976835685220424) (lf 47833655337027) (lf 47833655337027)) (node (lf 56631493189671) (lf 828753600833699860) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 385041) (lf 3457387) (lf 385041) (lf 385041)) (node (lf 3288719399) (lf 125357748158536) (lf 3288719399) (lf 3288719399)) (node (lf 14698537163) (lf 7969624018563054534664) (lf 14698537163) (lf 14698537163)) (node (lf 13503516619794991923246) (lf 7305658333195195957270) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1220629) (lf 13422911560) (lf 1220629) (lf 1220629)) (node (lf 135801968320663) (lf 8412697168098940895260) (lf 135801968320663) (lf 135801968320663)) (node (lf 14497235140) (lf 7674593206973476683784) (lf 14497235140) (lf 14497235140)) (node (lf 1007723) (lf 7969741125347505913888) (lf 1007723) (lf 1007723))) (node (node (lf 846764701413228684) (lf 1035927976698888203) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 7084410014100092207262) (lf 900819986804178998) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14967070927) (lf 7305586270103599759372) (lf 14967070927) (lf 14967070927)) (node (lf 3162391) (lf 7969885243834116915238) (lf 3162391) (lf 3162391)))) (node (node (node (lf 11074183301) (lf 3293511) (lf 1044953874094030918) (lf 11074183301)) (node (lf 88859811120682653817520134) (lf 704552) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035941177416278150) (lf 9150593986731289870426) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407143526567) (lf 1044939577087213588) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3473779) (lf 1695883) (lf 1695883)) (node (lf 12819226791) (lf 126458870415456) (lf 12819226791) (lf 12819226791)) (node (lf 1695823) (lf 1044916486537379848) (lf 1695823) (lf 1695823)) (node (lf 1007735) (lf 999900282413105174) (lf 1007735) (lf 1007735))) (node (node (lf 84023517546408279781031942) (lf 16643981323) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 34638576050203) (lf 900825483422728232) (lf 34638576050203) (lf 34638576050203)) (node (lf 103367511432038939215151126) (lf 936849886690279432) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140753999085790) (lf 7969876233336327274528) (lf 140753999085790) (lf 140753999085790))) (node (node (lf 12819112095) (lf 1008911876090232843) (lf 12819112095) (lf 12819112095)) (node (lf 106115557105825) (lf 9150620988537844842550) (lf 106115557105825) (lf 106115557105825)) (node (lf 123710025179345) (lf 7305658327697637818380) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522845) (lf 891813893100847152) (lf 3522845) (lf 3522845)))) (node (node (node (lf 9740205138888510980100) (lf 3178841) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1333091880732508196) (lf 15704342580) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12101460473106039078920) (lf 909801899371872264) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1117020816129425608) (lf 8191327227616722354196) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 3288604689) (lf 3473789) (lf 3288604689) (lf 3288604689)) (node (lf 3557187619) (lf 900805692213329948) (lf 3557187619) (lf 3557187619)) (node (lf 14966972619) (lf 5903651732698609958920) (lf 14966972619) (lf 14966972619)) (node (lf 135255098540210) (lf 8191291199919214952470) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 120407060603027) (lf 1116978478555529244) (lf 120407060603027) (lf 120407060603027)) (node (lf 855786745484361882) (lf 837769590141796404) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 8781541966586139164680) (lf 52232909840411) (lf 52232909840411)) (node (lf 3260675) (lf 891813892295540772) (lf 3260675) (lf 3260675))) (node (node (lf 10625756967207516225552) (lf 126453166162006) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6644359235) (lf 8486529196882861523002) (lf 6644359235) (lf 6644359235)) (node (lf 6913040483) (lf 7969885229540465754124) (lf 6913040483) (lf 6913040483)) (node (lf 3522857) (lf 1044949474571059248) (lf 3522857) (lf 3522857)))))) (node (node (node (node (node (lf 286725) (lf 3309867) (lf 936853188446388286) (lf 286725)) (node (lf 123708011454609) (lf 1026940568519524363) (lf 123708011454609) (lf 123708011454609)) (node (lf 13624713411) (lf 8412616123096857378880) (lf 13624713411) (lf 13624713411)) (node (lf 15772459235) (lf 5682272796012252938260) (lf 15772459235) (lf 15772459235))) (node (node (lf 900799099506311300) (lf 3391835) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 10994736881380318601226) (lf 12214517814) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 119311039013063) (lf 666609718919331852) (lf 119311039013063) (lf 119311039013063)) (node (lf 136355080077512) (lf 6125012669280108625942) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 11879456909) (lf 85771235328007) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 1035913683047710748) (lf 12550824099) (lf 12550824099)) (node (lf 1712209) (lf 7453178234893030866952) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 828750302701420570) (lf 8121147495) (lf 8121147495))) (node (node (lf 8043492070650799079562) (lf 109960491499560) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12953559197) (lf 1035927976698888244) (lf 12953559197) (lf 12953559197)) (node (lf 104576584816600607743361050) (lf 8191327221019652587528) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3449251) (lf 7969885242734605287460) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1335431) (lf 3391803) (lf 936859785516154954) (lf 1335431)) (node (lf 11476967587) (lf 1117015860944044043) (lf 11476967587) (lf 11476967587)) (node (lf 15369543875) (lf 1026930672914841672) (lf 15369543875) (lf 15369543875)) (node (lf 128108474425541) (lf 828750302298767380) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 1206973497100812292) (lf 3391845) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 12685025445) (lf 109964048269376) (lf 12685025445) (lf 12685025445)) (node (lf 7969930299079227113608) (lf 127556637335622) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 129207784521898) (lf 8191075027137100775446) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 5570224147) (lf 1105972) (lf 5570224147) (lf 5570224147)) (node (lf 105015777091735) (lf 8486367050803601473564) (lf 105015777091735) (lf 105015777091735)) (node (lf 5839151171) (lf 828752500516749320) (lf 5839151171) (lf 5839151171)) (node (lf 206716307144792) (lf 7674737332057157451802) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 88521223397517) (lf 119855827861556) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691372719) (lf 1008926169741606964) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690034775) (lf 7453151215494289850380) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326221) (lf 972878685722574886) (lf 3326221) (lf 3326221)))) (node (node (node (lf 4630618117) (lf 3547567) (lf 8191246189211708604484) (lf 4630618117)) (node (lf 15369281669) (lf 119857237147676) (lf 15369281669) (lf 15369281669)) (node (lf 98530627489893313900199942) (lf 1026940568519524438) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13208400242012121219110) (lf 1044926382947483668) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 385055) (lf 3309935) (lf 385055) (lf 385055)) (node (lf 7449468971) (lf 15033172054) (lf 7449468971) (lf 7449468971)) (node (lf 129207314768067) (lf 6051198663690790535176) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040911055) (lf 7231916392896497319958) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537312403) (lf 14630871130) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232775721031) (lf 7305676339897124077576) (lf 52232775721031) (lf 52232775721031)) (node (lf 1711434936395595868) (lf 7969786161343779700768) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 2214846487) (lf 102260353220619) (lf 2214846487) (lf 2214846487)) (node (lf 1441187619047604256) (lf 1026920777310191670) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 53332690018337) (lf 6125012663782550487052) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326231) (lf 8191327237512327004198) (lf 3326231) (lf 3326231)))) (node (node (node (lf 73735) (lf 3195211) (lf 8781623070961850581072) (lf 73735)) (node (lf 127005875298467) (lf 15704342568) (lf 127005875298467) (lf 127005875298467)) (node (lf 40136939708425) (lf 8634103170363527299168) (lf 40136939708425) (lf 40136939708425)) (node (lf 135805189808295) (lf 7674737328758622568468) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3424633) (lf 1695903) (lf 1695903)) (node (lf 3288719401) (lf 136354743648356) (lf 3288719401) (lf 3288719401)) (node (lf 5302214727) (lf 6124994647185017716744) (lf 5302214727) (lf 5302214727)) (node (lf 1007667) (lf 7674728322658879438870) (lf 1007667) (lf 1007667))) (node (node (lf 100066162565254) (lf 85765396856843) (lf 100066162565254) (lf 100066162565254)) (node (lf 105016045559979) (lf 1053952271081603112) (lf 105016045559979) (lf 105016045559979)) (node (lf 66526963769417) (lf 7305766411889671651336) (lf 66526963769417) (lf 66526963769417)) (node (lf 2105593) (lf 1044943975939096608) (lf 2105593) (lf 2105593))) (node (node (lf 12819095703) (lf 981894675969933319) (lf 12819095703) (lf 12819095703)) (node (lf 7121298999747529801888) (lf 900822185827434554) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 141302345490593) (lf 7305703363693911605260) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326241) (lf 1071957878195994672) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286731) (lf 3244337) (lf 1071961177267748926) (lf 286731)) (node (lf 8265006124671624773776) (lf 1053962166686400523) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 14161600707) (lf 8265123235300205346880) (lf 14161600707) (lf 14161600707)) (node (lf 15504007363) (lf 828744804740546580) (lf 15504007363) (lf 15504007363))) (node (node (lf 1138699) (lf 3539291) (lf 1138699) (lf 1138699)) (node (lf 12550758563) (lf 126456051843126) (lf 12550758563) (lf 12550758563)) (node (lf 119310502125705) (lf 936830094608564244) (lf 119310502125705) (lf 119310502125705)) (node (lf 58830516477995) (lf 7674539171474529533974) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14026940553) (lf 100064618266635) (lf 14026940553) (lf 14026940553)) (node (lf 1387172460461703188) (lf 8264961085922410414108) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6510223433) (lf 6051252706886319079432) (lf 6510223433) (lf 6510223433)) (node (lf 7986798647) (lf 7305649328194964455450) (lf 7986798647) (lf 7986798647))) (node (node (lf 1286173) (lf 123154362794024) (lf 1286173) (lf 1286173)) (node (lf 35738356244511) (lf 1026922976333217844) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245001371) (lf 1071984263790706696) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 8191327236412815376420) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3522875) (lf 999913478834339920) (lf 1597579)) (node (lf 12013854883) (lf 1117018059967332363) (lf 12013854883) (lf 12013854883)) (node (lf 15369576645) (lf 8412697192288196706376) (lf 15369576645) (lf 15369576645)) (node (lf 127558718603460) (lf 8191075026037589147668) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 10537279629) (lf 3359079) (lf 10537279629) (lf 10537279629)) (node (lf 103365905563812) (lf 125357211287616) (lf 103365905563812) (lf 103365905563812)) (node (lf 1663051) (lf 5534653800828964536328) (lf 1663051) (lf 1663051)) (node (lf 893029) (lf 7305649325995941199894) (lf 893029) (lf 893029))) (node (node (lf 14161191059) (lf 12482723847) (lf 14161191059) (lf 14161191059)) (node (lf 135802102669463) (lf 8412616103305648078876) (lf 135802102669463) (lf 135802102669463)) (node (lf 1728659) (lf 1044925282630533128) (lf 1728659) (lf 1728659)) (node (lf 141303956185305) (lf 6493992592248802672672) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 103914386186381) (lf 126450682724363) (lf 103914386186381) (lf 103914386186381)) (node (lf 105015911309487) (lf 1035951066443415604) (lf 105015911309487) (lf 105015911309487)) (node (lf 12913153249393756454942) (lf 1044916486805815308) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260687) (lf 7305766428382346068006) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9463472261) (lf 3227973) (lf 1044949475913236548) (lf 9463472261)) (node (lf 30239724216359) (lf 128653330300956) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 1035951066443415638) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 135805726957799) (lf 7969786154746709934100) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 1187979) (lf 3441009) (lf 1187979) (lf 1187979)) (node (lf 11879702699) (lf 16643981398) (lf 11879702699) (lf 11879702699)) (node (lf 13624713357) (lf 7010429355525432049672) (lf 13624713357) (lf 13624713357)) (node (lf 7449976881) (lf 8191147084731138834454) (lf 7449976881) (lf 7449976881))) (node (node (lf 47830836371475) (lf 15301927012) (lf 47830836371475) (lf 47830836371475)) (node (lf 136352328261814) (lf 125351036878888) (lf 136352328261814) (lf 136352328261814)) (node (lf 52232641470487) (lf 7674638242969750470664) (lf 52232641470487) (lf 52232641470487)) (node (lf 17248936159) (lf 936849888300892192) (lf 17248936159) (lf 17248936159))) (node (node (lf 4228112411) (lf 1053944574500093963) (lf 4228112411) (lf 4228112411)) (node (lf 106115691421857) (lf 8412697182392592056374) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332555735073) (lf 7453178237092054122508) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277083) (lf 7305703380186586021930) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1122439) (lf 3178833) (lf 1122439) (lf 1122439)) (node (lf 1035927981061849222) (lf 12885426228) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852101) (lf 666607519493423112) (lf 48933703852101) (lf 48933703852101)) (node (lf 9076843046387410583718) (lf 7674755343157132083220) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 1140957193) (lf 3539321) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 900805692213231644) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 7449731143) (lf 7231799291609604079624) (lf 7449731143) (lf 7449731143)) (node (lf 111830139851395718072385586) (lf 7453376400973216923670) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 50031738740763) (lf 85767678558219) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911276699) (lf 126450683002920) (lf 105015911276699) (lf 105015911276699)) (node (lf 15101272265) (lf 7969876220142187741192) (lf 15101272265) (lf 15101272265)) (node (lf 17249018049) (lf 7969741127546529169444) (lf 17249018049) (lf 17249018049))) (node (node (lf 35736342749213) (lf 1035937874518523976) (lf 35736342749213) (lf 35736342749213)) (node (lf 9445602264933327044768) (lf 8633977048683239768122) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 141302345375905) (lf 936849886958714892) (lf 141302345375905) (lf 141302345375905)) (node (lf 3211559) (lf 8191237171017337569328) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 548899) (lf 3391797) (lf 972885284000301124) (lf 548899)) (node (lf 2617548835) (lf 1117012563684425818) (lf 2617548835) (lf 2617548835)) (node (lf 1613893) (lf 9150566950839874437184) (lf 1613893) (lf 1613893)) (node (lf 8634112179769926238370) (lf 7969669061156398088212) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 614411) (lf 3277151) (lf 614411) (lf 614411)) (node (lf 129205167022243) (lf 109963645616186) (lf 129205167022243) (lf 129205167022243)) (node (lf 114912455598217) (lf 101166210785318) (lf 114912455598217) (lf 114912455598217)) (node (lf 109412288167125515646877738) (lf 6125039690877872898070) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 7674638256168252833928) (lf 126452897726475) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 30239992635415) (lf 8043618171436002656284) (lf 30239992635415) (lf 30239992635415)) (node (lf 15101206735) (lf 7231844327605877866504) (lf 15101206735) (lf 15101206735)) (node (lf 16712130743) (lf 7305676349792728727578) (lf 16712130743) (lf 16712130743))) (node (node (lf 15944730714125) (lf 128652189450280) (lf 15944730714125) (lf 15944730714125)) (node (lf 96111964126363120197550110) (lf 1008911876090232884) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 122060489179290) (lf 6051198665889813790732) (lf 122060489179290) (lf 122060489179290)) (node (lf 3260681) (lf 7305703377987562766374) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3309887) (lf 127558248497246) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 1117021358502264843) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15369543813) (lf 8412724213885960978504) (lf 15369543813) (lf 15369543813)) (node (lf 127558718357668) (lf 7305649324896429572116) (lf 127558718357668) (lf 127558718357668))) (node (node (lf 1155205) (lf 3359083) (lf 1155205) (lf 1155205)) (node (lf 103365905514636) (lf 13422477384) (lf 103365905514636) (lf 103365905514636)) (node (lf 12175328519692063694858) (lf 6272523563778688778248) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 7449960495) (lf 6494001593950499291158) (lf 7449960495) (lf 7449960495))) (node (node (lf 12013756563) (lf 12886007872) (lf 12013756563) (lf 12013756563)) (node (lf 105015642742935) (lf 981870486714236956) (lf 105015642742935) (lf 105015642742935)) (node (lf 14564352149) (lf 7010510420318724866056) (lf 14564352149) (lf 14564352149)) (node (lf 1153058410315186392) (lf 7231871362397781671968) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 103914386137229) (lf 100061329932299) (lf 103914386137229) (lf 103914386137229)) (node (lf 12819325087) (lf 8043618185729653817398) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195679) (lf 6493929530858903093260) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195157) (lf 8191237165519779430438) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10000375941) (lf 3211591) (lf 7969930297422576746566) (lf 10000375941)) (node (lf 56628540203047) (lf 12482723880) (lf 56628540203047) (lf 56628540203047)) (node (lf 927851487757353094) (lf 8412724223781565628506) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 135805324288167) (lf 7305766418486741418004) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1695889) (lf 3539313) (lf 1695889) (lf 1695889)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (node (lf 13960298636) (lf 7674512142180183867400) (lf 13960298636) (lf 13960298636)) (node (lf 202317522370608) (lf 891813891356016662) (lf 202317522370608) (lf 202317522370608))) (node (node (lf 10256777031044682629126) (lf 15704580202) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16644571321) (lf 102260353220648) (lf 16644571321) (lf 16644571321)) (node (lf 65427317907479) (lf 882806691161735176) (lf 65427317907479) (lf 65427317907479)) (node (lf 16577847487) (lf 1071957877122252832) (lf 16577847487) (lf 16577847487))) (node (node (lf 6375858207) (lf 105562176667712) (lf 6375858207) (lf 6375858207)) (node (lf 141300197744801) (lf 8486511180285328752694) (lf 141300197744801) (lf 141300197744801)) (node (lf 12986944728738600452128) (lf 7305631306099873546252) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3391773) (lf 7674737340853250474026) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 15033172020) (lf 22542605918217) (lf 22542605918217)) (node (lf 12101460473106039095364) (lf 738665113934135304) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 128108608659657) (lf 8191291198819703324692) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 2214731785) (lf 3391869) (lf 2214731785) (lf 2214731785)) (node (lf 1466419) (lf 819740897712701468) (lf 1466419) (lf 1466419)) (node (lf 14966989007) (lf 7969669054559328321544) (lf 14966989007) (lf 14966989007)) (node (lf 1859795) (lf 1044943975268007958) (lf 1859795) (lf 1859795))) (node (node (lf 102815008792731) (lf 1026906483658555403) (lf 102815008792731) (lf 102815008792731)) (node (lf 855787295844221082) (lf 1053962166686400552) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 136354476007624) (lf 7969885227341442498568) (lf 136354476007624) (lf 136354476007624)) (node (lf 3195139) (lf 7305703376888051138596) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808796176) (lf 123151745466379) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 6644342851) (lf 8412697184591615311930) (lf 6644342851) (lf 6644342851)) (node (lf 1153045214564843680) (lf 7305766414088694906892) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3326247) (lf 8191246178216592326704) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3359031) (lf 936857586492899398) (lf 1204357)) (node (lf 2886000675) (lf 1035951066443415563) (lf 2886000675) (lf 2886000675)) (node (lf 13490495683) (lf 8634103152771341254720) (lf 13490495683) (lf 13490495683)) (node (lf 13134604257418382426148) (lf 7231817312605183361044) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1663115) (lf 3440993) (lf 1663115) (lf 1663115)) (node (lf 11879669901) (lf 125356808634426) (lf 11879669901) (lf 11879669901)) (node (lf 128107668971721) (lf 108864000188486) (lf 128107668971721) (lf 128107668971721)) (node (lf 129207851638955) (lf 7231844335302459260950) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3422724115) (lf 10470121500) (lf 3422724115) (lf 3422724115)) (node (lf 11437512784544503578646) (lf 7379562406379015110684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709085524113) (lf 8191075019440519381000) (lf 123709085524113) (lf 123709085524113)) (node (lf 2039929) (lf 936849887898239002) (lf 2039929) (lf 2039929))) (node (node (lf 10478164982626875818004) (lf 105557411659787) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 106115691405495) (lf 1026930672914726964) (lf 106115691405495) (lf 106115691405495)) (node (lf 6241869853) (lf 828743704692031500) (lf 6241869853) (lf 6241869853)) (node (lf 3195149) (lf 882806693175001126) (lf 3195149) (lf 3195149)))) (node (node (node (lf 2483101701) (lf 3440961) (lf 1044943977952362558) (lf 2483101701)) (node (lf 55528894275589) (lf 102265050841116) (lf 55528894275589) (lf 55528894275589)) (node (lf 56629748359235) (lf 8634103157169387765832) (lf 56629748359235) (lf 56629748359235)) (node (lf 65428391780423) (lf 7305658332095684329492) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647185) (lf 3506539) (lf 647185) (lf 647185)) (node (lf 4228259887) (lf 126457259802696) (lf 4228259887) (lf 4228259887)) (node (lf 15772278987) (lf 1044912088490803208) (lf 15772278987) (lf 15772278987)) (node (lf 16040943847) (lf 7674593214670058078230) (lf 16040943847) (lf 16040943847))) (node (node (lf 29139004465157) (lf 1106006) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010591510958326464662) (lf 8486484144393913319452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14497235092) (lf 7969741112153366380552) (lf 14497235092) (lf 14497235092)) (node (lf 1007707) (lf 1044926383752790048) (lf 1007707) (lf 1007707))) (node (node (lf 846763051944411276) (lf 1116992772206690358) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1581121) (lf 8043681236124437119030) (lf 1581121) (lf 1581121)) (node (lf 14967070879) (lf 7453160222693544607756) (lf 14967070879) (lf 14967070879)) (node (lf 3211543) (lf 8191246172719034187814) (lf 3211543) (lf 3211543)))) (node (node (node (lf 13221666949) (lf 3342663) (lf 1044957172628963398) (lf 13221666949)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1035941177349128326) (lf 8486529214475047567450) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 127008828350631) (lf 7305793440084505690132) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3506547) (lf 1302663) (lf 1302663)) (node (lf 16040452263) (lf 128657893703776) (lf 16040452263) (lf 16040452263)) (node (lf 5436465227) (lf 8781316786604770230280) (lf 5436465227) (lf 5436465227)) (node (lf 974947) (lf 127555698081814) (lf 974947) (lf 974947))) (node (node (lf 100615985488019) (lf 16644137080) (lf 100615985488019) (lf 100615985488019)) (node (lf 11585104751532957909034) (lf 981890277923356712) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777753) (lf 972878683709308936) (lf 1777753) (lf 1777753)) (node (lf 140753999085758) (lf 8191237162221244547104) (lf 140753999085758) (lf 140753999085758))) (node (node (lf 14966595743) (lf 1035933474257109003) (lf 14966595743) (lf 14966595743)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 141302345490649) (lf 1044926382410612748) (lf 141302345490649) (lf 141302345490649)) (node (lf 3178785) (lf 909828291610361904) (lf 3178785) (lf 3178785)))) (node (node (node (lf 79791760605864921497911300) (lf 3227993) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1333091880732491784) (lf 16643981364) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912455614661) (lf 909801899774525448) (lf 114912455614661) (lf 114912455614661)) (node (lf 136355080093924) (lf 1044953870738587668) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 5436088337) (lf 3506557) (lf 5436088337) (lf 5436088337)) (node (lf 3959873587) (lf 85767678754844) (lf 3959873587) (lf 3959873587)) (node (lf 16040714443) (lf 6125012661583527231496) (lf 16040714443) (lf 16040714443)) (node (lf 991349) (lf 1044949472826228758) (lf 991349) (lf 991349))) (node (node (lf 120409073885339) (lf 100059182333963) (lf 120409073885339) (lf 120409073885339)) (node (lf 12953559227) (lf 900819985864507444) (lf 12953559227) (lf 12953559227)) (node (lf 50033349713947) (lf 7969903241739952013320) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293443) (lf 936849888569327652) (lf 3293443) (lf 3293443))) (node (node (lf 123705863954589) (lf 128649974693899) (lf 123705863954589) (lf 123705863954589)) (node (lf 5570650179) (lf 9150639005135377612858) (lf 5570650179) (lf 5570650179)) (node (lf 7181475939) (lf 8191246158425383026700) (lf 7181475939) (lf 7181475939)) (node (lf 3162411) (lf 8191327243009885143088) (lf 3162411) (lf 3162411)))))))
set_option maxRecDepth 524288 in
private def p42391 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fc00391cca2a703348a98156a3db041c8f544c9813e13228f5c07305a203aa8f4c4710a2547960e7809323c9479e18c87f4a3cb048c18c9176a3c700ec05351e181ae0bd2401c7951005477626f806707f247728efc06723bb11ac22451db819a1eb43ca807ea3b317ac29047b38f6603328ebc06702ad475634684b8a3a70c5413551d18f2a21ca3bdc0670ef5473e3d480cca39b44ac12d51c3a386033246dc8f911b61bba8e5c05d029547260338277007e01ea407c795101d471e07b8279057a1fd28e2c1c301a603941cd9137877e0bd23fac06722be22643fa82590026001c89b515f80ce1e643e2915ea2a3454412f51c38f5e20d64628834a27b0064066913d0eed201e44c8806a38304a48de416580e205928dfc0e90a4146f603881e902c546e603881292371213e470884ea377089c15951b983b6058a42fc83910bd46de1e882f48f0b1e1406647ab8f56033284ac0cd0a2642543d451b5a32e0f228d9d17903ed451611291448147019c07780a300fa46c63ca87a0a35f048c0aa428386ba0a0a8d6c59d0a4a169c2c148d180e623428d5c0e5233d46a604a8282a34f04441ef9198904f23e441347bd8f7a23c43da8142a34b019c07b81c703ee05548d1d1550fc546864628804a33f034c17a519d82220bd28cdc87710721e9a22bc07509ea101422b47a5900e22643d2519985a20bd28cbc8e7107d4656168826aa3271c8c8c8c74711ca23e447b518f886618d23fdc8d30ff5463646287aea31701c4094816491a30b444685189913e1752443c8f9110d461e33a8630a1b30bac1e148e791d2239a3d8c7b10199209638182fb061d1ffe3ff90d905dd1e3e3c78824a30b0bec186518389f203aa8bac70322e9460603881e7064e05828bac2fb22e92006066913d100145fe47887fea1c7014c871517d843e1904130517b91c21fc28bcc7e30f2b23843ca516d80d609e48b6517780d203348a9815ca2eb0c3487e8360a2e7240c4125171822617ac108516f8e060c348888722a2db00f403d479f91e61e7a83ec6ef0e8e41f446c5163812a01ac10f9163050a1fbc8b5c8f3100145468a887f0a2d301ac8b1514d838a064c3f6c0cd014a1e163d488f10f391e0642f80cd0f0a1eca3bac7ed0fea1dd43c0879110ba453242cc7ad01991dee06687a90f5a1dd43bd879110b245368a6807ea2cf238442c51658fea226442e5163843e096a8b0c3f90aaa113a8afc07b000a05528aec0532145203605182ef0f3e23cc406408580a202128adc09f22b313cc0755157a2a603328a7d14f0199455647087c0a2a71f048a8c8e10f59453e3d790c702a9204e3c08812a29b0024224514b91e21ef28a4c069007e03dc8a3c07b224f03348938790a28b0b74039832504d5450e46287cea26744cc3f65141839a055289fc8f10fd91f2e47987ca90ab23c442a513d91e61eaa89dc7cf118a21aa89cc7df03f1062604d81888f871f0c46287f2a26f055403d91358f7a44ce4788790a2631f84897c8f30f6d42de04f90b6a25b1e043fa48b991f222e2895c7f5019a1e043d8418d81360632894c21f04b10636098818c90170bbc066880b224f23c43d4512580e60b74468c22504d5022e037808a8f131e24468512380ea101422d508b80aa422a47ac8f50e8d44860858084a23f141c2694823813606323c6c78d104543f687e8824a23b08bc11886fca23715cc88cc6790e6d445e05784daa22b1c1c390511382da067a87bd0f710494446472881791f2205a887c52b221b10a429e478791ce1e1c41f83c2a2170b8c1e151098a5614fa883c7170ede0d2c39d478b91421e2c42183c4907742ec01b478f8f1e20ea882c3c5063e440e41d881f9206207a880c2eb210943fe0f983c4a1fb240c40a50bd861e20663a390bd103143ee17c8253063943e6389875e910b240c44250f79206238a43cc90310f143d63ec90f391d22062878c43309a543be2b8876d0e6d43b626284d2a1d71c842e9889f91ce23a444f50e98ece1ce2873c50121594396037810d0109438e03784a501154386096814aa1bf027c27d840d099143760a580310491436e3b68686a1b323c440550d787020dea86ac0d301ae1702418c8f11061434e3b590d1870a1d2a867c0d701ce082a866c4691af5432e03a8456810f01bc0858086a193216c863c8c50f85431622c90c38c96195437e50c181ba038c01b50bf8e8e22a485ec8e911f542ee114822b0df942e603a84fb08ad42de27e84c8a16b01d439b871508bd42ce08581db041142c628280eaa15f13dc856c1df0b8142ae08581db041542a608590a780de0212852c10b00de126c043489391e2224a109c0d101be083a106c21301a60832851c06f09460222850c7130e75427e2f2909d89ee148284dc06f021a022284cc06f093a022284bc11107be0bd284ac8f110dd424e38987190cf942462f7874aa11f178c3a5508d89ea01d423f840508b1421e27a9086a11701bc0878497010d422627a848b08ad421e2458520a10b1d1c1e188f711f220f2841c3890e9542061c3874aa0ff16043a3888520fb240c47a507b8dfe1c8c30f907991ca229e47c88a6a0ef04e40c347258dfe1c2c39250758a5a14bc01b50738dfe1c94371830ca0e31d0417f838d06bd41be11682d704e541b62ce873f0b4e14942c047218dfe1c82835c44508ed) (q (ReplayFast.packedGroup 6 0x499e8e88512a4cb079c8ba5263a2f207e2930c40524bf1404865525d807603bc3d2525b85f60d7a92cd18521fa0d7a92bc49b0115495618a83bca147043c8515253832e050a928c4f52195493e2e881f8a49b120c865524b8ca2117a924c10504110d1e0828346a48f0ab43a55245880a432a921c8650f661e4442f807f0012111a920d14b0f6948fe2aa815ca273219489c523d8bba148291dc7530e9521ee43d81f8a47307ac2e05237843e44fc8bf825905120c5491ac359077948ce31c845ea4631e5403f51e581f20aec8f247b7807a1eda917c3f30891483e8488210a40f13d422f52058d5e228a8efc86f0a2521ee8ef87e28ddf21ec37751f38f6e01f2396c1e702cd0ca647c90e1029618a409786fd06521cb41a951e9900e0a128f2c219007e0a14401807a8f4b02943d282848fff025410c87fea3c71e848efc7b90285102e3a388450789102620584090df9475e0e88864a3ab01ec89a9140a1431d9c85051cf8216473602890a6a38f237c45085d2a2fb0af413a880d81e6011440651758252058a8b2c4610aed458e39a8684868f4244290433f867e1bd41a35161a2ca11223d6c0730f591ffe15d87fe901b0244406478581221e128a8c06b239945360359150a29303c48a650c580ea43123c0c4e70f011dd60368774a1bb071c8a44283812a0a0a866c0fb23d1240e04b91d49203025c8f948ff8592479247ec06d22f923ee27491608147024405148f980ba437247bc1c7241d23ce03a920691e301d490248e9838e475a470c1c7238d237627091de91a702448f148c98586458a463c74122e9231623a90cc80ff019c03f407b80ce01ea040c067010101f6033807c8107019c04146958e7a1a5234bc73d0d2d1a4e39e86928d231cf434845898e7e16222c2c73f0b09160639f85808c431c0431046238e02188a0b8c09302e109660358258814f024405340ab812202aa142c095050905ce049817282eb024c0ba444b80da112a224c06d089112d604b84b4888f01b4223444f80da113a226c06d08990976035825c84c301ac130425b80d6096a12fc06b04bd0576034815c82af01a40ab415980d205620adc06902b5055603481548967025c25944b7812e12da052c091014902a604880a886231c0c188430f8e060c3a189c70306250c36381830c8513025414444b9812e12e2391c6ff0e450d7e3a0835e8b0f1cfc2c345838e7e160a1b2c74106c90d8e3a0836286c31d041b047278dfe1c9a143c095050d189638086248c3b1c0430e461f8e02187a042c071010922ce47488b2915323a445448a391f223723ebc8f90fad1de6470877890ff238443f47b991c21ee2432c8f1239d1dce4788772908f23c44324845908e2112417c847105d2076423881c8ffb211c3fe47dd908e1f72450c8a311412236451888c90f7228c43d48639146218a3edc8a30fb5100e4698402917b234c45e48b591a622d2430c8d310c122ae46988aa8f07240c3c148b7920622da457c903115d20e641c88c8913720e444d48839072220a43bc83910ed214e41c88529133226446347eb91321faa44bc8c5112d220646288808fcb23143f2477791e61dda426c8f310991fa647987e88e8f24043a348df91fe1d1a46ec8f70e8d236647e8746912323ec3a346ef91be1bba424c8dd0ddd1e0e46c86ee8b4722442d144039092100a00cc78300311dfe3bf80188efb1df400c47798ef200623bbc77700311dce3b98018a36703dc03391b2a45b0d740e782c5072d44a60359128a283048c0349140a44f071491351f589ea47d28cac073232946163819184a35b1cfc8d6511b8e2a446a870c05d21c1422603a9088a10f043c843509f8226427a135c07304d509ce039827284df01cc137426d80e609b2138c07304e10a6604e829888b301d422c416980e205a2046c06f0119058e0388162811301bc0445077813641da0c3c09b030d061604d81848317026c0c5445b80ea116a22ec07508b942e620690b8a137014c84d515d821e4572852c055214941be039906ea4571da43a5522985c2460a3ffc7ff05091ede3c988f30f6e050a8d9d1b300f5489e049811d032205c2912c613006d45b607c916ca447082c90e8208a443076c0b3c07102cd058603881db02c1487e15f80fd07820bba890c07103b6448290ec77121a146be0e7806b063246ba857c5e5215d486e0278103214d1f3e04987cea387470c1ce521980ae052a90bc1df0bc2082a90ac5e10419117e03a845ea427455441947cf82ea1f3c14451a18e6a15da41bc38106f11f3e8d087ce8fe3226441b43ef8fe2238441943e787de1d241f3486d907221b2908c05321c91f2647887c8a41f046c0aa520d856a041c17a520b81360794901518d83b603aa400c801051115fe0378053011115ee2bf857b20f903362d780cd231a225a3d7c7af0199482602990a8a40f12440445205822a13d40755203822a480627b80ea8f0b1e14053512182c2007c89051d381d600ac0b147c185aa0bd23ddc8c50f751eb603380cd00ce1eb447087c123a605528ffc3c103ed47f604a9176a3f721543c8478180ce025c3c091dca3f3235c4238845079147de3e58856a3eb01cc244865908b9468e8d181fca3e70fe48ea5151a2a20332894c2c3225147c608a91ee90cf23cc43351ef813a0b3c07547a980ce03343d488f10f22) (ReplayFast.packedGroup 6 0x25e441588bd22e61d9c51a86ff0126025c357930711ea28c439f8741141627344f8c4c502fe324a4d7c9bd105222a447383630ece28d43b48a1f0e8a26bc20b8433085228a44f885670e421b7c30e49af86c61da450f859d141614ac4de882911ce43cc3b38a350a8614f409e855f135e4cb418749bd93f6239440b89bd14524cbc37d82f7261710cc2a1813d061e26ba4dec3630ed6277c3b48a1f13f623943eb930112f222e445389bd2616282c3a786af260e28c43578917011e131429585990d4205f42fd86130c2a187401b8417266305242a1532f86c61dac4ef8769143e27ec47287d7260225e49858a0b137a1d3448b808f0a5610cc2a186fd0292051c995c60b0c1200da98cc0b909b54c062d0930093f70d8c3b38a3513f61c243b48a1f0ac61c82985c363137a1d343a785a50ece28d437f8769143e024c04b80950e7e16749948585111a237c35786ab145228c430386fd0d460bdc1499318937b4c2c50583630ece28d43b48a1f265623944de856313f54cae1b18769143e024c44391ad13f526f69858a0b26520d8c3b48a1f0b3a1cfc3b38a350dfe1d2439289bd0e364cac37e932f139a0ecc3b283750d621a6c51886ab26461a52997c093012a0d94996c6e30e414cae049809505ee0c0498c532986c61da450f859d0e7e1d9c51a86ff0ed6277c04980970a46161c447888d110e1f7446f889d26021abc4bc8a29017210cc4fd84db0b4e158c28385d2a6174c2c9908a30a64b13142c95321898a4c7e2958592a6170d8c3b48a1f0126025498f85a112f214ac2ca817f26154c7e1b186ab0e7a1d9c51a86ff0ed2287c3b589df0126025c04a88df11ea1f6c45b93010d2e25e43758365139a4c6e0bf93178a5616521b1c363111e20bc3a58093012a0e049854695812e02543558694a61f465c1e252ff840607fc0754363a61e287c97f8917011e4c7c1b19317141613142cb93250b254c5e2cf931aa5ff024c04b85a50b6a282c4fd88c18a4a16221b1ca310e8a024c04b809126420d8c37987050e26164c51a8a0b0b3e25e439188e5104e22e497f80b91b9d0d8e5188093012e02543b0875d07161ac434a88c1105e0d8c98b532194624c843b0875d09fe0b8436553218e2628d438286f30e8a024c04b809526421c8c47288b925fe1a5c2ca86eb14160d942cf89cd0e960e0c4bc5321812e0254414882b11ce22f434a8697260e1ac436f8a290eba4c9c389855f0e4228d298fd31f2642282a992c6f30ec2078c3ae82e10d861d2c07583690a3a4b2410185f6a6434c3c50f85b50a56164c2ca93210e0a1c4c51a872311ca209c26293250d5628c2993c4330a794c9637f930f143e16d42628a310e7a4bfc991c8bd11b14bfe04b80950d2a1a5c35886eb0ec61d2c97f836913994c869878a1f0b6a14ac2c987610eba0b8427f84c50d954c7e04980970b0e14944fd530fa62a27348418979261e1d14049809521a626bc4ef82fb26020d948b987d4a63b0a4c351530fa61e168498dd08312f14c661b289cca61f4c3c98bc9cd262b0e043a553138fb21f7447387470dba1c82987d30f0e82024c04a89af11ea0bec8b98364a6230dfc3a5530f8e0626ba986c29306e94c2e4e689af26130bec1b25307812e025497e530591ce22ea981d1910e414c060498091034307cc0d04889a35a22244738720a5ff024c04a8364a5fb17fc34b52fb89fe1b2a97cc06b10ba459c89692f790b2003c12d52f58132041407552f3880a120486548498c8e22d442452f18992101c26d52ef80ba0922942c11325094bb622491fb00fd4bae0ef811324014ba6034855511f643240ae52e7808601a407892e511ee452c3ce52e583320292971c2bf07820e5a970c60d0d414b7e15f83c10f621fc41cb52cb81e64b2a96ec0f3008e1e1296dc04108ce112496cd1fb00f93fb6233846d1fd94b5e0988160a5ab026c2dc85b501d600940c352d383c204c40c252d18b1a41da967c10d2133015484c51e583a60c640aa414584f24794161821f007a45b408d87910f2644fc8bf912f22520a2418c88c702894b3609581d9034a06123d2c2c3043e1e92965c047014d4b260c281890272164a963c053094a0222962c5ed0e954b0e250808ca583079c0b15163893e458a912c61524494afe2bc85c08cc300cc096812f08be196e32d86610df94af62958598a5771c6c3ae44118822103c37e480183624aea3f5c095058a0d74400477f8fd61dfa899d13304b54aee155909107ba08321f2c2d307a24aba1eec3e507ba1d2a95cc4f508b14ade85481db003e058a95ac1db02c54ace10b91c922660962958c48f01114abe08a82f4a55b044494152ab89061162954c791254f138c43252a580e2079c07552a38bca0842950c62d0d0d4a7e018814aa53b0f643a5529b862a059a94cc03b08e24a5e03e91b1014946068c09295803e429a949c6070c5d4a460f382d307a20c9c1de528f86ba0e628c6c07123194a362458088a5170394104528985a64672943c57902e94a162f2820ea5070f5417a528183d60ef293fc35d039e05c21a3c2ab068d49f61e882d305e90e8e1d180eaa4f70b4c0f59202a4f307ac85852778c1a1a9a93ac5d10a2549ce1f98446a453079c0389228a4e307e4937c0a50f3e1f82936c50108bd100e2018848a1630b84858526b8a021172934c6070d4d))) (q (ReplayFast.packedGroup 6 0xecc1808348a89b01cc0378d851f8a09dc7c643cd8ece1c4c039806f21d2517c24f945d1f4a3574a26892104f23f843a580731f4a01c476c83cd200e518e18c892aa8c3254c49d8445127d517e07180d10a42434ca2e4f7380e601bc69a8f9504f63daa4f7c27904ee3dca4dac9b504a627baa2ec06f1aba01cc7d280e101a20bd47f0945b84f22482a2cc6050cdd515e03a806f1ab209dc7be545580ea01bc6ac945384f23f72a28c01b004e0922a27c0e301a21482a26c07300e20eac19f544b8ede4342a24c4a50119511e853802104d551163cb885b08d6111ca21c00900f94b8e0e492e2a8830af48a847758eea096a882c1cd039e4412a1fc6f70df608daa1ec38106ed50ee0f08162a8730fcc2328446a86f085ca1ac2cb04b548c6289923110e550ce027940aa4af015492b54318966106ca17c84f10d150b68608458a857140c22c54298c1a1aa2a13c659274550967a482791e7d508e07380d704215086360860d0cd1507e38d875ea83b1634411541ba23a09aaa0cc3830e95505e2be8174a82b0734091815ca82701a40ea87b0a823105437e540f81a2033c203805f006d50361618260a817040c04454098872017431a5407a61e1c9aa02c389037a07040958822a8074bfc2fb540191b222f4348488b917a222a9ffc16b06c14d0e1bf9342a3a701c48e953fd80e609b401680eaa7f72394453861ca40f1c643ae44ab8956481c25653f980a2022a9fbc7170d021cda9fac5ff0c394f2e38d83ab27954fce9f988ab0c3e1b7c375872322220c429f9c81b11d60c443718722a7e307749b253ef854249a29f6c4c509b14f6630293d8a7d71acc3008690a7d30e2405c82b2a7cf027c04e927690331c0c40c53e59a6a3e7c2338fa0a7c73e4c7d1868d1f594f8645488cea7bf00ec3c25133a26601fa9eec5a50bad4f6e43c855ca7b319dc31753d78e1e180483e53d58bfa1c0483e53cf805a09aa9d7d36b0ba9464e28c85f8a2df4ebc4124e278ed61d2a70ece271c3a064c6cf508191ca205c4124f15861e3c1640e88ef0e413a4e2b7853c9d0f22ac40d4e8585f20c3a70dc2f922dd206640c91849c0f239440b91849a071c2c4aac6ff2325247e48f8352928f027c04d85b50b2d247e3b79081123d24b62ff861e923f036c016826b279e381c48f892d27a600ac00e814b019e429c06c8929126a24944a3816d128225546818f151c3615c41058f0492ab2494067801d214e00b404d8e8719c2094c13b89551d0a3a4c33a82489e2b033c00e90a70ede0374017809b1a06386c78a8f050a960f4c789845f216a194487c4e1b863209dc4634d038132026c67f8cb10632066468183d319f9381e48f93d3005600740a580db005a09ac9e7892d126a0bfc04d8929128e0c3c0b688151c0e386c8b9831906c14f4e04f809b25794f4604c809b03794f3e06c802b02d14f3601d807aa7971dac3b053c98c921bf2782c09901363c1470d81991b8d4f1e28393c591b21e2436a53c391b222ac30e53c18566036c06782f4a77f00740168248a77b4c8c34953bb863e1e3439153b98e82228a9dbc70b276d4ebe40e93aea76f0c7c390878d8f1a23ba786cf0d033237429dac52109ad4ece01d807d2362234a9d8c6ff0e42239445388a30dca187a9d7c8ef0e454eb616b822d04d94eae89a8154a7530b449d153a78dbe1ba42ad4235846608d437e53a5812a0aec3d853a3844a09b29d0c06b042e1dca955c40525554e7e27583f90c82113a9cec12322a54e6e04b84e910c94e6616481d710b14e5e2e285b0a72b078c1b88184a72704449c8c1dd01d54e3e088938d83be03aa9c5c50308b94e267a68fdd200a077416983d507794e1e1ef83d31fd141ce1e2883d107e205c4739072a70b1abc99f5383a0f21c8a311c5ff0c454e069b280eb01360dea9bfd3050d254df636b937b8f1223aa5ecc5fd0c022f6296cd2d9088d4de61a6873aa6ef044c0828da8a6eb00ec05253738afa12ca9b8c68d09694dbe0e6812302e14db616983bca6d7228446f536981de00ec942818f01494d9e0258142a6cb027416c80eaa6c71a8c86f51f388e647ca9b0c11b0246364a9afc13710454d763bb8792a2a701a48a94803900646a29adc21f23514d6603093578c5a09229aac061006d4d4e3b4875ca6a3183c9a7c71d0df94d3615d821905094d2e07480d704da0084044534983c204c40b4532d89f64cb28abc1c722ae056a9a3c1e306e20b641de5345a1e620fa9a1c39f06020dd29a0c0b903814cfe2fe861ea67b22bc452533b8256061299cc4290a894cde35788f4a66b1bdc31753338a5614f2997c57122114cb62068458a65322a445d530b91b21e2436d53078d5a4c1a6e7c52b0a85324e05c817f037d28d62958a318866150a514c42f0a89287e3b885f09417236445e869693f720a44f8d0f31049277e14990d6939b16942ca49bd8c0e1a824d7c89d0ba525e60bf8594922f182c01b482b909a21c21b1c82b145226bc1b1876b13be1da450f89bd105a1f6c980897922e61d9c51a86ff122e023c04980970122273447a86ab146202e44f88a0b098a49a426c8dcf0522109421b817d006d27c64158a29135e26f4416888d105243cc04980972652161c376930a939b024c04b873f0e821cf450589cd13e228c2415c9af06c61dac4ef8769143e26f441687db2602) (q (ReplayFast.packedGroup 6 0x388ca538a2d8a6a164a510c123038e03dc26584d11ce236b4273864383263c2a1fec193123504960378cdb1f161184092876f28ea15dc66c412580de01cc66480711982333403294d3198a071ca6a8cd90bba335c668949709c2118c07f8735024a11142a8855907fa190c1fd8091012e32b42678cd48c8701bc0398cc901c2034416482bd199e46dc66543fb838e1ebc3d887e5225a0fea1fec06f19b2333439a8c7100e6332463782170446049c66388a511c618b4310872114590fee0e38261062a0d541df81fc824f088c1108782824b01bc6388073199201c46608c6f00ca244c50083fb07fa0b2418c885922ee459c00a8125024e113c321863d29ad0ff60378a2119bd0fee32082cb10b2459c227801507fa0fec8bb831b062e535e390878311c553562a5893ea9a717842f294d199b211a466b4a218eb6333a50dc4170bf6189c3068a1b14421ab430e54cf8a42335aa57c85b22ce431c42c800d02ad3e2e2e18f8a9333094c4cc4f8b8ede52bc7c554c5a98a1d2a7c5c76f0a1e3e2c23080e301a201bc29085771b0553362ff86ad0c3d5136302863093c351346a1486390c623b24bec97d03e62782a65c6870d0a181431a54c781264522a62c14b29870e1c1ab4f8b9f1611843b785769f175314a61850f08c2009ca63846d29961c9c47288ed102e22842ec85d30b3a16847c5823929920c4c99989a6a90b219c3f7546b8bfa1872820c2c923cd3e2e07b80e301c20344039807128d6148477d8fc31f16071c01f8277042e01ec8d98791077e44fca4280731f8601c477d82bd11c2410412d54cba98e11b423394c52986143c230876f01c6034403980270a423f0c82594c91f1609dc4cc54c98c5a4bbaa63c76f295e143c23080e301a201d4a6454c5a98a531aa64c52120ad531e230876f295e01d43b7857720b95316230876f08ce11b4a62857720a5531623694c30a1e118407180d10a76148483254c38a1e118407180d12986148473c4671902e0c4a336c6710de219b2a61c50f08c2038c06880752986148473354c38a1e1184233944f1cc210cc3b78686a983037c0688210a97f40d4a5ec46d204952ee80f94b988ce40527b9c9ef1ee5514631694509e17024401d80a50f421e743ca915510ca01ec12781549baf06648f14dcd9b9a3c2c0cb8dd69b9b06640c88dcca96f452c0aa54b592162192a59c4c50d4152c618c82c922ad52be2b38561140152b6039807500de34ec16582c91afa1d6c6b354ab87a60842a54c3f909654e760e6939ca94f037c01281872832208aa52c8e52947205c18654a1847a4612840d0810e4d330e67e8cc5195a064c6614cfda94232cc0cb8cfca94306640c88cb0a3c7478c052549f9ffa3562a4ec50f1371526e490894f2902254aa4cc06f1ac5525e0378cdca92b005c00392eca92701c40378cfaa91f01bc69050e98e2643a27e2c3831f8951de2b9893a8edf1dbc1e6857328ed5236020807d083a21343c95477a92224ea668c07519a211ac2388e5e99a301d40378cd308c633427fec46b08e240424dac46b1b191dbe4da876f1ffa441e38987369ffb524c49d89b5220e523c33d86791ffa51daa3ec6791ff926d64da946d869a42824dac9b52926523c1e68717291a51f407080d10036009c49d89370cf60bd4124947705d651b24dad493291e0384068807300de006c0138d3f21421c4c3b38737136a24ec33d82f51aa2092469689bb84ea24824dac921220e01cc0378d3f00e233dc00d8027136a092469682751aa20f446b48319133608f44dd5493879a52462878948a91b141c03a806f291a2612a47c3cd28ea141c03a806f291b10a4253548b85d60f22755c54b1d554b6e1f992daa91301d4039806f1a76521e7b6827b1f2d520e03a807300de11a423a8d3aa90308f4a3c49b58cea19ec4da547f84ea09dc6a85479a70a51c6743830ca0cf0fcc20d505987e651ca820c07500e23bec82b83190c8241043ad9066879b512c82c83cd28f22484037947f1b063624039806f1a7e038400d8027255e51c46a8824904ea34b2a3fc92101c20344a3f827704f25204a41948585ea3feaa41c0e10036009c957947104923de2a40c0e101a20bd4800547f80e63f0ca3b94711f9151f63b38736a8f70e2c1a4547981c6037c2e0910f28e951c607180d128e151de493892100e6006c0138249129e08f47b75475929224ec2b0893ea8e319ec290546d84ee3de282cc3cd00e6006c013893f28de41647e3892104ee41a47c782490cf651aa7ffd2af1ffd41661e6893f00e2416477e946d28e151ce3c9884d083551c6a37807100e63b0c070892104f24abc767546d80e601c482c8ec3079a24fca37946d0ede0d2c7fe87150e6e19e4a354ffd92423ff44955059927e51b403a80730a963efc82c876f06962524490892b0ac2094c49d911b12a5416603a893f0a9641641e6946f124201cc03a8fbf01c209e49578ff6a8df01d4038806f1b0e33e42a58d7893af0bac4eb546d879a4282a35c07100ea038c068852120c63bf482c846d0a962792a34c2610f860572a33c0df01a208441c3820aa89b09d46a9534187124d027e2c17f03750f361e687350ae63f127fec25312a53f163b380e301a224842908073289a519c7e282791ffa0a9c3a5546780de3612a32c0e101a20bd2a2fc927230a24c2a2ec07300e2) (ReplayFast.packedGroup 6 0x3ba47374e0b80e601946d48d991b3a132c6d38097290538262768cc103aa1cd47578e09099603bc048855503aa13b423086870d0a18b431c8e0b00e60194a418e3304f62622705c07300ca38ec7258e3511f647ec8e44e099cca3932660c4ed01c201c470a84d10bd617a46c88e090e96072c6608e6b1c193306038806f198203bc01d80731c6e382a70bce0f199e118409280711c2e1554a278e149c2f383c0928ccf09da275c230807300e2385ca278e151c8207547598da9099e39bc7578e4d1dd3025c03294829d671184a278e651c9a3abea328e7f87c24a72732c0ef007601cc7208e3780ca0af43c24e1780de038c06894ce9c1f10cc667846b13ae01bc66e83d90e6a3342667c9d707b2049403a8ccf1c1e399c03a806f19a639b4727873500e2384c0ea84e301f601cc71f846100ca385c42c917b0d0e18b471b8277042e437412c8e2b062a0c641a883d31cad393e03980751c7e0af41648e491cae390e1e894649c2f01d404880971b4a133c7324e0f8a760f62667c3d9024a288429d80750bd21d2c2f58ccf1c55370e06f802510460e0c0c34ccf80de01d466980711c2603dc0ea80731c7e170c2d280df00ca132c2688e651b4a13a401d84431c420e04964818f24e1110e07b84429997207418949d787b2049403a80710a76394c91e8e0e92271f1c44d85b08c871c2439044438246190a1ecc1250b4a01cc038806f004e0f642218e7b236e275c66584ed209a333c6a88d8319ee34fc08082bd08c615546b789132992504c696912d042e09d412c83191ad2370c3b485f09b87037c06894ab22f9333e6658547127d332e03a806f00e235dc9ae8cf093af01d403889d7191e332c23a8ef11fe61524a3a4ccb80ea31bc64785a500e2009c82b8ff51de611c407d84e304f20af40ea9045299231c401f8ccb199e3d942e4891521b9332e06f80d100ea01942f885f30ee208240c781b11bfa02443f649d780e601c4236846b1f863beca628ffa88870f6409285a500e2019401389d714423abc233846d1c86393c70b8ecd1dd23c0466580f904f253248488eb31d4a00fc26881cb0886370a727c1251d5e15541ec89d7144211b4721945d28ea393a721c5a500e639fc7214eaf824a28842d2807500e63abc73f8e3e9d5f04941ec89d71442169403a807100ca009ca318ef31c263b242398ccb01f209e415e8ee51dee53248488eaf1d42132c01f81cb1dde01ec9cd8790a8c704941ec8a210b4a01d4a318e7f1c91518e4eb8279024a28842d2946329a1534e3919111061d534603a8e7f1cd15316276806503aa1554489948381f209e415e886522a61e44002807aa8eb09e44c454638a9226224ebca2113ae0494a2ec5a51cfd332e3a48e7d0be9275e1ec81250b4a118403a807100de332c6698ccd19821554a2e89d71311517607180d10a424e9e3b8874b07b617d2997d21d0a4146de03a91b7265e39a423a8e66a65f11b42358e74a36f01d403794d119a50f6609291b7265e39ec1ec9464a65f1d242d2846101c6038406885210bea0f7495751b7824a01d4038806f236e4cbc6ac8ced29aa357a997c07500e24cbc8108ed726bb152449f532f80e211b476d923d8aaa24fa73dc0751cf64196832846d08d640b2832d02108ea407a826c06f209a41942348d84a36f1d2c1f09464a0bb4124239905ca09b11b4826517d80e201bc68e8d8319ee17242aa89f4a0cb01bc6c4504d88d641927c3c0e11f0e405a81cc21f22a13ffe74386249fdf0b0c8b44f8b84ee4aca7c3d29d255d0ff61e5874a824b0ff43b481250e953d6e78580f900ea01cc7b68ddd007e234c8d8807a9e170b8c13c94889cff1da473f85f49e0b3ffc8314e8183a6479a73fc74b1cfb009400d81b3029539ee03a806f1ab2357c2348d5c9cef3414738c3810309110e15e82170f0a029c22187a122f6096a735c3d9255d398e13a94409a6301cc03782bd057634c2092ce5b02493966012801b1cb139863a58e5b804a006c1c4814a9cb31cd4a624e4582fe0c041bb4e398e365172717cf05104938b67a7846b1e99388e7ac846b1eb5386682685eb1ebd337e81c83e51fdd336e80a85dd2031335613b8f7e99a311843434ccf81be034403a820b0422063c0d883bf22fa37f2664c6e3061d331e47288171d09331618c903c991f01d40398fbd29063eea638cf8708ea3e12637d05b08ea41721fecf8b12910496092807500de334c1fe8e6708ea11c407d8cd100de01d46698e691cda394c39a80731c7e256c4828065086624fc4a787090e42239447188a710f24e9c2ad86210a4e14a401f821726ba47221fec06f00ea04946698e6b144217742f28e6908e6397c49f856512b64cbc63784d100ea388471581b907fa3692510c461289d049623080e301a20494235846d144239fc73c923d1d0128860928f8b08c22884a278c70991b09e44c74c7188ce11ac7308c7128a238e2638c0731c8209dc4c74a2188c20494233846d08d63e2c5108c711caa39d439a85e11c5a03dc6468c8f00e6390472a80711c2a019449f890512b611142a8855908821c84471812707f60b2c1648e7b0eb63962638c07500e601c42ee8e431c2e518429f86f30dee1bec339875b1cb60d24a314c6f81be00944118187070613440e04a2180e601c40328e7d1cee391470c8e630bd617a471784cb1442)))) (q (q (ReplayFast.packedGroup 6 0x61c0c2835908e201d4267858f208e1d2c2e484e31c921da448a450b9c96037c01281c7030a0d6407b80751c9e142c7244e4f812a025c7ea8ff106e209e48f3903a9c9701d401282bd05920b0c7f493951f9d39260e3811b01ee00f403a806510ca1eac8a7879122d601ec8b688c5049a0a8c8d48fce9c6f064407b807500e601c40328dcd1e263c747468f23038e133c7928eaf012e137c78c8e0da2da0af489349618a9e0f64092807500e601c43a489610bee383471d81911c9211c471b8dcd1e263c8c26782a5055a3c9478e8eaf1e2e3c3c04b84df1d1a231416190dc9c9301d46fd8d7d1e4d38ee1c4891a9c6f16d46e14e0d8a9e1d244b085f7024a04f406f80250142066448d8383037216d441149618a9e0f64092803d027a38ec72580a1033238340dc8e370a1e01cc03a8fbb12c2392413c82a71fe5392e2a78e3b024a04f403a8e4b037237346fd8e4d8a1e25ca725ce3b0e920f6409292471c92143c4c782ab1189392607b803d01c2037c03a807300e23eec7788f271f0a071c0c88277236625848ea83bf07060c5418c83bd2079390607080df06d20ef271fc54f00ea524480f4e3b81be00941c48e709c6f071c07b92709c1b049403a80711de236f46bcc50f1af135f606f8025035e39c26bcc199071225ca2a7c46101c6034403a80710a9e071c0e281cb1d1a3bd46bc8dc30b6a14826bcc54f038e01c403a81cb1dea423c510454f88c2038c068854f0a41359e8aa811b11ee09343bc4c7ba36245b2462cf0b00ea52243f0c2771eed153e1ec812518f61f842a7813d2682246a3f0c125027a1f840e088c512351f861ec812501ee00f43f187950fc21e7c6b380a500ea03840398ded1bba45b423b8de69acf037c03a8025031e39c46e64c7b8b860f6409280f701be01d401281f9031e153c6e681850702231609283d90a9e066403880751b7a423c3a58dff0bd24d746fe454f89a213342a784d1027a38942a2454f831e064407b803d01be01d4039807100ca009415282ad070206147928f0f1e2e3c8c7898e8d07ea472408d84430f250f661ec893e88f70aac71243f783320fda221c095043e1dda1fbc0f101490f66092806f00ea01c46788d59027a0f6423d8d7507ee35dc46285490aca35e422185f90e96153c6b38c7b1a0a351e8848dc298f701bc03a807119e2046c0398d3b23ca1efc897916b0592155c65c82ad054a34a46a382170505155e02192528a9f155c1ed806f00ea01c4678811b01c2037c032854f1a0a024c1c083bd062a52b43ad8d7d18f613940da914f01ea32e263dc0df01a2082263cc7b90f99153e06f80250a9d155e037807500e233c406f802503a607346b38d050a9f06a41b4818488871cc44ad43f78abe01bc03a847b1aea0f640388cf11c1a17846bc81d50aae153c271857112b62414221806f00ea35d4092807119e2046c0398d3b18f631e46ac80e100ca012c390909711c6353409382bd020221648a78779062e0fdc3c14e0d87b21da47064e11882e373a706c12500de01d46ac83d90b86346423d8d7501fe1d2c037807500e233c40e3811b00e634ec07080df00ca38340fc87e30fc245543e588f723ca0c546b383cb077a0d641b492271a09383606f807500de00940c781911ced375e0cc927088f711ec03780751af5218e379853e88f70494037807500e233c41ec88631a32046c09e847b0a8a134465c8cc1808603c46eb447b80de01d42838d590abe1cd4706847a90c701bc03a807119e217942f58d790a9235da23cc6f70a85110e390886308f10f66037807508c2513ca488d74824b118407180d119821484092844300ea01bc1ec8d591aae118c6ae43d9888604941ec807500de35ec667cd7308c636121ecc3d919823842666c4631a793306092844307b201d40378cc1199a35646ab8463199e357271ad3951a0138962f4874a9c2701c40378cef08c633d2660c12507b248ac0378cc10e6a48741ab4cc19cb6337223bce7f255d04961ec846100ea01cc660847708e204947d08e3f1f763f0466791a0824b33041ec812500ea389471a85eb0bd238dc0e58e131cc2394a709c5e900ea009400d8e131cda1d2c0a585712985384e2f48e590e9601d40388e131c9e03dc07080df243a0e049578e4904f223848f38315077a395a71bc0751cc238aa71aca211c4b11dc2388cc107b2118403a901f1c4a416a719c31911c138c6931807a9c4b1cd41ab8e17a43a15da70ac5eb289d11de660844307b2049403a90111cbe11dc70a8e171eb239f49624e178b4a07b43b485f69c2b01d48248e118e6a4592707c6050c5d11de2218cc100ea0f6428390110abe412423b87351c1b21844ad8e0b91d61c9a667c5e91cc13306092846107b2110c233846b247a157c07180d100e2009400d8ed51dce3844776873512b6148439385e911ca205c0a58927104a506449849d78bd63d2a221c3d90a76110a23ec07100de072c0ea8ce28887049466784ed13ae0f642d280df00e601947078e17198207542aa847d292e39e472384cb09a217ac2f48e731b5e38c43a5809701de110ca588e251cba0da49a092c89c13216c44b85b088fb049466783d913ae383c70b8cc10aaa105c2af87351c1211f443088eb0e4e2802704c3d913ae04946678e0f1c2e33042aa81d509da01cc7578e091c1613442678e411c9a) (q (ReplayFast.packedGroup 6 0x513c2f2923d206509563c8914b0f26049401e801b08da01cc0388065120a0f641e68f511db63e9c26588f7038e046c81484e707f209521ecc12500e224143c8914b0f26006c235803d00e601947a78ed91f4a23dc0e3811b02ae10f4220825584aa1dda1e6c12500e211843c9879f003611ac01e852709a2180c1ec85a5079a15da301ce9b07ee36e2293c7970fca049403885c30bd217743a583d91d363b740e581f9033206446dc8d7d1d110f6609289050f22452c00d811b07b23d4c258c1d5080715540ab43d9824a046c3c8914b0f2600f400d807300ca23a447b81c7087a155422087771f52095612a8864828b1e448a5801b08d6119c236812500e2405c80a8ed5023605142f58cdb1e96155447441458036119c2358a212029006e23080e301a201d41ec81450806149c00d8ffd0961006e03a840300364092258d1d9203d0f1e98881848037149c03a840307b201cc7d0814508c2006c0138e15203e03ec1e3879123924d5c7be43c788060f64092807100ea3b5c08d8461028a149c70a901f01f60f1c2f0902303aa138c301838b0bda07b48a58155062a12c498a9388896301d40398fa100ca09e415e94b4878f0f64201807508c204940a280711dae149c70a901f01f601cc7d08065078e408c0ea84e3121e3f7425882bd22da52d43c8490f88060f64092807100ea3b5c08d8461028a149c70a901f01f60f1c81181d509c6180c07080d12505180e03880751dae01cc7d08065067e40141648319121e453a1e3c40300ea11840a280711dae149c70a901f0abe01cc7d085a50ede143c5128603078e0e2c18c833f13710f1e03a8fdd03da40141ea89db078e23168cb87268c070f6403a840308c205142938e15203e143c0398c8d1f41149e1ec807100ea100c76b814508c24194810944f0bca4d748114403828a0f6409280750a16149c30184031fea11d47f98ff900ea13446f380ef00e63e5c4628793239251447bb48c581de00f43cf80a68807180c2308527028a04941ec8075118a100c2688c8f04f20af48b68791227e5144638821704b618e448ac4330d01100e03a8402918b245408d80f901be01d40398065118a31bc70084cb1f82415415e916d0f221e4c8a5879f23ca40fc1e9936912c2417a462c91501f2142c01e846100ea2314647916d0f261e7c0538dfb08ea37f2462ca2d28a22312516c4cb01f200f403d87910f261e7ca288f5b057a029c84f807500ca37fc6fc896183aa4e6a48ac0f9007a01d403980711d7a3bcc13c84751de201ec3c9879f09a2029c6de480d842e0af440680a5077e1e848bd8259062a0d42301c3d9024a0514285846100ea149c70a860328a2231439a803d00e2245407d807b0f22452c516945b1d92046c8f293871fd253044b085e1062a3fdc0ea8154945b118403a8e150c06514439a850b007a01cc0388ebd1f2e046c038807500e63af407d890500ca231403d8791229628b47d782bf03a6219426f8f5b099e3ee2516c07100ea01cc75e83d312c2530418a85e102aa07547df496187a60d4248ac3d9028a118403a8e150a1601cc7dd945b1fe5180e2858603120a24541e994c10bc201d403980651f82416c7fc905f057a03ec8b681d525512456301807500e63f0482d8ff9207e0af407d82791d01180e03a80711ded149e0a283d900ea1184293905d1c2a153a293c14507b2049423080750c06149c39a857707b201d409281450c06149c401c0df01a21ede2f6874b07b60e241044603827a118470a85448a9f4124238905a8a4f149c23a84732085149e822847120ad142e1ef9464880731bc268905c836b06d43a5414580ea05147a684031d5e3d12201c3d9028a01d4039945b1e7107be3b3874a828b04941ec803d00ea01cc038854f028a100c0f780c7038e072476b8ebd1de23b2423a916d04f23bcc77b87910f261cd489f912f0286004c08f8259276e256a0f7c3d9024a01d403980710a163eec7788ff303de45b2285c3d9024a03dc01e807500e601c428781f90fc61e543dc852722da142c75e452780ea01c4764850b8236050a258c07500e651547d04403828a25841ec80f7024a00f403a813d00e601c420184b10a1e3abc7d08ed7038e38c40e082a928ad12c60a2854f07b2049403a807300e2407c7dd8ef1023651941df83d1198a4692201c145123507be08d87b6828b153c1ec812501ee037c03a807300e200940c78199032205147dd8ef11bf63c9c0e3818506b207bc154829f1f0a3f5c8e482170586200a0f7c02501be06141ac807100ea3bc40398fbb1fe6392c8b6827923ce1e4481e917f272a4d6c7eb4145824a06640c783d901ee01d4039807100ca11c471b81451dae3af46de8ee5099e3abc7778ec91c96025c26f916d04f21e443cc8865102607bc1774145804a063c06f812507b211c471b8185033225842a7807508c201cc0a28c8f1f4237747d88fc11d5e133c7cb8fb9012e137c20182a306e223147b68faf057e4372201c7351d5e4a841574145838e049408d818f004a0f642388e370322066407b803d00ea01942858c8b191237b47578de71c9645b413c88e123ce1e443c9831b062e37dc8a5939511d2378404a81450886219429384b10c06100a285c0df004a061c4b0854f07b201d4092850b1d5e39ec71f8ffd0e96177c2678a2c8a17142c72580df004a) (ReplayFast.packedGroup 6 0x2941a887a1062a4554a0a815d03aa3432220ceaf1a650c5e0e3811b00e601bc0328913229e07f40fc8315077e0f040c88d3719fe390491d422381fe071c270811b00de01943d884411226453c896886703fa07e418b86d30da20bac0c8819b288245a4111888b18fa31fc83e488b896612d42c1888b0d2528763c38726943703fc0e384e11226453c0fe8319078527d69b585da93b7177495f49d78b1e061a4dcce250a4126ae0e380fd22a50dae0498091012a037c0378025135632c465b836b071206124d5c093012e01bc6be84cd1a0d11063df84410f55263e8d488072749258618a934692271f8c3ef915510ca110622081568bdf01cc0378ccd1a7111de07084768a17071c08d850b22aa1f8c0fc81fd03320efc9578de48bc7170c0e380f701c20344268850b22aa431c3f1879703fa47241df82f5248e3dd2285c4b123ca337a221c1c701ee046c8b68279057a1e443ca914b227e23a4222844125ed0c6e221801b063611ac23685e3028a1da42fc85ef0a163fea2f7c07328b63f0a2f1c93f0886049408d831b003617bc91e89130bc62414233846d00e6019422089611f6a3e1c7ae8fed01ee071c7064961803611042228443024a046c18d85ef247a244c2f1890508da0384039806509a2423c4b0898f1bb23cf407792af1e8e45b413c82bd0f2244fc432815304bd263e09e8d47027a06e448d8199032237424b0c13d01be00949888387030a24c448d9109128605b47864913803611b4233814520a2132c26893a7122517be221801b0636049408d81450bca17bc26584d1274e24fc2aa89128bdf110c2f285ef0636006c233846d00e63ed48288f87298a3fb2489c01b08d6049401e846d01c201cc8348fc71c0a4184782809107f245b43c893a128a23e3a487c555122612c2221c46101c60344290801b063611ac2368125027a038c06f893f0aaa418c88485c086370c6ca6a801a87b304f40378cfd0372246a18dc01b0636110449f431b80de049418d89051a3a01cc69f8145003611841ec83191ad2110c0378d830a1e2524301c7690bf1110e0e3807300de34fc08d80e301a201941f28d51057a03f43d791530fca1554a37852101c2037c068806f0b8607e40c7819125aa342a1ecc905038e01bc0398d3f0236019447b87bf07b2453c07f80f101fa360c65e8d5109a235bc1f9804b08860a7c6a443d980e601bc69f82bd059235447218d688637051400d812500de0f646c1846309c235bc4eb890f0c0625840e9831b1ad1258608d806f00ca453c0488097197a133c6bf460380de038408089b8863701bc1ec8d830c060c6a487c06f07b2360c18d80731a7e0c646b486038ed217c43ad890f0c063542487c50b0289180e03786d11b150c6e0a2801b07b2275c092811b00de360c2708603027a038c07080df01a20194107818f121e0c6c6b48961131e0c541de835913561ebc8a991430aaa51bc9b790ad02fe342a4d5c06f07b2360c4c781530a1e27d24c7c14500360f640378d83024a046c270860312c204f418d80df01a2083c48789d703da01cc69f8065229e0754287876f13b6289475789ab131e354413a907293af01cc0378d3f01c20af44dcd0971aa1258603781011d5e354218dc06f00e634fc1c5831a921f02440498cbd034e342a301c07300de34fc03283df07a635446b482bd02020c640e98905229d0f6600d846101c603441ec85208a4f0f242ed88a110850f6603785e5247a361a18dc31900e601c429f949d04ab1bcc37d8348849f0e24915414580de05140388ced003648f4127814500de006c12a8d5d08c6355ca4c8e7b0abe01cc69a807500e235842f0850f063626e419f875b0eb235941a286410df219cc50e431b8ede28940378d6100e233b40398d3500ea0c6418d8d550e4223943ad8759114e35943208a1d143619ca127c14500de09546ae801b09c204940388ced0236038406f80d100ca345448281c701fe143c4a483d922aa23dc0ab85551ac2093c3d787e503f2063c0c892d51a01093e03780731a6a093c49043d980de01c467681c700e634d403280250fc621640fc82c90586063c0c88d551c6a351212ac46101c60344290806f00e20514676801b29aa24fc6af85550bba35820a2c14501f203bc00d846b08ce09547f08fdb09a2378a12ac14501ee03bc00d846708da118407180d104aa14841ec84d113ae405a1eccdd30bd637c212ac075028a03dc71680e101a20f7417a4145803611ac03a8073028a0954a5d8fa520624724a288f7e84ab04940a2801b08ce118407180e101a201cc12a8f9f22da0f1c7ed4255824a00f40a2807b08c209541e694511ee50f3607180e101a20f1e99792ae84ab0954265902a84ab006c0a2812500e63eac8b68fe523923e040388edf023601d4a5f803d00f61184032809709ce0fe412a87bf1c2a3d5447b81c71ace093c42c425580e63eac032844305363f4a0a2c79122961e4c00d846b024a01cc038814504aa0f3473d8ed91f4a046c8f2900707b20f1c2f084b1205d0f1e092801b08d61e7c01e80df004a133c6f780a5031e065c1098f1f07ae0f1a1ecc125003611ac0388ed9023601cc7d287930f2200f40329027012e0fe49d084431efe3f4415184d6879b051412a801b08da118407180d100e20f348ec8eda879b118400d846d01c603448ec801b08c2))) (q (ReplayFast.packedGroup 6 0x1a821f1c09f00e20cf419a911d0dfa105401b43db85260aba1e6c6f10dee44741e5c2d104d90c6e20d882b0a25088e0498123039a44f20a2c10d2891049e046808b01ae049601190ca80531c1c2fe93fb0e45006e3209434803301c401480730032006c092812708da3b04230846b1df60f34a2d8ecc824f01c4037846100e633dc673846908ca33d46778cfb09a20f346578ceb1442049c67c854728a2339413a8988824f01c403785e5211e338c0cc8e3a805301c40378019028a006c093822300520c6c1ed8ce28637118407180d10a4211ac03883db1d4500a6111812700e200640a2801b024a1184039831b007a11ac014944f1d7e370475783f718f63b2a014c46101c6034429080f708d601c4039806500523afc2678eaf0e963be4765809709ce0af48b6879110ca07240e58ee10ea63bf21b5c7930fd2090a18dc125003201c4037831b195e06640f68223024e04f423080e301a20704726852119e90c6e037801900e231cc63a81270abe05140928a2119ea524c28787351d5e289467580b912e6066c39388e50da6228a111c1270032006c23080e301a2088c20b84670a42384a111c145024e519c038806f0032006c09280e100e60194013822319ce338c18d8cef06d633d426884cb195e33cc021819909ce0fe41fb879d0f92211c25984b50af21a246e18ce1023a07148a4817105860d6414c8ce886d701bc00c8071024a143c1b58caf1afa33841c4819112e50dae6bc81248447519c0388073007a11ac51080291dfe3afca288eb104ee3a8c07b91c90f221e4c3cf8223227e01c40398ebf042e0af412d843f25ca37046be8e8f012604749d041278032051400d8125024e0dac7128467007a17742f580e101be01cc03883e3018e02ec21e81c50392072c7818eeb1d223b8c761847728a20da41e583bd1d9e3ad418a8279256510f605d807101be01cc0128e9f1d2e3aa475384d10e6a11dca2881d103ae36cc74c8e951d063a7413c8369030a063c40643e388ce00f42ee85eb00e201cc03283e31d3e3a5c75384d108ee13b46d98e99012203bc13c82bd228d0f8e23385dd00e601c403280f707c610f47758ebb1b7613b423b8d7d1d8e3a2c15e916d0126449a21ec07100e6019426884cb1b6a37146df847709da025c7068db687c703dc01e85c31bad0dae09385dd0bd601c40378019003604946718cf908fa389421e836b07c632ba21ec4ed00e201bc2688d7d19de133467083f319e604740c8857d096644ec0b943e380e201bc00c8127003605142f585dd19f211f42768ce3024a010c078819900de01c40398ce700ca11dc67582bd0fd90c6e038806f012a024467482a5195d049e00c812700e201bca49801b00520c6ca288ce4863701c400c806f024e05147578ceb00e626ec67341278032006c038846b028a049c111ceaf1d95049e00c8071003611ac039945b1d7d00a60388e1308ce11ac7734019803601d418d80190052119c2358223024e10f471185e107c6386221ec145003600a4233846b0032088c0398fb3024a01942218eaf1fd5049e18d801b08c2049a111c31b08c2385400d831b08c2049c0928029120a006c23380190636046c0a280e100e601942e185e90bba088c07b83e31f6e110c2f1850a87c748f400d422380e601947af8f3703aa13b42aa847729063d0a014c31b003611840148127824e15da014c0190636051400d806f0052256c39a8ccf127e17742aa8d8c8053170c48280190636157c00d8125027a1184071807500e601bc014893f28c210f42aa85590a861c8437986f70a5623ac33987890d621afc4ab84c90d561b5436b850708c617bc6b882230bc2345a00cc31b028a0064230873508661a1a1ecc5950991006618d84610032170c2bb80190b86006c093d23d0edd006618d89490ae2256c00c831b0abe006c230807500e624fc21994610ab2253c33686b10e4223ac3c486af0da9006609283d90a1e241407f81c7003611ac039806f062e049c65f8d43099e36041fc82231aa6006402482a91a5d088e270846b02360af44d584450aaa15642a882228033006c1fc806f08d6320c64080731a8604940e380ff0a1e0c5c65f890509c2046c0a280651aa639fc15489371a5e085c9d080190efa1f7c43690c703f212d48f2819b0d56421218bc0431bad049e219812507b20c6c0a2873512b61bfc2878949120a03fc0e3801b09c211ac20b855f023601944a7893f088a10f42aa85590aa21c8447288e311de229c42283e3024e012418b84412742286c3ef82c9078607f2220c07300de110218bc1c700e601bc1fd8cb51a820c5c2ef874b054a34c21fdc2171cc5049e039806f00ca348c63b8eaf024e349415e83fa87c708e4357862487b3006c2358461063605141ec83e32342523a1ecc3d900360c6c0a2880300de11ac65984cf08c2523c39a85070f6d0f661ec87328f6f43c434347338142141c26b43e3a8ce0f6e1ed874a87b30c6c00d814508d60f64219873328ce523c39a83e28e671d2c39983db07c711ac668948e87b70f8ca6043d9824a006c0a2831b01ea010c235811b00de15c41ec948f0bc226d42aa83da87b30c6c0a280df01a21edc09283d90035244e2da85f687b311ac050850708c210cc86d85f707b2163ca53488b9cfe0d5a1edc0df01a201bc2f685e10e960f6c104818f0352) (q (ReplayFast.packedGroup 6 0x15845394fbba66a14f27dcca770ac629ca7dbc3831eea0ddc7dac1dd037535a637f8d689f670ddc1bc809d1f0d3ec604d809d06f13ebe2b18567156d3e5e06780d904224f427c7cabb0aca2b1a7c3c307061200da7c2c60b046d3df638190bc9eeb06ec0df810504213dce39f873d18c939ce73984d89edb04242904f5f85b61d7a7aec2f90e16534a7adc76b074a1d824d7c5a7135e41b2100c20107d93d662af85449c97148c3768e4a9b6b151409e8db49ea719bc3358f478a06432a725ce4b0a853d1618083b306ed3d0e1408f3d86020ecc1ba4f39914620f41e445598e32156275dc7671d753cde2b18acc9b7b36f436e86e71e293c9683d88e50dd6528a791c6e328e13c663b593109be337c43934f178b4216745a047d98e061f643ee90f30e8e1b9c187419f8b42067a635c60118d53c4e26785449e1f1c74786c6110df92d1e7868c5d0b3e2d1a786c59d0b422d0a782c6f70de63c125d3c0b5086a136a581cf0d1606167c5d34f0d8b3a16845804dbd8dfe36f2785c59d15e12c8e590859d16453c1613386729e071bfc9814de583e63792780c6f906e93bfe83c87209b7b3a5c44886e31b7932de20b8cb69dfb04f48844ef98a563bde030805d0a853bd618087170df91e1e3c387229ddf0c041be4eed8d5a4e0c9fa4ebf85c63afa744ce890e413bae85f93f49dcf20747734ee985f2535a773c6e306193b960f98c569dc736942aa8dac9dc30fec6cc4ed5915e238a767c5fd0e0e41ea765c2f90e1e1e0a5c3c707170d245e31b8631086e245a764c38b22153b1e74383129d871c741a24e8f9d1e1c9275fc1ed07913af60f98a769d771c4c3ae4eb58e0e1c8a759c2f906193ac620994109997332c3a34ea989fe03aa1cfc37f06020e7c1bb4ea78de61652751c1f308153a7e11c830c9d3b08f499f4e9b81420ada74cc3b30e361d8274bc703260532ce65987609d2b1cf42ff86ad1d2342fc30f4e8f85f25292746c73d0bfe1ab4a004e8b899613cc29e852d0a561322744c8e5110e41b2741c4f30a413a0638a86729cfb07cc56d4e7b8e5e127c2bb4e79813e41d429e853f080e051c01b4e77a2221c9a739c4c909e6136a738cadb1cdf159c55e4e6d83e6293a732c6af0051398e21a93309cc304ac0a54e5f8dfe1c045d94e5da59a17d272dc1f31cb3143c2ed4e578ece35e2729d4cb0c6d26c637f87031361359e3848d669c5b03940738e2c935f221c4d74e4f82d64c22726c6af1ad1392e09e830e9c93146c0754e438eda1d2a720d1b50e4138fe35692fc9c771c2c3914e378ed2481a71ac76b0eb927c64f888ba9c631c643394e2d853200d42644c738e0e31cc6774e2388564f6270cc1e10262061a709c1130a41383e45085da9c1b52943934cc99146224447290f319921c8a0d1c1f3034538162fe86af2785380633a8e0e9bff22e446686d49bf31cd468a4df78bfe320a462c8c5079137c633888e49bcf4d141e44de58792465c3914de18046092244fc5db113e1c9a6eed30921fa46126ecc8a1108a1b4e2ed86d30791191622286449baf19cc3358679219505360a6855c9ba310ac31a4dc58d56237a216c42d09b5370e40e830e998f331c3924dc1886e091c31a4dbf8dd60c3a6ded0f3061d36ee0ec80ea9b6f10dc26d4db584720c4a6d9c06922ad363635787469b1733bc39e86ab2645361e16782f494171c04505419f83e6067a6bfc49f1afd360611682d7053135fe243866c9afb03540698299006206126bcc7130ec135c60ec820e94171cf435685ff141531b63578c6c9ad346443934d678ac64c0a4fac1f313e9354e07d92309aa31bfc9894d4981e249c23f5c1cf0fd50c5e07883169a8f03eca224d43821602326a0c6af27e534e603593989a6f03dc0fc4d3389c64e5a698c1d525d1198628186608f0303ec3c04c838d5e320a2a7c5070a9d200e04c88028aaf04742ab4d25808a029a691c1d1282d345e07a80a49a1b0b4c9c94c938706324a683c0f525310a0e1628282920713ac481490189ce240247ec2c711f923ee03688fa99ff00ec0514c7b845e31ea23ec4df08f933f60f289d687ef010c1fb4cfb85aa425a311c6ad0c4533ce098943a99df1aac9f54ced83be4a12674c10d230123de03488f691e7043447948d381de234a640c76b190120360f2880c879b19341e64ce18ece441a66fc1e525a1336e3b390f899a319043ba4ccf82fe165a666c093012a4c22662c50505b603aa65fc50125e532de09e8542996b1c0c3a088d899671bd41ba4cb1827a0c4a657c56f0be1323e4738722991b19d439c87370cd619a416e83250a024bcc3198c8b844a09aa644c3010681320e11e861e99030eaca0f4c7f85a209c263ec031003e092263dc32304dd31de112826e98eb1abc30e4c73a60a1c82638c6070c6131be36d937b0e4d28b607c8774944b44d403e444b87e6112a510c4ff05b61a743654775a92a1dd250dc21f281926ee3b487608a9f11ac2a749b5821a0bd24b9c29b06f5255e6908cbf19f64b9c66e482ba7c21b5a406c1392839200e037810321611fb602784a328151f8625094328f6f085c16482588e67079499d45ef81ea13943c245e38b3e444a2acc6fd0812142e308803688fb0fd425944778ca250aa221c62d0d0e0a84397874a8883521c13c87e0887f042ca24443da5760ef220ac6130986) (ReplayFast.packedGroup 6 0x239440b801900ca1ebc41a8953104a3c5417c839c92a701940eb88650f221ec489687af218e01cc038806f12a600140038049007a3acc8a7825919cd254e0eb807500e601c4037807f2982338c68c8d110632046c91f4909a6022422486c5510b4a252438286f300ca243438d899b0e4a239447688ef0fae209c4508845134216ac2d385a9134e254c1c8838d133a25e44b281f30b42176c72081010f561e7c753816b0342067c02180a692a7254c4bc899d0b2a0bfc9ff4953a1fe25922ecc07500e23b4c2aa900483eb23bc42288ed114207d42ec8101079114a608d85290ab9154649f871b19421c144a4871f21a61c8447688a111c6207c1a886f500ea1c64493893712a624ac2a8940505f21d543ac891b1e2a04f47db8931071a51c48078641200952560bf838306ed524e277821728ad328686980df0e3e038c2e087190e360d4449385518dfe01d4039807119423b748118fa90aa2254c495863d1dd1518e413948e93cb05b48d649119292158c4f24909921233344bc891093cb00644f286f328c552462d38942a91f0bec1b0431d85fe0c728fcd1f90c8545e607b81f722f201f2a44c467209d521e37c86f106891e0e40b874105f6392c3c154839a6a19046ac54758aaa23a2a38c2ff071a0c72a37d11304720a04157530d87024c32a33c57320bd11e623c8634a8c7157c88654618cca4cfaa2ec0b909b149c63569270a2271ab488953f58d5a4fd2401c1eb10050f6e1c083da9a4b03cc6924d798ece35e272fc7031cbd110e24a8442a7af1cf49eb51c5859a47128a7c069229d44160e29104a5bf072496f5237858648daa2dc069295d323638a8c8ca8af19048b0801aa8ab071c9c152d988e2010403e4d478fe61e5c03d800704b523a66a3846b218e23a400a800525b15146029883a9bcf379c412544585e60bc40755435870248aa489c769122535e6389875d05c235e2a0ec05101110fb61c283eca8371c64364875ea05340a439154178ed217d2a08c5bb0bed50360899182a1eb1da42b885f08bc7178c87a8824a61f4c3c391540b85aa4e3aa02c1f30b421752a00c05501154fee04c809f09b14fce37986f502754fae30484270c5d4f863e587928cc7198c37e4d4b8e3a41d46a553db8a5614bc41153d18c16091431853b583b2208a9d3c30510454e8601b817b1f650cbe19786fca73b10cc26d49af8b3a26ba9ccc4270a5a150a9cbc09b013a0dea9c3c09f270d4af60be92bca7270b3c16a86a29a2f011c68b538983c6208a9c3c407006d4e0e08d8156a6ff0b6414c537b8d1a0a12960c34525820d027f1c6f70c69357e6af8fe304f23e9a9b5c2dd04d94da62aa939ca6bb1304269535b86ba295a0bcc1790b293ebe38e8d4ba65e1bf2693c03d00f927be6a58d2713de3daa7c7cfaf1f1d4d3e1a29345826a1bf2997c3032689352e9978d4aa68b0c1401b49858032261299fc2df04d94cd60359482a5ef4bdc7ba532f84f609d469a53239ac63f94989c2791f554c2683a8037028e14fa982c0b909ad352e7ca89ef1a950c2e1858408a60704b409786fca5fb0c141a052f783be06ea974c2fb05f22ee296ac55f1c194b4610f87eaa58b4bfc07580ad28094af62998594a577434c30382930d4e027c3518389017237049f484c3056a0b5412282f501a2044401b817b03794ace1c48f3c87471d5c37e43a187420e8a25dc4d725e212ec85b44d5a21e1352954c6fb0a794a767ff830ca2231bec731817f222113562148519221a151429687690bf217c40d890b709a94a0e1409282a53314b4942c4230a794a0e2578696a2231bec9e991110b3149c62ff86908c8b1acc3224ff79fee23d2931c7150eda15d488c51938eda15d48c9525387060edc0bb83769ebf0ed47af8374a47b147428b80eaa20f158c5644d678dfe359a791c6ad220d183e791861e8a17183c285523b82fe0dda918c4230a85382e705861ea3f34f6c4714623a8e2188a7f9c5a51fe546de20b8544a3231ab48c848898ac622228dad19b0a254686423879c9c1722ac705492d925a1c9a4c7c2bb131d3ba63858ee8a32f1c0472651918e4224b683c892ca30321e4471517d9fee2052100c20101d545b627b85c0a2d31ebc44b85ac90571ab4175882b125940ee45688a7108a23341e1903b0dad45963b38d7920fa17028abc0b5038145261a690e8a27722a49c2512f8bfa236a88fc59d1ef9444e2ff8692a21708f48854eeb8e7a3baa888c4c11f0d442e7598e871259441ea38892ca1fb224487988a9061a1bac30f50f9a3f21b6a82ad055078542fe39f873d18c142f6300870f0d6642c61298646a0fb1d9c66d85051af141ce27e85c0a0d313fc75884c89c931454724506582fe4af27dbc17f1f6d418e208845e9d2b1c0474a506185be506a82fc67b19c141762878c6ea0ab1e2442048898e122222646c6051919414635885a51d7541361758c6ea08f14142e0503f826a059281ec7190ebd40ee358838b19b540ae257911ea0534dec36d5017a25e215a7fbc8850b053fd61c58e5691971ac475d48af915e232a7f9c6b10eb93fc616f826a9fdb0be47be46338c0a18ca7f5c605269d3fa69bf87229b6f02d46db4fdd804602d421b8e729fb70be4385831c9faf026404f80cf01ba4ed27eac01912753f467c383749f9f044c88b4fc78e161c245c04fbf94e2))))) (q (q (q (ReplayFast.packedGroup 6 0x4c4635f8eba9f37141427e92e09ee31c6435f866a863b094c18e49e19ee227846974f719ee209e413b8f7a9ee33dc413d8f9a85fb0bf418752ef8b9207ea961c06701f20aec3d75275806a00b4013802107063f42927cea704f6203a91fc52b1311480675d927b19b543ae38485a721d521ee08d81c710f547ce1fa84b5285e10728c3c05f0a793c1e149837906ea1be409b8cfd0d4d37268c38f071b91476e095812f0b29468e04e82db2819461e0cc8dc89b8f06640c88dc699a313bc66851598a965152831c3df0f8140ce077807ea043072407f87b2a0131b2c2828760a00b0b6c14c4f0989ea11726eac5f1022617d26e5cdcb032e06446ea4dcb9b9606647844e219c423692715d2511c53008c0444e1f9c3e064c7144e219c56064c7104dc99ba606446e44fff88ca0fcc10f84ef28ad3c1e0cb8f069feb4f3c0754ea7807e3a9a7e2c03f00f920463f288109f7b09c4136832d22390c467ff83109f6f048c0ab4f25a606052a77ed0bb25dd3ba609181729db7078c1b892c89daf08b4329826c9d9b15f42d7480f901e0bba760c64d0df93a9e13d807a9d4b152c2b4447f88fe115a750c3f909ce112271cc03b00f9389e3858709177937fe17f83609a3f07940c24cf983d2059a671c4e509de37ea3ffcd9d1b2e1ffc6cd430b806a00cc1854ca1838e468c0aa4c919f420c648024c7b90a61e9a519c10f258528b63b685f8942703fc9274a018c0a461a4e2c22d05ae09aa4dfcf7503b606ea4d8c10b0421269e00f8088934313ec206845e933b004400b915093372aa40f98a44933311a493a499389e21af24c4c4c50b3125f62da859492f30b7c138460f92f21b7c30749799e4a1c8a4b6c7031dd1256e2d093ae92a71abc38093b10dbe1b74748494f8b5a05cc3e58894929341d429e49438b3e228a30fc5ff115622f4a37861e927f37fc348493b80c24e1a49bc5a51fea0f12498c57d1e21249e15e8a2c9237076404d811322b10f761ee82088efb069c0ec8185004a4bd2026c3f5009a1df2488c06723b5243604e80990561241632c92aa91ef00f408e819101ee20860b993e100f91dbe63d845f20c600d4196826e8c7b07542a493828bab13b4a1c45a989c2152ca1c455d821e01bc0f592008aa3027416b80ea8803139c1fc8446863f11fc93042ed823a07140b9421d826233f2109c03d23e507d61eb83cf0e95054e0ea923e82a30fcc232841a81c7181c35140e1a8c620f2032c93f01c2252403a807111ee0544493870305f201943b7876719c242842d2876101c60bb4071876f062a00644a4807500e625e42e481530aaa24eca3e8fbc82a70e2c3b7871100ea01cc038806f1de633dc7608c91063e3bec2a68821289e0f9446d86791d9a18f413c899281c7037c06894aa80cb25240fa815300ca252447b895b03ea249c17c81510e220c5407180df01a201d41088351126e3d442a8821303e6170478a891b12da04f47e24065929223dc0fa815312b6249c381815100e601944b683a50b523e9c18c900883eb158c4ad415382a223dc18a807106a63b6a0a8c9530abe23dc3888315136215dc493895b05f2190c472881702a20d4449b8eb302a6252478a813d0c86238c43c88e5110e205c07180df00e601bc72585430a5617044a1873f0b4e41b446d81f52032156c6b08fa909ce18f496d4153885e253c11e892082a3157c4ad8577136223dc388855d00ca10a4486406591ee05440a9876b1292190c47688a111c621e440f88e5110e209c40b892705f2241438880e101c6037c03285c12922250c3b08f5b0e7e1674292906d071624c4a2f85d30baa236c2ad84e708023f6c92d8965043a03fc1618049227924363b58927121a4c44498455d8ed6157c4ad864311c621e4472881711ee249c17c85770e2203849db838b0ec21694488855c925703e403f49118852392a47bc0df01c623dc2e085a50ede25244be8927125638e4488893092fb24ac71c896d924e256c4b6893092f301d40388ea50aaa3d924b2c7091c5d23de4a488f70b4e0064493892b1276250c71c893105f625944b6895b19c2417c33c949a92db158c3848efd1c5d25964a4892b1c7224c447b85a71286249c4888953803251da488c0191276256c3848429121b157c717813d1b9d23de00c894901be0344038806f0ede256c493892b0ac61c2432193cb1c72239447188ed042224dc498881710f222840fa8e2f230a5014294804902861ed43dd914b0f2e01f468f88f719f124261c38e268bb3183498e45a9862a0d4a176c5490a8e171c7504213a066152c81140e18e260384488895a81c30bb4070876f12b5038617680e10e262802070c71305da1c6c869871914661bcc1a789bf1292169c50985a501c2037c03a807300e216a476b8fa1063217641de897912fa084c7a645a980e601c42aa89991d71154603a80712042155476d42eda1a624dc2a8894905da250c2d3893e85db1c144a4890d0e42239441385510b4a1bcc2ca816b05da07cc48489530b520e34a474953a1a6154437985a505da25240f98909062a1c7c07080df06a2246c4bc83bd12620e342ec49098e3624aa176c6f30aa216944a4890d0e0a1c8447287d7104e242486982ec8b5325b44bc89c485db2524382872111de21141e482eb05da16a44c442ed8e4223bc42283c905da0bac1e282bf03ae) (q (ReplayFast.packedGroup 6 0x540442e9167225a216412c81d503a20c546c892d71b255406a9c8daea92354bc0368d9d020209ec01f807f0f2244fca488d99057a085ca8c82591b620c5428284ff1b5a369c9cd94dd83aa0744a6e8d90a92354bc6ce810104f600fc03f879110aa1374aa886392aa636c428284ff1b5a369c04b84010aaa3644a488cf3066e364c6d081cf2a01554e3688d9caaa347746d384ff2a6d553e0859377195a54bc13d803f2a6155361e88d9eaa9705a46c8554989ca36c23f4c7e90042551c04447e981ae1fa4aa3c4911b5d1fa601a90ca8abb432c06b8088848313b42ae8dac844754f46cc82bd021601b421f90991b56368c1f98d9f241242a40468d970072128c10b82751b52138408085a90446215c42e8d9322d61fa48968259062a0c646d0824107a64d1c6cd553daa6a36c416f865304da008485455358d6254f46c895352a8e3672a9ad2cf1b4613bca9a843f1b5650e442e912d2422365caa482d12a8155266cc82cb0c82085c1308d9f06320f7c9448da0aa8f042c04684a32a7554f6085953d2a8b36a4aa1c4a3011954f66d8810b03b654dc6ce90a9003a54f40749541a33a54fe1ef8d9eaa7b01bc8f591ef1b32338c6cd55378da236c2a9ad5370a961554a9a8dab1b5a051427b8d9d2a771b446d45539880210fc6d5854b2a6d54cea9995352a6f4adc6c855358a9615546d58dad214a17846e790acaa67039c2828dad0a8e15546d58d91094a058c043c01f010d54c607d807eaa5f11ac2348463195a36ac8528da2aa5b0cac6cf552b89fa162aa94c9c52a4f0c946cf552587f20fd46d28da32a471214a795039812a40e2a90cd9b268e364a8b0c0610386072c0e481c7038a36b46d08d911b2613dc2ee8071013604c42e093490eb2163419990bb22c1547e04a80971b36369c2799364aa3b45746d7551b84ea09e46d78d97195a1b448ae8da8aa33040416582792a2f11ac668551584ea23222aec4e709c2369c6d4809f0ab9544e2658da2aa23163c86f51338006003c899550f8ca236baa86d0b91b4d479e8f38d90aa170e0c0e05509a75a366aa6ed3491b254586204803699d3070c0b34ce39b5e53c423092cf1b4612442518da519c619041f99161259e368c0868095059601ac32088fd09de0fcc18a91211b2a367c6748da1011a1184251844929ba36a2a83c64107e613bc2274241843209048d493c993f6523a327c64f2791412e24184769c3b0e2405681c09adf38746b7846b2095387623184671b0537266e48e1caa0b03dc0fb550387023372a80c2bf1221518628194610cca00d422f54ff838e152c0ad54eb812a53aa9d9c0ef276553f643888670969509618a88fca5cf140c22f4f81a75a4ea415a45278b42149a762d15328b637a600a84469bbf3e047d582771ac5337686b81e306e9255e66e8ed112ae377c13c8de89bbf3b146ef4ed1a84a3482728ca3313c1391e5308a5903e628e266ece5119ba09e47234de99bd24b9c7684ec5a5ce3b12a7dc137030953e6087941ca9ef11ac2318d72a9eb0434a79c055011153c6086808ca1ef1c9487b90709323265c9348990940b4f4c502856f13d553be21993fa945315bc51454ed8b4e471aa75c2c5229d4e5e1bf93969d1b1c0474654e9805e117aa14c09f013a50a2334c6f50df219a2a73c23905613a8e2d08ea2a9cb43bc1084fd781ba03649e985710b813ce62d0874103e63ce2710cfd708564fea6e6cdcd1c4127d62d089f4a9c7027404d83b31ddd53860c981f8a9bf459c22454dd90be4082a6dc09d0136536a41bc09d013620daa6dc37f06f147de47d91f71a45536638c860d28c5535e17a82b0a9ab15cc99c54d1886611e2885c6ad22153c3638c8f0c9b874fd477688ad0dc6370aa67c7091dfd347e01985310b32347c2c94eff9dfe4fd2607c745285d08061c4820096332c645fa85a1162d2c662cf859d16312c8e59185a10b3e303aa65c38129960a3c7e854cb806e060c7d954c38846130426c5269813a027c9344e8b8c1609148c74e7ba62a10cc05c931928ba3a2c2f494c31ce639ec9f554c586e61bf2a61c433263202e41c0931b02fe06f40ef90d322e1530639e86ab1e0552fe2d088a2a97712bc93854b58b4a4c9283cd079270952c62c790ac82b3046c0ac4221842e0884186425d842e09dc12e4e1b8e16386aa57c6eb061952b642a887c8403511410054a78d5e183aa52cdb515b9528e8fd8400a93b0a4c9a1549b90aa212aa4cc1d32705525e07d92d89dd71ab4775530f8e164c3aa48c169006209ca0a8c04b02a151f638e8348a8bf183435150b18e1e42c2a05cfab1dbe0c648064fe98c021acc7f452598c1a1afc3514db59b6a2b6ca058ae10ece298453b823d0e96496456f94cd115a207456d8a6114ee08f48c2838115394966a058ae10ece1d2c6da8adb14c229dc11e860d0d7e1a8c66d828107160d9c54e82fb24b1162e209858b0991502e53b8db515b6502ca2f860e9cef04f473b534f86820d140f3934f02c539de412855f1ced1cce2cc87330b25513e88e944ea8ef0a3c86b546f8d621b52a31c6bf0cd1517e11e8a60a89f0b74198826aa85f08f4307540b9b6a1abc56d4db59b6a18149ffc4330c5d4f3e35f8c80a763042c1054c8d8ece336c6468eba9b6b19d457086050cee3e3c39388e5102e29dc8c784330aee36d29d7c5052815) (ReplayFast.packedGroup 6 0x1dbe072826b0042034c8538078866b0cd431c8daf0ca619646d88da50b53034c84c8da3062a088c6ca954509de0fcc07f84632b5211246d0885b03c607ac863936102a636b219ac0d301ca3b8413640df8446365425290992696128c6d58da31b4a36a4a7f90c90b5101e60e180e5195a01e49d193ad04e2365cadd8d9b062a09ecab08db1012a0b1c6ce8d911b3e570c19292af0ede36a46ca958301f607649b0914e80f336bc65680670386039431c86530cb2195c6d88da509de01e46c881e703c2076c6d08d931b2a0b3404980f725b61eac6d1916b01be09ac4e282150506366a06fc0df01b2099cab0833502be4d546cb40799b5e194c6d886591b4a13bc65695c500f236b40f581df2a51571665680d301ca09ac1128d9704f6367417a95c3995a367c13d8d9d07be0f44a94c76f1b2901e66d285551b6218e40e1831502b61f1c42f95b3089e01e40088015229e0b3416395291b41570607295bfaaf609b2225c44b1b4556f665681c3044a365c01f95bb2b7a36840ee81e703c607ac6ca8d9126c236b407b854900f644d40ab55bd995a0894add822d1b3608bc1c595bd1b2a07646c9935b86fa4d6aadeccad044a56ec6cb803f01ee01ec3cc88132b5f487cad755bb9b2e09ecad7cdaf2b5e3672704c5471c121752adcc40f0a8554ce1959532ab6f13bc27284eb1b4a36a46d395b5890e42e28e2d1c51b3956ce2aa844cab63127c8ec50dd862a27146cd82c7012a039413582251b2e008413880d3214e32b486e8daf09de19646d2476f9b5e32b407b8da103860394033876f062a322c13589c504e2365c118822f1b3618e432c86570ca61bf46d28db109de559c96d87951b463f1423685351b551dbe6d78cad01ee368407395a51b2e09ec6ce8d9f2b5e36c4ad48da50cb21dbaad7c0d301ca194c17a93ad2b5b0e1415a55a983860b3427795a90aaa36b40f28d9326c256ae049914eab53516c6d980952b4f00446cd844f0c724eb2ad2cdaf195a03dc0728225284e4e8c6d286390ca636c427792db26b2368aad1d1411b2556867538d96ab3f271404a8d9a8f5b048c04981c301ca1eb2accc31504d5053e1168d9b012a08946cb8d912b320b742aa8dad03d6085431c959b1b6213bcacf95a11b4e053c6d49377022a36546ce827b21b9568606b822d045e1844786858b8d46162aacfcd971b2215546d68215005a009c01080eb09ee13f46d48da7029e56768538cac829f0fe4036803f23ba1e0442b814f0eed566eabd803525ce56246d25599845a366c1128d97006a00b401382c71b62565493c8dad0aaa3694acbc66525cd56561638db105763674abd957e82d3079c0b45529aa52366aa9ec2bf059a36746d8811509f247aaa9ac9c51b3554ce135803102c9544e16893a904e255846cb543982224632890c4df07ea12d267dc00d02a9088e6d795951b4a54d46d88cfb087e36ac11184ed09c236b46d484a3213d088e08590991b4654f46cc95351b623b5ca999439044621746c8912d22420c5490495131b2d56562488d42aa27085c12c827519f7367c67d8d9ca74b18e4aca8da905ae366c1688d9d05be36c403482b9274a559c44c91670d7a1a346d78da70cb2369422783f32a2556561688d9d05be54daac9c1d300d20c64a34885922ee45ec0098260a8d300340079468ab230ae416882d31b32368410f8319282b09843e19414ab1f0f0443287df0f621fc418a832b25c648b46c883591b26453ca8281192ad556360e381c92b17364419bc3371b4156262aa95878eb636b29a2c1332689561610c82c304ee096aabfc1151b52560c076810d195a04546d481111b2a55fc6cc80d52b0e3694ac2826cab0f04446ca810d195a071c04a8067022a36a4076846b11d215547e28dad0f221e544329567058e555c6d05585806a035c22f558389be1384ac0cda713423692abfc095038e0b0c13b90dd2082138c2728da12aae36b2abec5552a9541bea93906f2af7194c6d755799b5255de2448daeaaeb1a2414c534b892219649a58458aae701bc08680eaaae30a6c6cd556f88d611b46d485dd1b5555b61ac956b831e0612ab4c1c9057e2192ab3c095058a21628f8c2bd058636748f88d9aaacb4ddc27084df09ca36946d3950f9b62543c4d05563881a4222ab0c2771b3e0cac6cc535588124d52aafc0731d4e01ec6cb8039044a010401b84091b4555760e9955b9b3e0cac6c84ee18042429a766c05501fe01b426f80971dc2367476b8ecd10b207240e58da11b5a556636895578eb636c289bd13703f93b867708dad259e368c08680ff09be05148538dab003e266443991670b5255568de8d909dc303fc26f85c90a2621cc8b384010a8e05146d54ecd89be459c20080ff00da025c76b8ee11b5a072c2e485550f5e364444b8cf31d9a364a770cee1038e0714aa8cd912a7333cc6c94ee19dae01b404b84df01fe1eac433886510de3b8407f84df133236aaa80c49d28013b8626f8097094a438c6cb8ee11b4a54042e19257011a368c06980d7257e11f2770d26b0c721964770550189be21bc92b8da308c6144a76bc2b905760af41608d9b1b323b5c6d8405588c6368c02a846101154b5e13a8217057a1384036810101ae141427f8dad1b4e025c96b8d9503961724432886f1b5e540423190991b4554062708512a5af025c270806d2a5e))) (q (ReplayFast.packedGroup 6 0x1eb63208251a75a36620add45b088d0496087808c81bf44b450d407981be32b403c846102b6369407380d30249037e03c80df1b52056c6d280e708ea11c49ad8daa80f3037c6d485a902b6369403c8d9904a2139427184df1b6236b46d381e903d607942068d911b42364c18c87ad195a45048638daf0f2e412c650d2d91b451eb606f8da904a2137c6d3815b1b4a1eb46d58a25891e42e23d6c0791b32037c6d4825109c636b40f58da103d2364418c81df1b2a07949b085a90ba24a1c650425181be36a40e187ad1b2a09446d081e703c607ac6c893611b5a17245128dab0a92351c0ab4a25944a418a128c0df1b5216a41288a25195a47143d68d9500f2366403581c305921ebc3f291e51b2207a46d685c903fa4a1e06980e5077e0f0417a8d9ca3cb01e46cc806b01be36a42d491c503860b2442c917b06320984009914ea38b037c6d485a902b6369403c8d9901ce025c04980c31b4e364c20681e103c607946c88da11b5a564c2a490cb091e36aa512c0df1b5216a403c8d99238a024c001800d1b2607840f18d911b4228948f251c59b5e1eb46ca80df1b5216a40ad8da500f2366407391c51b6219449558da3250e0b246d081eb1b5a4b642e49266a50f039c0ad8da5238a36c432892ab1b46037c6d485a900f2366403581c3249b21643ca92d8a38b037c6d485a902b6369403c8d9900d6070c07382cb10b21e5496c8da31a67101492647ad81be36a42d480791b32070c0ed81d903ba47146c845a981f603fc3d6425784463652128c63902b636941288cad2a8e056c6d280e708b9094669980791b320b2412b82511b42511c2d44d338c72056c6d280e71a66368c8d7d2ab1b5d34ce06f8da900f2366403581c300824b64943879104a6452c4328093001a364c0aa81e11b21100e2468dae82b7037c6d480791b3201ac0e184e1080636440f381e103d2076c6d08d931b5a365416480930b9203fc432886f02b632b4235851282b734cc0ad4e6b88c649ca699c0df1b5213842018d9103c2364c04981c300f2366403581db1b2a03fc0f38da105921ebc44b81e91b5a46bc6d585471a65100e06f8da909c201e46cc81c31cd6365407f84030aaa36b40f581e5238b36846c9936105920c64ad55063a0c632b28d7c4a51b5d100e06f8da91cd6365427080ff11d232b42018dab20c7034ca248dae9cd7037c6d484e100f2366411181d903be07746568d931b5a368407d855511fd100e06f8da909c201e46cc854b0806365411181d903ba32b46c98da101f623fa201c54b01be36a423485d10806351e3e388830ad1037e06f8dae880701e46cc94ff080647121e3c4a301ce034c07283c6937313b46a38da481bf037c65684a302b7034c04640df80f2366403581c31b5e037c6d081dd03ce078c0f58d951b22364c9b08dad01ee024c0ad89b91b4a351c6cf83e508ae36746d182bd04f201048a34d4789e213a46d88d471b4d26e606f8da103c6364c04981dd1b2a03dc0f58dad03ce36449b080791b32070c276855509624cd49b490c71b3a0b0c3cb8d9b23921ede14d8d9682b7118424a84891b4636940208a250961037e6d780791b32070c07380d301ca0b2406f8d9103c207a40ed8d931b5a365404980f702b636744dc8e6b0fbe1eda735c0791b3201ac0e1939b10ca369c27884ed1b6236942448d47881a11da4dcc3bf255d056e06f8d9103b6365407b81e91b5a36bc03c8d990386039c06982790782056c3dbc1fd0b86171c290849f1b55056e06f8d9103b6365407b81e11b26024c0f48dad00f23664164806b03861f7c3f288651a8e13b431c90631b49037e03c8d990632070c07380d301ca1edc8d780df02b6364c6ca81e51c6636b46ce85490aaa367c7358dab1b4a121c4dc47b780f2366418c82c9038603943e287f1225a1edc13c8d9d255e0efc1cd47b780f2366418c81c320821edc89480f92a67365c6cd952985363672a23d13501054d6e9798da2a50f01e46cc806b0386451c0498d9303c2078c943534b846a0a62943d1e71b41471618c8da0a1bb0a642648359250d418e27489a11b4d1fa607e80f90f5b36541118cac8807070c0f381e303d636449b084031b591dbe07c8ea681bf076c0ec80de8b53079c0f180dfab46364203cc07901ca54cc6cf407980f236448318db101be32b43b790dd0f59037e06f8dae866b549c6d040df866a0c548318db11b22034c07287e91b4a16a431c826d004200d406f80888fd303943f48ee18cb209b23b7cd9100f2070c0728cad0f5a03dc7708dab0ede056c8638797010601ec236803f1b5e3694a138d96a0c757040698021214e418c6c88ee12b7a36aa831c225045a034c6ca8d9f20c60ac23d6cd9503ba36840ef8dad03b2364c072934b04d6570418a8db1228213c416687c50f5a1fc407c91c4a69736540ee8da103b2364c03c822f045a4d6c6cd4ee1995a01e407b8ee11b6257041128d97007e01ec3c887992296204c9a595af1b414d2e0e181e32b364d840ab4ee1995a56dc770803f2b4a365a770c07921ba03dc0e18ee100f600349d54ee180ce01e40e180f721ba47548a38d93059a078c6d0476f995a01e40728dab0a92152c6d68da503ca077ca308d931b2a36bc6d880f7284e43748ea803f1b2d04960928088866b034c072944680f3034c0728079288e556c3b7833500f1) (q (ReplayFast.packedGroup 6 0x33e46d687f3071600c46d49203021e36746568279118636942738da7285618e47f78d9b0d3a199aa15c6cb23e31a643aa86fc99f3138c2768da51187196cabc942a90d70094015807901da16a407584f91b5107c60988d93039e0e2c1798d990266030c08c8025005600c403c8db119f203b42d480eb1b5213d427b84f31b4a36b46d386410afa07c4461886b13262404867c6890cce366a0f8c5a91b5213dc6d684f31b4e15f405f9143112e05cc2d7818f0b8607c48678d9499f336c48f881311b26024c06181cf05e63664035952d0f6621b43d88899225a00cc67c8dad2b0219046d28daf1342116cabd8da7090636a42be847d1b4556061c582f31b3204cc09880c3006201e44c986890cce366c94d8a1a99f354b4019926d1b4a33e41798d990c8201ac0988d930126030c0e787b1225a0c5450d8261229a366c10b951b2aeb54a46cb552d89de13acac051f18e3236c40988d93039e0e2c1798d9900d6024c09a81330186046401980310dfa18343338d9b043e0d748f882890d1a369ca3a87af228605d42bc90b70ec951d60198025005601e427284ef1b5236947249250a3e3024c0618119100a45ac8a187ab02ea13bc27585791b4a437c6d34667a87a0a62179d52d05e5197e32f86670df9472625c83592ae9198e03c816686cf00c413643358066565a179c03104d5030e06182b9006209ac06182f31b620b3419a405588d6015465642f381860ae401895be84af197433140c3817a0ae408c8033003e009401580791b320b2c16482bd058636c46d08d9d1b36030cab98cad04ae0d647c3837106ce364c17989731b2e1d6c3658dad0fa614cc2648da723924f8469147d38c9e36ba179cd99059236841658db12b0e36641618d9b059636c434e8da70d120b246d0825706e2364c1ac80cb023215f469187d310da12da12bcd99057a367403c802b0572030cab98cad059236840128d0d1b2a03ac8f88da90586366c1658db1019602f4019803105320bcc1de83050eb6568435f8dad026a4b9c6c894751b49030e6cc82cb1b6213fc6d385031b4a0fe42828dad004a47c46d482c31b360af46ce82c91b42032c06380c501860ae408c80310d860a6414d835906e2365c6c982170afa348c3e687d30ef2226c01f85af195a172412b51f1859636c403c84f923e156863ab869b0df9566e0eb8ce9064e3682aa8c1d503a25542ac1c0670b8a138c2d4886510de4332abfc1631b2153f62728da726f61a341fa94fc9aa700d422f89a125ce116c26e85011b4e36c46d68d531b3208b46cd868d1b5e123424884831b5632b46d185c507ea53f48664d538a0236b426e8daf08c2123424884831b5632b46d185c507ea01048668d5310e209dc4338d97096a089c3468d9aaaf7122492855618cfe36baa0ac2cb0aaa1904a0a554589ca13bc2758da91b4a369c04f88f0aa830b5407582f50a0a4f2aa9fcd95038e0c5407680cf1b3a0b7c03c8077022e367c1928da12a7a0f041cd8daf1066194c3ca93a32b4146ce0e38119000a4d84ab591b2aa13074c3ca80690b52559c6cd8791001a21941648d992af64eb2a30c1d300d216a4a8995390f221e5442a914b02aa003400a950f1b6251846d284e111ba559c31c9508aa7316a496c8da3081201f4230846b1b4a36bc32c845aaa27074c03485a900060024002803f02aa365c3e391552752217c31c88dd1b4a19946d8950f89ca0b3442c54ff80d6366c04a879110ca537e6d0945b83a636440e79538a89301e40b1492b84f224aa3d6c6390f5949362e481cb1b4a13846d784a51c1236aa1f1cda31b4a0fcc270806d013e11842d4807909fa49346d894491b2a0f8c037810d2ae647ac8f782d31b32366c6d086410392537cab343e3813e13f49268db11b4a368c2838079195a12a4a2d86390c8236649d482d123d60f346cb8063275a31fc1368d9b006255fc2c583e31b21516e27085a925b5512628380790446044425385e12a7e0842926cda51b460b5492695411b29493603c84fd05aa55cc65684e10b52493431c92daa49b138403685a914421d6c6cd8da1012a0724162924ca88f16a4a238da5133313844cc432f860a04d419754478da2543aa12c65113414dee2d48da709be144a479c50300f20b54ab9801d11e636ba9adc4a3022a02328c1c2d523054a2613a951d1b2d469e1f984ef08ca18e4224885f0f3601049078d95234e36647ff951b1b39469e02083f309de119431c844910be1e6c8d38d9d01f201f28d3c4650082483c8d38d94a41f03dc03e4fff844632b408a80791b323ffc13b8d9f1b2e0f7c84bc2a7241d3ffe6cc86391b3e425c1678d9b11923ffc34692879b4647962658da68ef71dec0eb81cb1b423654aa692888ef711ac2d484ef00da0b1c04a87af10ca1ecc863879110be47943bd86411b324ea463f8d97062a00fc03f95131b2215546f481528ef7025416384ef23ca01b42d487b1225a1ecc42f846b00f21decad98d912a263664a128166a3cb01b42d487b310be11ac03c86390ef656cc6c8816302ce0c1409a95611fd631f46cb51c58d1a1af2831c2c726f51fae31c87eb1b320b4417a83851f011fae31c84e10b5201b403c86411b62141416a86cb0eb61a246d08cfb23de03ac6cd809b043e1fac6c94cfb859201c46c881d3063251941df839b106620d48aa8cfb0f5d) (ReplayFast.packedGroup 6 0xb546ce87e905e603a404980c3023200cc3f7917b22d61f2c42c828902ea139c3448b768fa71f3c6d8813502661f4a3e7c2f303e204c46c98093026a04cc06187cf1b3a0b3c1688d9b1b32348c7608ce3195a367c6d78fff218636927ffcd9900d601e427787ab0b5203dc6d48d9507be3ffc8b88daa9d8307c43e78d9d05a236640988d9305a636841678d9b06ba04cc1be8ec11b4a19045504ec183e203a4019845e9a4704c46c981f10f9e36741698da1059e366c1ae82d11b32087c17980e901860464019916b0f960a240ba86890d1a2dde2bc84c91b4d1f3e3e78d991b3e0cac3314b758cae3b023e7d51b0f9d230e3f4864107f6365c368951d1b511fce041846121951f3e01987cf09ca13bc6d48da52af636ba3e7c7e9003e1f3c65686d11b5e428c6d447cf85e604c46c98093018607c4074803300f21f3c6d28641253645323e7c45f219618e423087a885e707c407480d50262364c09a8133018600cc012802b017607440e281cf1b5a36546d092790446343416e8db1195a36746cc827916ea3694668951908c255bc2908da883e300ac01280790f9e03ac0f88d9526ee230c6d894392aa507c64618db128ea04c46c981c503e22ddc6d388c31b621fcc015802500f21f3c07580ed05e6366403580930186046401980310f5e1ec48a1889920721af46cd868921b907c60f88da516ee1cb66d38639134107c64618db10fe600ac01280790f9e03ac07681f11b420bcc6cc81311b26030c32084ef0e592dde4618db10fe600ac01280790f9e03ac07681f11b420bcc6cc81311b26030c2758b771b4a1904396cd231b2a07143964d2381da088c9bb952f19a232b25bbc7cf026a04cc0198b7588be1c6437e864b1b5d1cb6049914d062a1cb2461c7f30056009403c87cf01d603b40f88da105e6366403581311b26024c09a81330186046401980310eae1d6c37e8dad03a2240c6d384e90afa1ebc3d9914310da348c1ac88c30532366c81c86390d95230e344860d2a591fce015802500f21f3c07580ed03e236841798d9900d604c46c98093026a04cc06180331b5e1fcc6d290c508c2120c2448491091a368c6d48cad1b56010413c8d9d1a1a36540e2920f2b061e446d688650eb655223f9c02b004a01e43e780eb01da07c46d082f31b3201ac0988d930126030c08c80330fe636c4320951b09de3674ab98d0d022a32b46ca8da9038a367c3d787b10f024a448a188991b4e0d640ba85790d7a1a2426447f3806604c409981350f9e00ac012807901d60bcc6cc8daf0c9e230c07681f11b4201ac6c9809301861d5c37e875b1b5a07443d9886d0fe6369c481c69907b11fce1fc93728f9f07c46d082f31b3201ac0988d93012604cc06184dd16ea47243f987cf1b4a565ca8d8d9d1b3e435c94847cf8fe60bcc6cc8b752392366c10f84dd01ae07c46d0806b0262364c04980c30232140427d85031b5a369c6d881d10afa1a343d987cf10da0d644819525195a09e46cf92911b391fce1798d9916ea47246cd81311b2604d48678da50a0213ec2818dad0b36369c6d881d10afa1a343f98b76a19f50ac6d482f31b322dd48e48d9b09ba01ac0988d930126030c86795979b62141427f8dad1b4e07442be958187f21ecc43684b2a19f087c26e81311b26030c00f801b0c821fdc81c885f03a2433c6d683f909fa369aa15cb752392366c26e80d703e236841798d990262364c061802b09ea48a427b8da51b6236b432081d120712dd60f88da105e636640988d93026a01e42d4886b1b5236c427a84f709e636946d6859b1b4e19042be942b16ea32b407c80f71b3a36541ea91711b56151c7ff8c4896eb364c2d48da909e6369c27b8dad0afa13d46d882231b2a03f46ce8b7526b619b25bacd990b5236a427a8da50c822dd2a15d51b1b3a4b461f28d9ea39307c46d091c91b3e0c9c67451c989ba035c0f88da105e6366403581311b26024c061801f0f5e1ec442c87b3228644b48b3886d0d3636c48e484fb09e636946d48641219e005c00d951b1b3a553417a50cf89ba035c22488dd219d47260988d930126030c26e82f31b3201ac3d791430f6621b434d8db110b2459c06b8119003e00c46d387f305320d646918dad0a0213dc6d28da90c820fe48ee8449219f32b423080888fe7369c26e8093018601ac3d9886d0d121fcc2be8dad0a0236941fc84b48fe7137425b469b89ba046401885030a0a13fc6d28dad1b4e15f469183f9239107c61798d9900d604c46c980930266030c08c80310716073c0f8886b0fe6450c34d84dd0a06141427f87b31b4a36b46d3886d0afa348c1fc835d219e12e234dc1f1026a04cc3e9803303e250ac43581311b26024c06181cf05e636640358133026a230c3d88807071600c434d86671b360a0e10f82828d3701ac34487550dfa1a6c968542b83e221ac0988d930126030c0e782f31b3201ac0198133026a230c3d9886d0fe6450c1c58119006236b4a158da70afa348c1ae8d9b0cce1a24a96c4b907f233e2a15cd9307b201ac344869d25a34b446cd48c3918636b42768cf9a5ce3692461d2e71b4a50ac2738da68fe707c443581311b26073c1798d9900d6024c09a813301861ebc3f984e109be36946d3865b13411fce0198133026a07c40988d93039e024c06182f31b3201ac43587af0056009403c84dd01d6)))) (q (q (ReplayFast.packedGroup 6 0x1e40b88da105061374270824101d64ddc65688e11b290a0e6ce81711b421fa400d8db103e236440e6809304ba369406181192b1245da0b8c1750fd2006c6d882f31b3207c46c881cd012609746d28069018600c403c82830f561ec447f855d02e21f2c43387f10aaa152c6cd83591b5a36ac34d82990d121a746d383f9097215e42e085e107360f046ca428384ba36940f88d91004a00ac03c84dd09c203ac6d4810f26ee32b47198d9482eb1fa400d8db105e636640f88d91039a09746d28119006603a417082db1b42366c18c835d050615740ba84e70af2369c36284c880370bcc6cc81f11b220734049825d1b4a030c32084ef00360e5c6ce87e911860f2c656831919c636821cbc01b01d209746d282f31b3219040f88d91039a046403c82cf05a6366c6d0821f2b220d7418c94150a9623f41e58dad1b561fbc2d487cb1b52276c0ba401b84ba36941798d990c8207c46c88119004a00ac03c8397003603b42d487e906ce03ac6d48d9d063213dc2798da11b3e36b46d383d1246a47da00dc25d1b4a13bc1798d9903e236440e6809300d2030c3d8912d0d7a3674a8d88c3003632b400391468d7b07c46c882f31b320f2c6cf83191b4209746d284ef039a030c04980690f66217c3d888990f561f2c1cb8641023200cc03c83d1077a0d6435e81750d1215e44da8cad05ea4abc06b8da9099247746d343cb84ba369427781f11b22073406180930232453a1cbc25d1b4a13bc1798d990c8207c46c881cd0126030c08c8315229e0d9e12e8da503e2364408c8025005601e407685a901d636a427b84f31b5a34c46d342f380620e5c17987e907963672179c3970f5200c41b382d705ba0b446cd8da11b3a0bcc2ae4367872e0d9a3f9c4f70bba17023d4c25d1b4a07c46c88025005600c403c84dd09de13b42708db11b5a36a416f940d240609cc075810f2a7e32b21cbc031072e0b74201d52704d50e5e0f8816b27e600c46d783970b521fa46d48d9d232a0b449ad92af060a0d0c65683df01ee36521cbcdaf0c9a00cc00f8025005600c41cb8d9d1a9646521cbc1f11b2218e46d08daf0ca636c4326840300d209746d284ef039a030c04987b1113215746cd817106b2360434486bc82e309746d281f11b22024c0e68119018645dc2a58dab0aaa36b403487b10fe21eac3e592df072e05c46ca83bf031e48522aec25d1b4a07c46c88093039a046406191770a9636ac2aa8dad00d21ec43f887ab0f9649fc1ae922d031e4b7c1df92151b29100e12e8da51b6213bc0f88d91039a024c03480c3023200cc01883150fa236743f4826b138a1eac3d880e91b361f2c44c835d02ea15e435184c9238a369a19ac4f51b5109762ae8cad080618e412e831503e236440618033004a00ac6508d99063236846cf8335017607540e381cd1b5a36546c9850107a64d1c6868d9b1b3a087c13c825b227e1e443f9433583e2364412e8ca11b32367c18c8da10aba32b419a84030c720c540618033003e0094015807919c61ea46ce83d1077a1c647c38d2304ee36bc6cb864b0dfa04e41c089729a4700ac0f88d9104ba0c646d080c3080618e419a855d195a338c18a80791b3e1ea46ce83d111e236a42d490391b364d1c6c9809322a2085c3db47a98aba32b419a84030c72030c01987e904f2348c28190cb08c244cc3d44d239b5e36c401986d12af636a2671c2d305b236746cd87e904f240e2650c4030cb236ba2aed5470066007c2ae47d381ae432a19ac25d03e236443e98da909ca138c6d88dad066a3664495c31911e71d6c6d047d38066137467146659b424d946cd445383e23644012802b00f2114a201c0330806117a229d27b022a36848f583191b31100e0f88d910186046426e850109f613d46d68da71b52075404b85a922a613d46d485a903e2364403484dd0a0236b40ea80c309f6369c04b88650f2200cc2a4845b1b5612042478da325b232b212ec1f11b22030c08c80330cca137428084fb09ea36b46d38da903aa025c2d491770a9236ac12e840308b5097633285011b5a07c46c884dd03aa13d46d485a9018613ec6d3809700d21ec489680d7003e18e42298089195a36bc32c8d991436097c12e8d9b04f255d2332c03321961f4c863879711e632b44958d990cca3674abb8da90fd24b646d187cf920a36ba19ac4e5066a36c2332c03100f21f3c1688664925723cc65687d3218e1e5c3e2912d08c2030c4958ca11b3a02fc3e748f38fa61f1c43b84610446122c2478d951b5236ac2e8937b288e36743e788f32a9132866d78489090632846d44cf999f201fa495c279125633e600382588fa707c46c887d3019207346c98137027255e43e78d9d0066117c32d95368fa707c46c8811902a91f3e0f88d9100d2030c01987d305a20b4c1678d991b42366c0e980950f9e21642d48da919c755dc86547c38f86286a3e9c1f11b22030c08c8033004a00ac03c80eb2ae603b40888cad1b2a071c0aa914f218e024c00187971b2601f409b813908c243146d74665aa8a36c4332826c8fa30b4401895988f9f45ec9198a1a8cc745dc179c31504dd0a0e3e88807050507c601987cf1b621f4c67c81f10f9e36c416f8d9905e60b6c6cd801f01aa0b546ce8b7722520c543314b7784f25672179c1f10f9e36c416f8d9900d604c46c982e11b420b6c6cd835d043e) (q (ReplayFast.packedGroup 6 0x36a46ce845305aa0b3c0ae8db11b361f1432080de82eb005c1798d9903e23644061811905c20b6c6d08d9b03a60c648fe401785e636640a98dad04ba36940f88d9100f2152c6d580170b521fa41208da91b3a03a42ee845305aa0b3c2e08db11b36190450d94850795005e12e8da503e236442a58dab05e636640a98dad0036364c012802b002e071c0e98d951b42088c2f0875b195a36c40ba92eb1b5254646ce938f07aa508a0bac5e101aa03a485683ad02fa35c200bc2f31b3209746d2825f1b42005c16982d905c236746cd8db1012a087c320951b2881005e00b828306ce36c200bc1f11b220bcc6cc80171b3e0c5412f8da104ba36942a58dab02a636b400d8d9300d2030c03c87ab22d615742d9824d02ea36741e89347077a366c1ac91a882eb0fec13c81751b2d16ce1798d990036364c0f88d9100d2030c81c91511b36085c9a38d9705360efc4058d9c8abb1904aab401784be36840a98dad002e555a12fc1f11b220bcc6cc80c302320c6412f80171b620a0c8a7401784be0bcc6cc81531b5a006c6c9825d1b4a07c46c8806901860094320836710b245348b3917b2a3609846ce8017042e482c2248d971b5211ac9088cac86cf09746d282f31b32190435881531b5a006c6c98033012a025c1b18d9b1b4e13f42c784c90d3e38c212fc2f31b32054c6d6801b1b2609746d2803301d2097c04a80971b36369c16d858f099236c434f86411c620d8a12fc3671b3a03541798d9903e2364403480c3003e21648bd825f1b620b6c6cd8b772251097e12e8da501861904a8d825e86cf0bcc6cc825d1b4a07c46c8806901860b541678db11b36190404a912b14350bce0a98dad04ba36940f88d9100d2030c03c82f301d20b5c16e82d105be366c6d08d9d1b6202540e987e90f6621b41e5855d1b2a0d9c2a585c10bc236aa1b3c36703e2364417982d11b3a1fa416e8da103a64e922aec2f302a636b416b8d9b05be36c404a80c305a236743f481f11b2201a416e8da103a61ecc43683cb10ca1f7c07480790ab90d9e0a98dad05e60b5c6cd82df1b62025406182d11b3a1fa40f88d9100d20b746d081d30f6621b41e588650fbe03a403c83671b2a15761e081d30b82170c0fe43cb8036364c12e8da50af2163c4808da686cf0bcc16b8d9b012a030c1688d9d0fd207c46c8806905ba36840e987b310da0b7c6d880e902a636b400d8d9304ba36941b3854b1b56178413990ad1b4e15e4480436785e60b446ce87e903e2364416e8da103a60b5c6cd80950186046401886628673074c47942f38036364c09c8033003e0094015803104d609b47d7864d1b5d09ce27e94b084830094015807901da16a407584f71b51054e01882411b320bcc16e95990482366417982dd03e236440ea825d1b4a155400d8d93027204dc06181190062054c3e3885f06ce45dc04a80970022366c6d3844f06e218e46c082730d3e0ce437e436780620d9a179c2411b3200c46d082f307961fa46ce82d106cf0d9c31c826c879736841e5825d1b4a04640f88d9105e6054c3e3885f22aa09046cc81d50aaa006c6c9813700d2030c01891772ace00446cd844f05ae18e4139871b06850f2e12e8da5023207c46c882f302a61f1c42f9155048236640ea855500d2030c1e591772ace569a1e5c01b1b2604e43f48d9d05a23ef431c836685e709046cc87d11b3a1fa418a81f11b22075412e8da50aaa00c413793a504d509060f88d9104820c642ae8da084830bcc6ce825d1b4a09046d88641079607c46c881d50aaa030c08c836728d245da2aec2f31b3a09042d283151b3e0f4475d8354879709746d281f11b22046416782d31b36368418c87c302a50e5eac98da11b3e0f448ce424185e6367416a82410507006c6c980330062025404b8d9b0506369a120c2f31b3a0b54435824085e707c46c881d504ba36942aa80c302321fa41798cad044636541e58db122a600c404a80971b36369c1cb83fd8d3a40121e5c7e903e236440ea825d1b4a1554061839b8c82546c0b843978036364c12e8da503e2364408c835906e2368418c815324264b8a179c7e903e236440ea825d1b4a155400d8d93018600cc018827902e219046d88241012a025c6cd8da705b60a0e27f869d0532060c264424183e2364406181d504ba36942aa811922a505c697c899d089d006e00d817082eb32b48718dae8037006c6d882f31b3207c46c881cd012609746d280c302320094015807905aa21ac0ba80eb022a36a42709369229e24ac6d64175803636c40f88d91039a024c12e8da500d2030c26e84ff0a0a13e43d98da71b5a36a442f817482e3006c6d881f11b220734049825d1b4a01a40618d9d0fd209043d9885f02e213fc28284f91b4e36b46d4817587f2155402a844682e336743f481f11b220734061809300d209043d9889b0f5645ac1798d9902e2367c18c8da1062a05d400d8db10eb636b41418d9b05e6366410f825d1b4a07c46c88555003636c40e680c3006601e43a885b30af215f46d384c90d120a241ac83fd07790a0e12e8da503e2364400d8db11b3a05c41798d99063236843ad8dad0aaa1fa40e680c3012601a412087b3113600cc2d985790afa369c34e84c8848307c46c882f31b3205c418c8da1003636c412e8da509da561a0b8cd9d02ea0bcc6cc825d1b4a07c46c880250056) (ReplayFast.packedGroup 6 0x496251812487a7071c2a5815a87971384231922e86b713840469257011603546d1802108c60fcc1368639089101566d28d9900aa365c1ad953680ab0af403685a909ba035c00b80790da236c427f85051b4e36b404b83f900aa55443d8886510b244b43c891671b5e111cabe8547062a36ac67c92c719590d6e15e82e309fe369c2828dad00aa025c2d484dd01d201e496b8cad007e524448881cb1b290cde6d884ff1b4e14146d6805507f2025c10a806d0b52137400b8079190a321c1258225045a365c6cd82bb07961ec442c898f100e459c9a6844708921a3cabe85530a9a15544248d9106b60cda1e5d4dd067b07540eb958a85e736bc6a98ee08073367c01c8d9d05a20b1404a958d01ee0c54039807906560bcc6c88da9067a36cca7593610136482c4788ee2867b0454168807909ba55148f580bf1b6100e61628281012a563407b831500e6019c00b807905c60cf413d8d9f1b5e365cac7822509ba0f2c01c807d07a6368c0308402807313740398017007201046d18403a70e24146d384e71b490f2e1e08791079620c41fdc35925c50f4e2308467137236946d6865924d50f2e00b80790f221e5c41887e5245a5414ab58d92867b563418a8d9d0fd2005c03c95271b420f041e5833d1b3e0cac19683231b22557c8d993aa879736846cd809b1b263bbc1ae8982867b563418a87e9002e0d6418092e310661fc43ca915f2abe0cf46c843ad98fe04546d483679b3e0bce18a832b064a0cb41918d9128c23682141c2790fd21e54041425f9b22074c8f340c389de36ac16087e908da030c6cd809504be3664a8d8cd084bf36ac236914518ee36841958d910a96074c76240c385821fa406193ad2a363662128c6070c6905c601f82c10fd2334403f8d990f2201cc8bf8170849b366c0e4956682e301e4160934d19a2366c2a88d98818711b46688250803305c40878cad049a36746d78d9f0032097c6cc8279057a1fa417986390ca236941418dab093e1cd434380c30eea119c6d1862d1b2e085c12d913f0f223a9a061c017018636b400d9554850736bc3288da50c7205c40878cad049a367427c8d9f0032097c6cc8279057a36543f482830106249c3cc80c310260bbc6d683c111e50bce0b8810f195a09346ce8daf09f2367c00c825f1b3209e46ca87e905e6458c6d580830f32204c52d8489092a36946d1921f1b421d6c6d680c30396171c70442f388c20a0c34287351b55097e06a865304e20caca9f8d9082e313e46d7807904be09346ce82bd1b5e0bcc6cf80191b2a1fa427c801700f20d9c6d5849f0e6a148434285dd0c7219446d68da50186072c0b883978aaa55fa1b3cdaf1b3e09346ce82f32a8632b415e806b003236543f484f900f20a0c04187970f321f944098367092a368c0208397243e368449080eb075a026c0e28d92875b13e403c80eb2a3e02fc8a3439785c2487c6d043678fd213e403c8521130e26142e180eb05c2368406fc1c901bd0bce27c807902c2366413c92891959006627c80790446044c656801904f2097e6cc816185be194c9fe4019867236ac08987e909f200641798d9b0f2245fc0b08d9905be097a19cc11309f256c2179c223195a13e4041828388e611b46d18da50ca24aaa0b0c01700f244fc7f791290c720c540b08d910632368417083d30d961a2491b4019844632b408984f900f2027416d91a3231a01d400c8d911b4a0bcc6d5854b010647ec14142f3893e3852141c4011b4e288431c84cb0895097e03c80730ca615449d186cb1b36365c344934c84bb1014825424d85aa090686992ae83e3005ca24415d85a2100a0a9c3f909d6215422486411b3218e4036884722fe025c00b807902a6366c480868d0af205746ce82d104da0854144835906ba05d64118d9282bb005c03c87e910ca074cabf415387f213ac42a87ad089104e60e5939a81bf0f040fe40c389da369424489b8804b04548c1401b9b2a32b400d80251b3a3abc6cf401b817e01e400d82d5240502fe00b802d003a00bc04f8da71b5e139c6d28651091250b2012c073004a366200dcd95195a367400d84dd00f203ac0128d990eb654fc6d083c1195a006c05f80cb1916493c6cb40259c6623ca00dc2df05c236647198da0802f00cc12e8da50036364c09b8139002e137427784ed09ce36c46d68da70b1e47c426440178036364c0f88d9101860464012802b00f2054c6d6801701be05746d882830a0a03ac0ba8da926ee482c6ca89ab1b3905d612081751b29090612e8da52a5e05746d881531b5a09341118cad03e236440618069002e037c12082830672490a126c15d1b620bcc6cc81531b5a009401581751b2a088c9d78cad04f236720bac0df02ba36c414181531b5a090400b81f11b22030c08c81c722a505760a98dad01be090400b801b1b2609746d281f11b22007c012815d1b3a482c6d481751b2a23a48728cac82eb037c0a98dad02ba367400b81f11b220bcc6cc8241018609746d28641072d057612e8da505e6366432081531b5a037c120801703e2364406180250056546c0b881c71b2a088c9758cad2a3236a206fc01705e6366412e8da503e2364406180df02ea36c432095931b420b4c16c8d9d1b36546c3688fef1b521fdc42f939f2a0e4a1a06fc0e9002e0bcc6cc81531b5a09746d281f11b22046405d85a90fd2))) (q (ReplayFast.packedGroup 6 0x754aa540639b5e009c03181618ca654da031c2171b4a009c17180792aa609b419b93fc804f36746d7802702c236a40318d9905a2085e32c82f280c705846d48d9d004e01d403c824d00c6139426f8db11b4e0b5404f80ea80c70a9c12682171b360b0c04a8125195a367c0b08da90b523674013807500c6019c03c885922f6286c18a82cb1b620b543e080eb123e0f44a6d42cb9b3a018c10b8d9b058605846d485a9024a32b403382a7012a21648bd8a1b062a09340138075002e01e41658da7013e03ac16983e31b410b2e6ce8063042e366c16181611b5216a40928cad00ce0a9c04a87b310724712153cd9f1b3a49f4a6f424d842e366c10f82c3024a32b46cf81611b5216a46ce802700ce137428084fb0a0636b46d38db1049a566c0ea8d90849b02543d8880720c5085e0928cad042e09dcaba421782c236a42d48d9d004e01d403180791b3e09348f7952909ba140427d85031b2e36b46d38db1042e025ca1b82cb225a0bc48a8424d9b3e05846d485a91b3a009c03a80631b5e0494656806700f2366c04a82c31fde45ec89682a7049a03ac26e85010f6236b4178d59b28263642126cd9b013e26541268da6854f366c04a85a9024a32b403382d505a636c46d094df2a1d093632586510d5236c4346899682c3367403c8daf004e13d40b08d9906d601d48f78d9b043e122429080191b62018c12687ef22d6418ca86424d824a32b4ac28a1b1b2e0c541538d9f1c860d3a0b0c2d10cb24ff2013c36b08b2009c6d28125195a05846d384cb1b46119c6d2802702c2369c2658da307e600646d884ef00c60494656806708920bc48b392d1072e0bd46d08d95059e03dc1264397804e0494656807904ee425c6cb41619b4a009c00c8db109de0e5c0318125195a0fe40b080f71b2a0a6c224885722d60bd41678d9b043e418a178c4ef28ae524c10f95711b2d0a6e0928cad08c211b429085eb1b55058604b8027003236c41658da509de0494656806725a20bd416794df1b361ec4346821f23d1009e1cb8da500c601e46d480271b4e05846cd809d23de47ac6cc829b00e236440928cad05e21e04164844a85e3071c0e982f082c336940318125195a36a40138da723ba2174896845302c236641618a1b07be1e041e6c31519d236420b0c453050236940318125195a36a40138da723ba215c43383971b5e01e403983cd05a23fd40b091eb0d524d0c6d8809b058e1a344808d930f0205bc4e84453804e369c6d28da908a611668cc8d9888a7018c0928cad23ba215c8b5821f0f82418c6d840279b4a36a42708125195a16a41cb8067002e01e404f91eb1b32009c14d8d9b05ea1f041698db11b42537cab3917b11fa114618a83e38632552a14dc07928ca47ba013c39700f2027c8f58d991b4a13842d48063024a32b4033829b1b620b54075802700e236441ef8d9b0d3a0a641d28cfb1b410f7e2708125195a16a40338d9f07a23684a6f83192ace45ec50d429b89c20494656846b0b52018c03382cb07c609dc6cb8d9f07be0f446ca8da103920a6c6cd94ff2ace459ca218448889755346d043e3824a32b42d49516872f03a417a836b9cfe367a19ac46b2a610bc61f18da080c70cd46cc863900c61f046d886411b4a0bc4996836b1b52423426c436b80c6361c6d780630f8236c419a8d990c82369431c82f1265a369c0928cad1b360dac8918da286d71a34275804108e247cc30c868085e3118419a8d991b5e018c3e08db10596122424684831b52368c178807900ea47bc6cd8dab0c7226846d4807929fa170c2e882111b290bc628084fb1b5a369c04b839680c70cd46cc86391b5e01e417884531b52112c1b58da500ea018c6cd809505860e5c6d6850129d203aa1cbc4831b4612346d58125195a5544ac140639b5e120c03a8125002e01e414d91ef00c611446a990c086d7112c19a8d9905e2114c6d486390fd636b41b584592ac10dae6d484e108c216a46d78125195a005c03c861906d6365c316829b1b46366c1f980952a9a368469c9167072e111a225c3351b320bc42298da90c7236bc342844b1b4a1fac22cd54d1cad0dae13b8217007e0daca98444b9b5e18e434280790896140446585031b61112e03a844b01d5114e31c8daf00f200646d886411b4a13d44788489089700bc22c43358c720b449d493ad066a36a4ad692ae866b18e49d68d9b00f2112c6d882d127fa0cd46d28125195a1dec3f58dac88970b449fe80dd18fe01ccaa0433585a20bcc19a4403a23a09b21fdd55b2af90f8e1ea8d94824b04946d743d3858221621adc3fb030904962018db1024a3694111c49108ee008c0454125824a36a41118d951d9a369c0f88d91002e01e422985551b5a0d6c0498d9319fa163ca85882286b7088c6ca81f11b2204946d485a907c6367476b83d31b56129427081c700d221648b3844b14b60d6c8718d9904ea365a225c1251b5216a40f88d91044636541f18d9d1dae0f4c6d584a50895114e1118d9503e236440928da90b520f8c6ce8ed707a636ac25284e1038e114c2258ec488a70f8c6ce8ed703e236440928da909c2088c6ca81c70b520f4c6d584a50022056c225c4632802368a1e9c4e1038e11a42a583d300223b12201c3e31b3a0494a9d43d388d20f4a1f1d4f1259e368c0928da9044636542488da5249a3b346d683e31b4d) (q (ReplayFast.packedGroup 6 0x5d46ce424d8bc209ca0bac155226a3a9a0b0c16f001a000c18a81f11b22074c00c80ed024a32b40b08d9d022a36a423893ab00f905860b780931b2602546cd800d062a07c46c881d300320494656801700f205849bb8d95078205548d287c5031e1fc41ad41619b5e05849d6416f862a07c46c881d3003203b406a8125195a019c43288590f221f7c8b3915502ea018c0b78d9d1b4602fc13d8daf1b2e509c9d18da50c720f2a0bac1f11b22074c00c80ed024a32b4033801700f236a49bb81151b2a36748a083c125be364cab6950482df07c46c881d3024a32b4033801901da21943c880d701a2033c00b850700c6367408b8d9f06460cb40648d972a9e1f3c6d240c9844a4d52031c12506ce32b202ac31503e236446d081d3003203b406b8125195a019c8208f8b04f2365c6d78d9d022a36a4009c03910ca21648a7879122f6001400992d900fa09846d1846b0c724aac6d24039812a55c2013c4750105006601c80191b5201546d28075004e07c46c881d3039a07546d08d931b5a026c93c9536807300646d4806300aa369401380391b320af40928cad04f21fa40648da3008211c44889133012e1cb2064c06300aa369401380391b320af40928cad04f21fa403384050192216404b8da702de18e4899817188c242e20b7c0551b4a025c6d384fb235d032602a8da50192432c00c8da900aa369401385032a6d03260928cad004e00e46cc8461050502fe02084712a61006600c80c900aa369412680be82a7071c6ca40bf817e369c6d880551b4a13d403c8075019205c40a993651b361a3401c8d99043e018c01382bd024a32b413c80171fde1fbc8b5886705120d6425b857902de05d20b8c0bf1b4e025c02a8da509ea018c03a80270072366415e8125195a09e43f4807904be40e40b8866484bf01546d280c9049b18e4784417180c6009c01c8d99057a049465682790fd2005c03c84512299054e6d081d7039236b484f8d9481930154abb8da4817f015403fc0bf1b49018e031807f1b51018e0318dad004e00e46cc82bd0fd20494656827903e2097c6d080551b4a01d427284df1b62369c04f927880ff01546d2807f1b6213ac6d380bfaaee42e203fc0631b5a009c01c8d99057a1fa40928cad04f207c412f8da100aa369403a80bf24f1018e01380391b320af43f48125195a09e40f8825f1b4201546d2807500f2138c27884e91b5236c46d382e122b5015600b807900aa032403f4055802e01e412683152a9605c412680631b42049465680270072366413c82bd00aa36a40a987e90eea01e40ea81c71b5a36546cf956f2955093601c8d9900aa36a40a98125195a009c13c82bd02e21fa43ba84671b4611b46d58461002e01e47c58d9722c236540b18d9103aa427c6d64171802e01e403fc16300fd054e32080c280ff01546d4807f018700646d8407f824a32b401380391b32364402a8da9057a09e43f48cd109de0e6c230846d0aaa36ac6d680718bba427202ac43b004e00e46cc82bd024a32b413c87e900f2546402a846b09c236c403f8d9b013a0b6c07580711b22054c48580c282a7074c0b88da080ff00e46cc8125195a009c13c95191b6210ec02a807f1b420b840a981711b224a9404d8d9303a2561a0b8c1d52b0d054e01c8d99012a13840928cad08d6009c15e82790fd2030e03388650f22020a03fc0391b32087c04a84e1024a32b401382bd04f21fa4033801700f2516c42c917b08a20962031c1d3079900e6013806305be36c4a9d806305ba368416b8d9b05be36c415c80270fd20494656803908c205c46cb807f1b5e367c244849f092a36946d58da3234e030a03fc46105ae366c04a82dd1b420b7c6d882b90fd204946568daf091212546d28da309de010403f89110f22075c0e781c902a636b46c98d951b4e085e2f2827282e30254033803f04f6086403f87910f3245fc409934d23520bbc1c786b510c900e66d7803923ea369201cc03923ca018c16b8d9b05be36c4346803905ba368407480270fd20b8c0928cad049a085c6cb87ff02e20f0414d8d94849b0494656827b1b2e085e11293588073085c03182d7004e0b8c01c8c77056100e60928cad1b46119c020821700c60b7c6d884ef05ae366c04a82dd1b420ae401380391b2a093413d8d971b3e030c39a85eb0aed09363f48125195a5574488421780c60b7c6d884ef05ae366c04a82dd1b420ae401387e9024a32b431c864d04ca09346d384cb1b4601041f98467042e4bb2126cdb11b3602541718125195a12bc34683f90d52085c5b384671b464d6415842178c7213bc3f48125195a019c00b807904f6365c9ac8da308ce11248b3816310b2074c6c8406380e6009c3f48125195a019c03c80631b52456c6d38097049a369410b84e707f209ec6d780191b2e367c6d893a3228a322c1958323065a0b0431c864d1b42364437e81d310b2459c224846d08ce36ac29a8da2849b018c6d4807300f213d4075802f1b5e196424492b8842f018c6d48073004e04946568079042e36b427b855101d6366c00c8db10d1a093423081711b2e4e8ca148996849b13dc0928cad0a4255bc4c3421780c636a4013801700f200646d8821705820fe427380970fd204946568067002e01e442c9167049a23ec1fd844e849b0b043f48097024a32b403387b310da1acc25a4217867a) (ReplayFast.packedGroup 6 0x100a332cf9306ba3e72331c2eb1fc90fa61f487608caf447499f464b8ff220f413e83c3049651ea30ec23d0b510b2e1c582ca8b671ac436893dd0ec916b6023841b18f602922d4c70321f9157603186f71311154e2b186428aa307040dc838327b5153627088e8896f071c0fc447785f64a7222cc59d0ac253b2229c52b098a1ccc2a143dd82220f72228c60700c6094415193ec8897194c4bc43eb8e3216e4363875c87d31dac1f583e9275e1d7a0c5c185031607942c9401389d6004a1fdc41121950f8e16e928087bf035494543d389da171c2a38447295a15a21e8c7190ec10f3627485c70b590eb6509913126cd084e08e8212873713a49b9439791221b9430e438f8c5e4a4c3048e7286d704ac0c34367825607640c3435b8d4e133c15a429b847a0a6c189433d8c2a018a19bc337067a344c13b8f32867b09ec13a8d10866f3cbc68782791e590cb61b8880c8117014c045432b85260e0415a42f39f963e4413b8d8e85e310d42a142d78dca41ea165c28106bd0af61758a1c854f0e240dd429b9d0e1882144d00d1fa60d7479042838d5e50ba132c2570689097e82a86d684b7136c26b840709910966140822f87020dd20fac709158907c63848707189105d60198023029501ce04f807305be3aa20b7c09f09fa4e320b0c51909b505760f2907282a70c049d3414f8de61bec1a14125a67e1a8a08bcd6f08e235da068c60d0c0e19f2065ccf30685032603980c8818f105c77f40c38d661b52060c5770a7d01fe14986a680f300dc30a829700c713143534055816a10d426c40398df21bc41a0402785c24e4200dc0fd07a5006602892b0802f03fc953401387ea4dc2007c05b270d003625f92e0800b003418a80131b3207c46c880050032003c4688d972b2a54d2007c125001e001400b8018801b049400780050032003400bcd9d022e0b04061400d8026366400281f11b2200640138da1001a366caca8d97044a0572006c0271b4200340f88d91024a32b4007801901da005c00d8d9323aa00fc3db4027803204546d480131b3200340f88d91024a32b400280cb018e03b416695131b6201ec3c89509296d006e70e93948027367c0f88d91024a32b4007801901da004c6cb803f000a0b246d082bd1b3a0f441618d9b001a005c14e834d062a47546c981c12729004e00282bd1b3a0b0cab8400d800a0494656800d1b320af416182772a65003600280cb0032033c0928cad00f200346d082bf2a7a36746d4836701a1003600280cb0019003e00280190222367415f8da10576366c1608db1057a41bc6cc400580320014ab28005024a006c00c8117001e369c009807e801f07c46c8812509d613a4007401b800a004c6d2801901ae035403c81152a8a36a46d884df1b4e10349258dae802707c46c88019024a138427784ed1b524ddc007cdb1003636b2002c00f004e3664002800daa4e07c46c8801901da03540928cad04d609c48928d9704f636746d78115022219646d48d951b4a053c474400583e236440028153000a07c46c881d51b5a003c00680131b3a0064aac9376800b003c0138d99001a07c46c8801901da04946568067228e001401f914f1b2e0c54031400d83e2364400c80ed01aa0494656801700f2025404980c1000600346cd8d9300f60dc49ca87912296055470e81f524a9009e01c801901da009c6ce8055077e203c01c801901da0494656807b02de000c0b04055804e367401c800f00aa058400c81f11b22071c6ca937703aa36b4aac800e82df00640f88d91038e36549bb81d51b5a03b40928cad25b2020c6d1952f08ea369465f8daa82c3009c6ce803903e2364400c80ed01ae0494656806710ca21648a393350f2245ec003808304b61184222863908ba369202ac1f11b2200640768125195a025404980c11b36364c4b087f4804f00e400781f11b2200640768125195a04446ca81c70fea367c18a83d1002602540499520802707c46c88019022236540e381151b5203b406b8125195a019c43291470f22010404180270026368a01cc1f11b22006407680d7024a32b4033827904ee36746d78d97022a04446d48d95038e00e443288590f22459c96c80551b460024002914f04a623746998da480ab006407680d7024a32b496c807d1b4611d4009c46b1b564bcc6d2400f83e2364400c80ed01ae049465680671b42074c0078d9d022a36a402a8d9906323e2c6d780131b2d01560078d9d00aa3684068c125195a23446cb803f00320eb40f88d91022a36a40e980ed00ce46544e28daf045e366c32b95670f2a54e2007c055024a32b4007827b04f205846cb82251b31003e00c80ed024a32b40f88d911b42074c00790411b31003e02a8125195a003c01f8d9700c7089400c80d504d5003e0f88d911b42074c0928cad00ce0064076914700aa36840f88d910032035404a8003001e366c0318d97044e05840688791227e05bc6458d9882df0c6412c4161803203540928cad04f209ac6cc40d1803203b4092807b1959018e02a81f11b2236840928cad04f6018c6cc831912fd018eacf805583e236446d081d3003203b40688125195a005c18a80551b3205bc04a8097001a366c6d3822d02c2368c49d8d9700c636a408a817480c7005c04a8d9b045a025c6d3801901a224ec6cb800d062a07c46c881d301da0494656806302eb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23bc413884506c20d7c1e1816d05020b8c9f48b2e9db715f4611407f85263c0403f4e6b8866114263fc0570a85018e26280631db6165a0c1c5b50dee1bc42c986990fa1034663f8f23193a034203cc0651312060c03c4c9d85261e6498a4c9b8612052a63fc73d15812efe389857113cd27a6032922493cf01942da89470f6e1f422ecc6bf0bb11f462da935281a303443b393151e4503463e8873f0e7a30cc7918c3513ce034498e49e78dba1c8c47788450e7e3ccc60189e913ce1d043a18bbf18622d8c17583c307923274781831504a631fc64d4bbf8fa21cfc39e8c330bb23c8a3e8c73f1e66300c39e8c331e461ac435f8c311e8230d43e883b3177d1f463e8873f0e7a30cc7918e6b03ca0a4c7918f2106f139ae73591648fa31cfc3588e570fa230d27a0c6b10fa139ae3b48f210e952efe5df8b630e861b941758e6b21611f4636e873f1e66300c3a187d105d62d8a799cf191e453cbe35f92069e5b16d4a0b4f238e822a5a790c7410e7e0e045f4478b8f16176a787d3b503813c1e2cf8ff69e0707243e89029059a139407f91c29ddf1cfc83f4eeb80ca026401b907525093b8e1b881889b0f04446c34ee1a68a058a322c6010c89353e09e94d29a7b1aac6b44d2b9a7a34ac13a8d4e9daf3bb453e4ecd8e7e255275bc2771d6d218e877857110c53b1e7988d2104ee3cfa722c3831c893b1627084469d5f1c1c7574ec1914e205ca578c829d5f1aac35987d081770e2405c82b680eb02ec03e406f8ed240f2032cfd500ea01bc032856f1d5e14642534eaf88523f520d9c1b324553aa62b990a081871aac0614ea78c1a1afc7184e9fa9661bdc9924d3f84f634fa743c29706f538163808e049cff14ac83b466f8b423c0a2a7c54f1b0a522482d46698df21bd437d866f20c219a249dc2d91275153e2a794f71af5323635f8c8c9cdb42f4735c8af0dad38e6981853910751e3630582250c610c761c6831d0f1a3ad2719d3f5265249c26f1c1eb240d36ee3468fde8fa7026c6dd41018fa637bc0808de28fa703cc07a8fe082b7101424287d280233b14008815a9c2b137c289919b014d382683a85428a831bdc2a04dd59baa1702703c769283514ce2998531006d053e0a78f409bff1c244aa4dd78a5e1bf26eac7690ebd364e95780e91b2536ce2fc81df0be11ede3b489bb0bea1edc2f84db18e0e3fa26d7c05904910a1610f82c3050936b617693e100f5185630a82910d4536ae1c082930565331604e8cc49b53024c8eb4da78a9221726d2c1e306de53ea6d1c0d301ce14826d0ce070e41367e1d28d9d86fe0dd26cdd1bd069136663419034883f107c9ae4d97a192217203dc03d01ee01ea6cac095057621626c9c1150a4136467c78ac29afb0a4c0714d77817239ca6b8c23d08ed35be38d85b5137535b620b8e4a9ad70ee4a0d4d5387f619ca6a5c52f029534e699386f7231d34ce09e88171d3e5342070c16b01c134c645c94ba846f0a4430a82369a470e245284c7198e210ac3424d1f8d0a4a4a689c6af27a9344639f87411715343e38086af277133ee3808eea99f307940c44ce9a7264aba671c0a129cd33465968cc98b3e30b2656c6ff1991328633b944c85971d2435f941f0596517a070c0e10789322e28789f4990f10ac1284c8584da4eb416882b098f71aac53e4c778056052a624c6af0c392eb62fa81db16cd20460b6917d10490bbe07e82ef102207f25bbc0ef27992d9e6ea82090be92c163a0838d081528861c68dfe94371be434749dba00e3f64368900e93a30bec79149cd83e6256a4dcca3309b5267637c8672932f2eb458281f3173126561c28356930f1abc3558ae4930b0a64158498385920b147c9497f9afa0ac24b9c3891b823c922e9c5d315bd25860b589cc92771bd437d934a82d304cc0b4455b8e1214942d387212302156a449c1c511251ede08987b691ef071447b492b8982347a493c3811e0d248604a92c2923f077c95144d58ade13520d0c5a10341244627394a8921704543d4490589c239aa480c09923d923fe3068f7091fb03bc71c48fb807640ca2eac5470ba90bb60c882ec87d71da41f548f3894253e21b3c1a506cd06360f0818c91d301bca28432980ba0ca2470c3832741237638a8dd691970c0c78748c3880a56e222bd0b908ae135a44dc6ff0e062eaa0aec58f02b920ee02e883a912703c4a70486b8296017c999485d839a3eda2d7c5af11261f7a08bc1171ade11b423484651ad9045e08b885d08e611bc6ba485da08611d46b54117822e4112424d49f203d20e60a481470a1520ce28c842b09a50b7616e82708ba739b455945818ba640ac2c0452783e6149a418c4292631204e98c82e30a0e1b6a407c78928dd202e451850f113a4f147f985d287d31dac1f4480784da4ea430586308fff4624321414f8da23d5a0a6c523029a053a3fbc573221d1fd613382368fdf15c429f47eb8ae2058c09481350a7d1fa62cf816d1fed1f469be87228f9f42e426947c38c0a463a3e0d33309964c7a3dbc4f9004d1ece1dc941e822f045c82b47b18052105c75a88e50f06238a3d6c4c1084a13623d4c4f90a411e6626286a70d4a1bdc3a785928f0316fc2cb859303c61bcc3b2477b8d7e4b823bac60d0c220a62396c2b705620e0480246bd82220842354cec727091a6e11e8ec719051a3e1a1834505ba) (q (ReplayFast.packedGroup 6 0x1c0406886af1c9a250c2d08a05185a3094295892b0e122e74840813d033a066c17885431ba63d54720904109a219f432782e3029e3d3a407cd3101a21abc713872112aa239447785a10b3e2f0441388450b45031e698870101a22cd44b58b2d1652393435787270e1216744728b2b114e14ac49580c70e362bf4840813d05e2150c82084170dfa17ec63a40c7965a1c0458580c7027a38bc5bf428384ca157c1418b5d0e362af4357892d0b3e2b0c55c872712261f444758507101d2d765538abd152e1abc4968ac3150a29c41c690810336501a141c0c105062af2481c55f0182240c2b88abd148603445b28c05172237645ae4b6594861a6638086af17d6034446f88a30d322284466838b19b6395c35885a50dae50147ab49038182157c0688903186e0a0c5b28c3d17422da46ecc5a118912d9635780d11ad216845b24283966a2bf41418aee9aab1abc7808f389a631c040688bf1177a393261bc0d11882301c5978c370e4e07cc2d088ed11de37646b449039206157c0608abd0d5e1c6c4968a430b3e2b0c55c87270b6a14ac7ea87d111ca4c7c56086b11a61240e06083550ae22af455387010d5e2a5c4818a4317d7168455d490392062a12063c72711ca209c1c68a21280e05ac0ca8b2d0b3a2cac29589890a86031c5994bc1961616845e04bbd962a16845f544158d7e1052496c0d11ad22b0a481c38d0d330344451883d078a42141758e46880f03446048c3d166a101c7514265818209941064415882a432ca6c440797e230241c68bc487bb35549d98dea84cb030470385e10ed20f7413289bb07a21c6c849845d177909963b483df0bc23c3c70385eb03ba1d5c10483bd1fea033c26b84db080e14d421a90410dfa1a6448186cb25a609921eec0c1041a1da41ef85e11e1e17ac7038f0303da157c1a8871b13760e2c0ee83211fea0f7426b84db080e14d437e869912064d2c0b582b104723c544638bed0d5e24b278acb91280e2e82324c6530c924d3a787c76303ba10f2781c571041939be38c86bf0ec92ef681b900d204a2ef49108ede9c0f035c0738208818324240604c3ba21214fc2978bef9e1e06fa3d2c38306020ecc929923b22c9030661880c08e4b131483240c1954e03041c18a711c0e1c943d283b31e7a39141498d910e062fbc35780d111b239344558f0318851e960608a711c0e1c941c1818f06a2506405c87a51b2230ec819931b0ea648ea61dce6f17df2fbc357860f0e4e30ec11c88eb082e02ec3c488128f4b1a241958dab0bb20a4c90893a90cfa3f4c6b18fab1bea00ec07787a49cdf1abc38180d10e8e3934422881d178a392e7598e85047234f609e8ebe987f105c4b6ce4b12d91c961c180d1188230dc737872517860c041d98f3d24760a4c6178c3f0b3a34f2392c2f90e4a3a3c3858f151c7323bc11c813d108a3afa703c0c1070648aa61cc57128d903060608c318ece420a2acc3b91c0d0cf638987b71d75030612780c107123e5a185c4c50ef5030655e8c31049e030456186af1b222034295838925ee04f429c90b08183093c6c8830b049e2af406085771c710c2e561824f1b22093c1a8908d157a03040a48147027a1abc3938f7111ca229c40b85770a7a366420b830b0ab24fd401b82f7046a0c3c61c833d14f9425e2ce90ea9863093c6c890970e362af4851824f186238e6357813d01a238e4295853921622fc45d08c3d186a0bec88f50b19ee230e498c945d2102141c2578be717d226bc5f54e398292051c38d853d084620ec82282351e4130c6884853f0a8a14bc20b8e390d5e2b0c61886bf18754276133909c9d7f4d0475f80baa147093c2bb4c39973a16745cd4c3181a235a40148c390b3a30c284ec6871ea530ee06887271ad2239445393f5187616746194f2187123c8284bc24f06a236442bb8687206938e63b2875d27121d2471c8f74a11b424c6c8857720693ed690682ae937f33cc4df4bef986a167461e492d97da2fc44968bee9aa71bdc37d8d52977b2a9c2aa8be7071a2ef271cc1e31f6901960328e389c1301947044cc580ca33123e9c0650fa514ce03285328f6f01943db483b80ca20ea41cc06510710fa603283e882df01940b7507f80ca500a285c0650a1541d6032915a801f0194007402580ca0092013c065004d08060328200a0e70194a654faf80ca3eba837c065265541860329200929301944a44fd180ca3f4282bc0652889246e032891aa0ab01949d748e180ca2382825c065270d0e8603283a0a08b0194984504380ca48f2820c065265d40e603292c4a06701948884e4980ca39227c3c0651f0d3ece0328fb28ab301942ac491780ca245a73cc0651cf140a603293f0a01f01948f7500780ca4e3a7ffc06526c93fde03293809a1b01946864ff580ca4bd27f9c06525fd3fbe03292789fd3019493d40eb80ca03aa01bc065006d3f960329074916322e44584f03a7ea533420b82391e053f7e0f9948a9fb327a498e47ff8b4e1ffa7eac5b526493c8e85c867296ff034457e8f2316fd3f2e96485969f6f0f0c14082e327d13e2e358927096cb2e74a178b649ee303446b44f5785d62d922d1c2ff14420e349db9105078a048c0ca81730f92168a7a0c299200a0b643af4f338b4a3bba791c38d1d453c8605c82b49e074c64a2e80bb022a3a0a780c2eb16d10d7e17d872311ca) (ReplayFast.packedGroup 6 0x205c453873d14c630945294f018a0e20c2771c70b0e4223944538ee31dff2abc6fb8a6e9dc71c2c39088e51172389c5b04ecb902e3a1409e8eb30472534275ec3c905c609d415789c51e693a3e0a4814720dd25b637989ba8c374c6482593048b471c2c39088e5114e4fd439e86ad102e186c4778845104e25b46b4859f0b4629b273ec5a11ad13976385872111ca22e47134813902602ea726c50f018539162338d629c4f1ab47134e4187be3fd2713d1910bfe3bfc6f5c2391853105c6144dd9a6662a226e9c5191d261d24269952b195d36c675e8a3a998f3a3c6638c27847204f4a68496d9476309c525461b9d1e105c30d896c9b5f292c73e8aae9aab103c29e4bc5928e2f120c0c02b03010c76383831c8ab7158c2ad4d5381de4dd216bc6dd05ad162e27e858a9a63158c84b4cc98d5636c24ccc0ff133130be07f8c2e8a9b03dc2a64917a7d6245a597c6f5165d310e0f18ee2963f1abca35407f870201fa49dc73d14f9247e089891e86db1da458f433386da24ea0b4c33302d1310629692308b0316742c047838e061e0a3f4c7410fd130fe39e93bc872f1c041cb44598e7e11624a7c067228d24fe355893e900f07444a7474385a2201a16bc74305ad0f360e583cc987b03f4ab440178396005a61dc565299d30de3818eca985f072c977404d812e013240cc741103120de41b907298573ec47e846458e1a1912614cf2125065172613c72711ca205c453873d184b17fc61f93f4984746dc9fa4c0f8de6354a604c5651599301e01180b700be39ca1ecc3d909a52cbe37d8b2f12f9301629c86fc980310a42bb4bf18b3a168459e4bed876e0ed47fb4beba20e2b6a5f3cadb0b42292a5e4c749055d2f162da83eb0ed238dc364907e97871c644f34bc18852443499c910f0a5a14bc90c8e72977b10a426d4431886201742a24421829600dc2108e08970f07a40f3876083030e04019801f1fa23ecc145818101d523463858b868bdb1c1c2f6466d91a219b25d0c05d006d1a861bf86a08bdb1c243858bc883770e240bd88e1037e435c0dd80ad0bda0f5ca119028965f16d46d289ba8c5718ac5974b9fa16e1d725ced2e724da1d72136d3ad04d92e46215922b055a05821f6c71b1b364f2a103d057040e0fb25bfc60528b210147a94b6983d20d225b1c42716c52d96299859280731bc437c86f70d1e04a40b180e503ce00e2136c26d05a20aba5b1c60508722bba5aece070bed2cd60738505041217da599ce470bb62982092d3ad024900e6305826d00712cc652681f315b92cbe29a86fc965b022ca008636965310cc7dd4b1f8e360eec2dd8760962b158c565434188424112134c71d06820d0c134815f23a52c2e29586fc95fb01442a14aef9fca3eba502c2d90ee90ec61dc80ea875f0ebc1d880ea93eb159452e49f3880a3d1a4f6c6f7107214fa065c301019650f2159c2af1b5e0aca4b5d1870a7d256e1c58ea29287066c412492d89ea0fea481d3cb0a0a3202203c59d080d20462cf88108f6f1da43db48db99e60d22454c3b31c89080628282008d8f1b2436380ea87530ea407548a5a0821bf2350c3a11fa1187e356861e898f131c350480f817206f20cac195261d1ffe05c8c3a8fd71b04a1084fb25c11ec679192e08e0b38641a446998e024f0a325c5a112a9101e2b187fe86bf17f438386ff0f610a0e20b813d1eb1053e804875e818f229445b91128183434c063819d0182053c5218abd17d63644203414fa86a031e5538283029e031c67087130ece0304068864b27ee2af43808a430d5e0d7c2959109266621ac20b812d2606193c2fd8cdb18ea0e2c81d8ea31ead0d7e1af86988c97053ca3680c68507053c06080c70506192c55e86990b3e2ae234cc0d114b63124538464b8e262c54597896b15fa1abc19e85bb0fd651b457782eb047a52846b88817082e4aa4325435f8b423322063c0c1029e0d7c55e8701018e2fc461e8d551669031e55e814f01820d7c0638699177a16842cf8c25185a1c24884813d22de2e7234cc6af0e02034472689551122228c36f86e10e0a1c24454889d18ea2f9c61284171e7207cc75193330716308c2d987e90b8a4f12063cb2d1652158c063435f850603041af8699101e167c61a8b9b181e2d8a407c6af0e021da4068889111ea239c8b9880f17e227cc6158c3502da14943f48a210b4a2f1438d87b78f6e1d72407c6af0e02034447a91731d6a255437086e30e1207d45f38c2902da1fa41b085a507160f4234cc7010506034458a8b3512d62ca459587090a4a1c8c472881715fa0bec41288db027a17fc2fe853f0a8a2ccc59884350d7e18547f2435f850603045f68b2f188230bc2cf816d173e0bec61385250e1227b43b4872329a60d7c472813d07160e34443853f1786160c379941f0b4a1eda337c59f12a90a0e3b4852b221225f42da8e5c829f0a0c3b39315029d101e38080d11c9a2b0a141c14f286a15da132c7190a161bf20cec7672629053e553814f01822af452185710abe1a620a7c0c10abe0344141814f180e2c7c6048c01180a1abc384866e829f0a0c060855f01a230dc3808d31018e053c61e8c2b0d5e07cc2d0840712b627d47518f3911b21c6c2d285a70da20e2c1718c350ec214ac99287490c3e310a0a7c0c10abe0a0c61b8903018e203c132855f0e4e239406080c71a62))) (q (ReplayFast.packedGroup 6 0x3c0454e49bd8cee26f2839c13d00b13c3e26289890b2e1bdc3a794b298e331c41284f018ac62a6262ac525225d2f761aa8f0e8e231c445e5870d17b91c46387871118a9016651a805884df09bc780878c97e329842b18a5c8a3f473c28f90a695132fc45444fd18ed21afca2f8f2f00de0a347e850658e7e1d0454d5057a086135a636c6ab18d940f635586b3187d401675884d8a00344ec4484f0f8aee3c3a74dc2e31d353ff606780889c07380c0604ff789fe1d727eac73f0e822f8270fc71b068646f43b04dcb8ae24282002cdcb1c3e00127e8c5bb07793f360ee87609f972a941c68a929f93277c0d5832a82f316fc0bc4335807e0cd2263cd3f013a27a4263803698a31c243838c509f771b7c7484fb3818640ac6394f998bfa191a6b7cd6f06da16d470883b925f63f2a4acc95909a51576510855d20e1018e2da81831faa018c4b64f97882e114a2aec28102d615727bcca510b422b827b8c05f00ae05827accf5914a137f66fe8cbc9edf2cec2228b488a3f147c2fc4e839d0613627accae103e62ad27abc7150aed3a463808e9096632cc45584f518e7e1d045fc4c6ba4e231ac3484f2389861a9a4b0c96127c5380e33e8e969bfb37f470140398c0a00e278ac4f50a4137f623a846b1bf93c3e6c890349e03271422580e29b7736ec69a4ebd909203026c8cebd1b213b7629e94ef1fc927d64fa8a689d7b3e3c75e4d899b123c047e44dbb9f4211ac7d249bda17219444de4d3f8d461a9404f89e89a5b34fca3f8d2d04f23de269fcf991a7e3dba4b0cdbb04f225826ddcfcd1b763f9a18cd00b1dba0c647d44f0184f2400277fc65507f53b8e86581169dab00f401d80049d9703dc0fe4e7da97a358a424c8491cfa52e46ae4ebd95c215845674e979ac640c423590249d0b49ac9c58eba9cfb3ff42318d569bf30b5436542779efe357413b8fa49a3b34846fc8d1c928325042b2893c9cbb3b543914059a9a253bc21993991ce601647458e089c7f36cc9244e278aca2b22708c71b0fa1374e2148dd295e72bcc2cf8b709bd70c0449590409bb302ec79082cf2695351671f911307ea13aca184c01a21230046e74cc784f6253a5e0c9a109a52c3e587859f179911e65e084788b670e2c2d94c458e460e5e47288e7114e0e5a612c09d01324f022a0c42f0a8218d2611c13d1c213026a6884331d162f061238e08967350cc69a4ae38472386a55ec5ff1dda37aca664aad8dea4014199875e951f0e3486c4a8998ae167c5a2466781aa199a543c71f0d0925866ad8d650d1a35120cfd40512c2067a535c38d1442064498749599342129a48ec5b51c6d0dee1c0837a87271aac451437b860e0a3c1bd950306d50e461c9839112332b34604856315822b7c337c7690852374c3a54393923a0e4c39e83910abe2a1c3848565150a10bc9998a890d5624643378a3c923b0e4c54683910abe2a1c3848919147a1ab439e8eed12aa105c2cf8dd892330e4c1c88a870ac62a2c2b284d5150919b68849333027a105c6e145a39672167c622439387260e442af85a31782198e538856514e5168e385872311ca229c2af82f929a604f42a2841727ea10cc2af8ac90aca2f0455e439387220e249158fb90e161c8c4728817114e157c742813d0a8a3e3c611842f17d50e461c88a9107222acc533870b0e42238c40f88e5102e0e4c551838d15c629f21c9c38124561c2c39088e5102e1c7c1aa83911566299c1c98a7d1d6608e447788450ba6083475e43938e161c84477884507262a8c1c68fb721ed0e4e385872111c6207c47288170712256453e8eb31d0a2b8c1c98239027a0e2c5728479273210e4470828f18550e4e11e8eb287230e44541872711de21144738a550e7a1c7c1aa86ff0d560bac8268507072628f44488e7d0792167c54581ed12262a221c9c72711d61e2417586ab0dae1ac47578a8f209a0e241c98a8d2456198c545850f15090e4e53585ff0d5a08f47054391955a168c33686ab0e161c84477884511c6207c4758789116a239440b88e70e7a1bfc1c888911cfa0e4c48c82eb217a1b5c1e183c90d620e2c0cd8e8500de29ea48ccecb14a50e4e53b8a611d0a066ca4543918d561c2c39e8a3b123a28e448c948b15c63a5c175904d0b9e03fc1c983911e1e1b5a336ccc714dd198e33b93d9194240d433184810cd92ab655686ab0e161c84477884511d622d447288170712309485e904d24563c047138db50a1e392c5384e2795ba143c55f4c258e161c84477884511ca205c7258a52955b0e2491585a30e161c8447588b514b242f45588e23155a2a9c287871f155215dc6988aab08664cca571c70b1d661e1c13a8fda92a302ec6c38f20929b10cc98c45a38b46389c385872111de21144758789116a2abc4c38a6305d642f43b483c30dae2b8c1c586b12079168e4a68e2712a2170ca1a85a292a31c2c39088e5114e3bfa4a6ce5d1dc6063c71385c30e161c84477884511d61e244c38c25129a2544175904d29161b5c1e181c901fe1adc787c6b522713bfe77f8a589c4f1c7c1aa8e271e1e1cf44c38f15285e28ec73e8a769e2b292c73e8ada9e1f08347238f551ea21a1c33f84a5093e126424686391a2a3d3c7a58f4d017e47ec1e54e279dc61c2c39088ef108a239445c873d130e30946818e2715b64134781c5cf29153096385872111ca) (q (ReplayFast.packedGroup 6 0x415a261c4c328b92c7e94c9045086a05242a24b1d8e82202a58bc30126192c4e180883f07023d7c1d9814e915f22bc72649af895e26ba22bd0b908ae1362457c8af0c8916b638d85ac962350fc29e43af875e0602581c56113992bee51c859f14bd2be62d0859d0ac62cda065c71b0766032a57bc4451951254e69f86a709fe009a470d49b20cd2346a19857f100b043c26d47eb851e49d23ccc7eb08291e1e1b6871b1dc519ce74a8a7c8b5b0ecc6444341868225222aed10d1a964ce2263c383174e0b5c21184c309a5117e0ca824f08bd10b605a842c897f10a40b0429185223c82249c4c3006d117e8698391032a1c7c30c8495047219cc22f855f0aba4ce222fc0b906a2117c26293ed09264c1222fc461092a0e5c05c838906a2063c214945d263212fc22f85d90d7e437483f86151afe39e222fc67f08be40d46fa901b204a28cc1f98d6301de16b224ac0b90712254479080bb268206f41468291255e04ac17a84d7281e136a02ac4c52106015498f8f0f0f321d3c0be8291098d124e2498495206919ce3438bdc8a37146c88b466b8ce6123433547818aee36621d2c16f1fed08063b58387074a494c7af8f5b04021d7a362c499093e4c622aec13d1a823ee21cbc0351bc10bfe11c895285af44444704285a0f244520cad0d3072223440ca82851622386a142c285032a234438590d307221c8c7ae88e5104e1abc16b82ff14d60e5c2cf8a9a872f1abc8328d0285ff1c2c8698fd512aa167c55542d78d5e1c2c39188e5104e3d7409e857900c613143bd82d714d62bdc2d08bfb17ea105c73242d78d5e2be42d08be306be306a142c19511a21c2c86983910d121c8c70d88e511c6209c40f86af05fe2c5c4aa82d7050a2c641c6947120e20d7ca8a8786850b065486983910d122344385872311ca1abc17f8b1712aa0b5c40b88e30b863f441428b1d1cca17f461b42858e161c8c471881f11ca209c1c6947120e242349878787050a03f440287e5096d0b5e8698b1316463f4416b42ff8e161c8c4728827098a1dec17f855d163a3e5c73242ff96260b5e1af8b26832b234438590d30e460e440ca8afb072e1abc17f8b1105ad0e5e475878911ca229c03184c50ef61abc3628417163e0e5c2d08bae8d8b131487693ed27f6141c08486d50d623a7c3c086a50b7a1b1257dc19521a60e443578c9d16021cfc78582ffa86a2c0a0cad0d311a20e4417f870b0e46239441386af15f634444aa859f17162e541c6819514412bee385872311ca209c0318af90b422e342ae8b9695f31abc57bcf9718890bfe468870b21a60e4457d8af90e461abc3a088e51a06209c2ae8b031fa20bfa468d0d311a20e4457b86af0c1e2c4611c8b0987020a4c19580b70162184c04c8f87185633745f686c3097e1a9257bc8d121a61abc57b8b091622167c5878bb71fa20d7c5e84b119612433c5be88d09613434c4688af70d5e0e4403184c50ef62c242d08bb906be2f5a584c8d10d5e308a57bc6af21a62c243a08b1116fa2c3c7e88af696fb1abc7074b11a1a60e44262877b15ef0d7c58848d1a1a60e4438086af15ee2df42ec8c9d11a231547668b8295ef2bdc3a08b8518aa2e0c4aa88f502da1b8c468917306ca0a0492c4b8580c63f1c5c2511386563b2405b8f86a2230a5c6154c5595ee167c5c14b8595ee192c5c24b178e7e2c5a583c38b1e6d0bfe688870115f22bdc5808b0715fe0bfc62a4f0b9a062bda587cb0f0b424442579caf30b423c2a888c59d1619441e29594b4907f0c041d9930c8b674f1444e85b287631da41b6871b0d861d74a0f85b907611c1637f883d107e1c144514c23988a308c6564ec9a61a3b241ed5105965e2c2a707cc45195a0a0c6b44d6d91da159c7074c458dfe311436f86dd278530de6b68c3697eb373c5fa4cad995a1b7437394d29e471da4a084edd88663b72556c233155939ee95d8e7a82bf0c140af47f58c221fd22c5c6f70b15184e3098f2284d30c1413446498e3a1922783c73f1e0d081e0678206966b035c59a47ff87121ffa775c0571dd50fb61d583ec9ae31abc6b850fd89fe4c7a825d3cb19021c6c1d583850ed652749a18301073e0a2c66f90091f77095c1364cb383861702493c293124e32ca79bc6bf00dd382e2ff86ad1c152d9679b8ade85af0b5c7dd895491b7412c5b24377a1aa3312136c30111b60dda131c26304d9385607a8e1493fb1c2438389fca1d7110469d8d28a1cb099c1a44e8f8dee3a3c2a14a1b8dee286a7f1cfe30a79437600f814917dd1fd618187f4a1af4bf48de833e87d30eac38d83e8a19f1cfc3a08bb683773e1c82280370a7606ea319c6770c653ed65d1816d15fd2c5e3a08b1686b70e04149835a85df0afc1e082ee8e0b1b746474263a75a098c7da465b8e0a50f22a7c64f0cb6153a0afc71b02bd153e2a784a90181164695785912609432638491f89373495c4dc451f80a2147a860c1f31b69036e04e8099019e036ca6b50b18d7e038a851d2690d85425e1dd83b09373486c4dc4ee38bba410c1dc89ba82bf0eec0af83489a9b3b8c0604bf197e229a269dc4411a7609d46a647b18c1a1ec2849c60d0d7e23fc8618e30818f031ca6646c5852a03aa361c6c50d8603aa7cdc7190d7e3cbc3af8f9b247108d611a8f40a11b1c2c17f93baa0ff1afc4e2c9c528bd3f467e883909e03) (ReplayFast.packedGroup 6 0x1c0499b46358fbe03e42e882eb03f9186e2878be28b9b1c6c6cd8e568b9706fc1408e4e8b2302ec17184c28a670bec39390811c723832261c4c30b9e172c46244c38e8a31bc2e690f886cb209440a917305f60e2479080bb05020b8c1b28de702d607b440744bb8e2a1cda179c2f3175a278209dce0707be1f4c8c6813a884b12ec5ae825a88271aac61f43d99c0e17ac2f092cd07b10b3e7ff8cc51ba90a46300903c84cb428c3654179a10605e49a08389101e04ac04d90d30172099479093e91dc646ac3d68e7b10450996132817926820e24407812b0522026c05c82cf1dc610943d6945d1d620dcc716935e859f05e49a08389101e04ac148809b21a602ec1678fdd20de18d42128037051e130a167c0bb059e0e240bc880f268204ac132829121a605fc2c8934a84cb05e49a08389101e04ac04d86f30dea1bc46e08413122e18d4394842b04c9130e8d588228827104c0bc93410712203c0958291013602e477184250f5a51742618e2d1045130e0bc93410712203c095809b1dc64fac394824508261bc46e086f50de60a2c0bb8cf704cb099434244138de2370437a817926820e24407812b0136434c05c8f2127d2091477191ab0c361eb49578de1104505e60bc8413028e0a4626186071b8249a47718291006d130e21284c2882705e49348c0882fb0e446108bdf071a2ffa0bcc179071242444a64179a1a602e41c48e212846360c3a5841309921b146db891f27a2308c299817d257a05e40df87530d7a0844096866727d1247e98c90d30c5a2542362d0d31c42247c95e8d868827434ca118d83017200d4019802327d61094209861b1f9e3a0c362853c9b074c140898d829b0f3b8c4a84d83a60a51742158520834707cc42287dd07923a6c0d14d758a564a644b588369a170e2c6154d0986ae1312682c38d01c3038409e8825102a205c8b9883d1f6e496a070c0b907124d040df81ed01c133de724842d0c3533d607b913899e33f0c7fd82791b05336632982df274511062208d2c99af0fd41cd91a10149334e010929e900f15f44034cbd82923f924aac6ff12a932ee3848ab692ab1d1c773895499730bdc11747398e2a1ce21adc60706b609425d6ce1f1bf1249e95d892694030e447a18cc8925b186406045578dfa10fe1478c1a81930324784852b0de6280433c892d087e08341ef876d0ae2350c39d85450aae42bc8218435175a07747f2834d0df61bcc87245578ae21bcc3b6873b0a5e43d406091bd19be0d3418a8d871976334c2ab8cbd08d232e2669cd0b08d234122abccd308d233dc2ab8cd899a7334c2ab8cf0997735d46c18d09197633d466b854b032e29126c3cd871cd2399c6fe846d1bf539a6793846d1e55399e734846d1de2155c7334e699df6155c73a4d8788ea11ac6fe8f291de639a42abc5572482450221fca010cf224b40648d870a8a15c439a843f1afe3af26c3cf090df614d47858e1f1b0e343411787fe9e173c247858fe512a2089c9f4492d8a5a1bec379892d2196140487a94229e1701841c482b69403338437990ef0a5a14ac37d86f70a6a15cc739942307f6518a064cf09019214d470040c98a5a1bcc37b94670cea3d4c29786fb0a8a03245004f098de6033c06c8db30cea53926d9c01d005a092406d455987d60db42ac80ea8b1700747fe42378ade1da4214910d0a3217e433793390e96058437d85f11b663dc42698105248e0a947f2858b00e608da771c247048a00da76aced500f936865348a571b42294a766cff91af609e47e04eb7918e2a92334c0f70105095e16f8fbd04ae194c19186689d5b01b404b84e710b135863148c7c87c7112c1f14d5b8132027c26b4d019ab635842be8d009d13158c7444d7d8d5e40021d1c381193a181c6be82931b82184c6158f8713be540c83b83a28d231aac36a902b0d21332e3818cca9d5715bc99c4e9f9a4648aa74ac0d501a60ef26f4c651271534ee86983909a53137c866436f86de4d7a675c84708f9339e8a588550aaa13b46f484b099cb010403e949701ee3cea220cceb0882339413a8d3b0a96339a672cd290a963392220c44104f609e47554d4183ba077c72b4b9d88222e72675cd410a963ab475b8cea9ccb266c5634e4da6da0b4c8cf4e29a4ee42e475343e399b60f8c75d4e1f81d24782707c6bd01ca46726f0c2d3045d35fea118e129a970b4c66d4d419a763dda4bcc91f0f6d0b7616e897919b534fe22e845b01ae38a2688c8c308b5340e48590608d3f1a7c1584ca98e360eac86b93ca8c6f10cc31b44c58de61312644cfa109da3ea257ec08921322bf239cc6750e7131563058c1b1d251fd614787f4986f4dac99f8cda86eb4eb49b5837498474f4401b8247122d10e612384391ca5182e30582450c69306e37b8dc11fc92f5e38d862717ad2fd638d8bf497f72684784912309a52fd64f3878712252fb639088eb0f123eca5f1c41720d50496112812497bb15442a14437884a10dc8204bd7887214d421388a497a30e047a24bb9847212525dbc5a10b3a05ca5d7c4292632517428389ae974f08f474a4b1d963a29b21f4c38507d12e5e3578c8a86831bec181830512d614fc1a0814a971b1934a4348c382ea230a5c5c0310606387a5c2c16d291d2df60ba8c40966f1d0439e8aa2964f2b1c2ce8ac4898b1bdc37d934e815f035403180af098a)))) (q (q (ReplayFast.packedGroup 6 0x15e423e8fa2817f34d427588fd0cd2376c0839322800713c46ed80a71f4a041c7ca88c5014e3e940ad8fa109c213c46ed80c71f4e088c69a81051e6a041c7ca80bf09d6037c907866900061e9c03381c9187a18d206fc0a71f4a13c46ed80c71f4e041479a85d1020e3e5405f80ed0f2e1f943ad80df1f39056e0ad8f9f01ae101486584ad89063eaa0adc0c71f4e088c69a84f11bb6041479a80a71f4a17440838f95017e13ac20b815b19ca1e6c43b86d11a523eb47d1840d217249b432884ac89e3088c226cd3509d64eca1fec4df1f450dae4a88e3c8447029c7d2836b1f4204347ca86d11f5a088c7d5436b814e3e94270810b1e6a040c6ed80c71f4e02fc27580d3133221cc438916710ce1e7c1fb8e3d06d60024223854b09e10dae0818ddb02163cd41fb8e3d01da034c052844d031e064c2bc810f86d63c42063c0bf018e3e841fe8ddb0f1a029c7d2810d1f2a231403680a71f4a13843d3810b1e6a04347ca8091187a1e740878faa8f4324b420e478d87fa376c0538fa5018e3e8405f84eb01ae03540678d350b563cd48038fab0f1a1e8434e8f9e8f4308e406780d701aa3cd48038f95014e3e9401d84eb07e6234c3d09167109e24141e5841d0da21c347cc933d27091e367ca8f6b066a46c4692469d893218b406045ab9bb634d401d80a71f4a138427580ed17421e8443488730a26170c86a8579089b03b406983f7014a24443c643fd818e02fc27580ed020634d40ad8f9f07fa01f401e880e87fb1e4405f80c7020a056c7cf8f35020e3e540538fa51f42138403684eb0da23eb47d584990f4e0f9e1c583c1187a0f9c4ea415b820a3cd40838f95020634d40538fa51f42138403684eb01da035c06a804125b601f431c87910f2a211c3688fad0eb61b2c7ce86890392559c8908f930d3a3e8a063c0bf01ae3eac2468eff24d502fe0538fa501ae3ea405f85c51f4e031c7d08fab091a37a422e8c0f2185031e7d480d301aa035c0538fa50b923cd47fa8ddb021634d401d806702223e542e28fa709c613ac07688d30f42459c3ca80c711f60cd417387850b5624142268f9f0c7218b424c8680817f3ea405f8fa10162376c0ad8f350216308a1cdd1b91d71056e048806d014e3e9427184eb01da056c00b91de82b725340538fa509c613ac0ad8d35021a3e5415f82bb1f3a3e4c5ff887310e2459c433879f07fa3e8c1fc8401073612cc2aa8f110af23ae41b8818c87fb03b46928f6b044e0ff41b88c210151310e29d8f9e929b3eb44a68f95021a308e0ad8d34974313ac5bbc79511f9253605386d11f4923163688fac866b34d44f783351ed502fe7d488c5017e3e8c4a68ddb020e2ddc7ca494d9f52231405f8fa309d62e843d0879516ee3e54086894c97433ea446280bf1f461034067815b1a6a04340858f951e6a0b0415d8fad1f261a7486f8d2507ee3dac71e91db044e2e820adc0a71f4a138c27580ed24ce056a610c1931e21056e27588fc817f029c7d284e309d62ffc43988710f2a213c433879f017e3e54083810d129a376a05fc4eb014e3e9415f82c105763e747d68f93017e376c6108f9f04ba031c0ad8d34984311f468b85790afa063c6218f10818f4c4c47d40bf820634d47d58fad09d6029c7d2825d1f3e010405f83f52242107413d80c697ff13ac0538fa501da144a462c0a71f4a3ea44628ddb0206041c0828d351f2a2ffc3688b771f5a3eac7d1825d1a523e7a5ffcd351e6a029c7d284eb01da2f8e033887310de1e5400b800300f92dde0538fa50da23eb4a128faa918b029c7d28fa909c613ac0768091118a3ae403481d5212923160538fa51f52138c0768b771e6a042c69a8067118a2f7e6d48cf31e212dde04880a71f4a3ea427184eb118a005c0008b771c2a3e8a5bbc0671a6a42e42488faa918b13ac0538fa501da477a275c0a71f4a035c23084eb1f4e11bc2348f9f248a3e823d6c0691d711e3671e89511f4513ae7d584eb08c237a427580d71f5a1e349798f9e8f1b029c7d284711a6a04343b7c6d11f2913ae23080a71f4a36ec7d0846328023e7a221c78d0f55043e69290e31ed5029e07681150212044c0878f951bb63cd469a80910076019c2758fad014e1dbc03e8b771ed61eb45ae93131abe2f7c7d093e5118a110c3cf8f9309960aec7d184e70f552f7e2758fad022a3e540878d350212376c0538b77262600ec076807d08c237a25d6cde91f552d76239846d1f3e3eac12e8fa093af0fdc71e4951831e064c788812b13ad247e67e8f108fe71e7c1fb47ad839607247d487a78eb63e72278d1751d7113ae0878d350212376c01d80ed0f5a13ac9f280a700f913ae48f8fa709e23ea43d68f9f022a3e540848ddb01ae034c24390cb0fe642e41f885791f4613ac259886d0f4e4b2a278c1131e6a072c0848ddb021e34d427881151f2a0b043d68f9f00ce4b724a6c8fd1a69247e08781091bb6044c79a87ad1f3e34d401d8473241e029e3c9879f021e34d40848ddb007603b4053491786e23e4a3d6c1151f2a0b040878d3500ce04246ed803b0122044c79a80ed08fe3e8427787ad1f4e11b490787910f1a21923d6c47f1f4213bc08a8f950582043c69a80670212376c04881131e6a03b43d687ab0f3e23161fb880f8a7638f23d6c1131e6a1e360e281c70e533c44362ccf31d711af63c68ff08ccf) (q (ReplayFast.packedGroup 6 0x4ccc2488fa1094613ac21d8dda8923124469a94970f3621dc24d8d291f4626843288fad09ca433221dc41908524ccc7cf8fab08c23e9c19f8fa508763e842488d35292e1e5c440849b0ad110ee2148f9f08c210647d3833f1f4a10ec48284a710b622042b485d10b8a3cd47d481df03624ec2275c905008e2382251c5470a963ea48e08eb8893717442e28f3521ce3ea220cc33f1f4a000429d8f9f093610648e68d348833106402094970f262134833810d1f41126e19f8fa50a763e7c20c8001283a34d402094970f262134833841b1f420fd4226d0b91f451066000846308e23e8400c8d3487e300048e64373a92e0fd4a39433f86e60cfc7d0929907cf55ec7d5433f86e64a647d383e71e6a11347cf933308ca0fcc1e983f11f5214542e081c303d607940f4833f1e223ae4091854b02ae1efc3e3884d1106106422f856a893311b424c444d886610a41b98fa7000203047d5846d213234d21f3c373089a10a421983e68933528c47e43e79f4e422c1f38d34889b3e9c7cf9333215e0d9c8dc8fa91e223ae42a48d970ba90dce479853b1a6a3e7c0208373089a3e849f2906710a61e6c47e807d1bb603e44008f94889b121c27a8e1286e73e7c4798d3500020dcc79a43f1a4a23e842328ab70a96151c75c8fa903d245b21f3c46d01810dce07b837307ce3c549f243e781ee0dcc020807d0f262134833841b1f420fc4928437380821184243807d20b23e821b7d0d31afd0dae23f8fa0866b473c79a42ef829604bc29e42339f4e07ee24f8faa830b3e94a1984a31f5505a6869820c82b713fc087c6b91f5904362468faa820f430c7d5410389323eaa06fd2b51d7102a600090a6814f000494a92571f3e3c4471e8191237a3ea400384610942123c7d28c8901fe172405f800fa436376a003c0010119000e29d8f9f007601dc23093e508e242e47d2925119e63e8c0ba8f11031e335a000c00f1bb6040c69a8067020e3e540008fa901be3cd40e580a71f4a172400384e3000613ac07680d301523e4c15189ef0cd20bbc3c887971f3a1f941b781fd1e220ba46d440a980ce072c2e484e3124236543f2879503fa0bac334400f80023ea406f8f35014e3e942e484e309d603b428988710f3e02a40078e3d01be3cd400380d3031e064c087400f814e3e940008fa901be3cd42e484e309d603b40218199236a0292003c0010af24c5c003818f014e3e940008fa909c6000c06981371b4a06147ce837303ae3e4c0078ddb0206041c0828d351f2a3cd449085c907821f94765400f8006001c0c7813701a606141b98da51f3a260c0008fa903ae003c69a810b1e6a06640868e3c801f029c7d280011f52138c076806727bd001e0038ddb001e3cd40858d3509d633fa063c133256902fe8da8d16801f00047d481cb014e3e942e480ed03f200047d481cb014e3e942e484e30b5d001e0538fa500023ea4271800301da040c08381051a6a3e5479a8067000e05a47ce83c1057e30bc5ef87de800f029c7d280011f52041479a85c9020e3e540818d3509d603b406b8eb9096e1f8c3ef879519ce339405f8fa10da23e7c95586511f59000600184eb014e3e9407680df1e6a08a40008f9f000e34d467280410f221e4c3cb87c90f3e1f940638f11001e345c8bc81f91bb6170c08390d51f2a15e41e081731f3a048c0ad400f83f6376c06f8f35018e3c440c88e3d00ae000c096800f0295031e0008f9f09d6029c06f80071a6a33943c88847001e000c7d280d3026e061c67e80c683f700047cf84eb014e037c0038d3519ca1e44423800f1e6a000c7d280d303260dac7888fa3026e061c2bc847c800f003c06f8f350006034c0818ddb000e064c0cc8f111c7a53ec086c0511935003e0c780011f3e029c7d2800f1a6a341c0568dda801f063c003c0011f3e000c06f8f3504521be437a80a71f4a03b4069810d02063e546ed80471a2e1e8c3f286d11f5a1d6c7ce83c1057e07ec2868ee10f5a1e12000c00301be3cd411484eb014e3e94076800f1a6a04340818f951bb602440008fa7197e126c7d0806d09c2001c0228e3d008602943ce83e710ca3e741608334808b126c9fc40078332203a000c00f1a6a040c6ed810d1f2a000c06f8f35045213ac0538fa501da034c2e88045031e064c1b58f111f4653ec26f8e1506b20dcc0008007131e3e4a022c00f1a6a000c06f8f350452029c7d28a130fce21dc1198045080a26647d04233814e3e9406f8f35000608a42e8800f1a6a040c6a48dda845307240e38f9d02b705a475c40458206376c00186f50df6033c02280431ed638f409688e8801f037c79a80a71f4a035c069807702b63ae40e3800f1f4e17441148fa1080a432c24180bf0f2e1e6c3f288771a6e08cc7d1836b099e376a1b5c19906d508ce0538fa509be2ffa114c54b0a99088e47b8f10801f037c79a815b1d72071c03b80670006029c7d280ed197e3e8427085ab020e016c7ca82290f2a36547c982330446025c0498fa31e2204dc007422380ee037c79a8cbf1f4216ac0838f9500ce056c75c81c7014e3e94270805b04521e541118f9d00360cd63ad8fac845301dc00180a71f4a0cd405f822926ad088e03b80df1e6a32fc7d085ab020e3e540538fa509c2019c2758c3d0f220cd434e80be82b7000c09991bc81bf035c06a80d31fea376c085844c818f) (ReplayFast.packedGroup 6 0x4b4097812b1e2200fc1f88d35008201147d2804701021e448a5885d0a321242023c4f509124312022c3f11a6a000c00c8fa100123e7c02284e50cc23eb201fc12f025a00cc00c8fa100123e7c01d8fa708c211bc01f400380123e7c01d8fa70002000c23084730875000e00180a91e22011c0c98d3500a2052a0c9cf3500123e7c001833f0b86020c3cb87e5112648646ed404780123e7c01d833f0002064c7d485e703be17947d291cf1a6a011c0228ddb09ca3eb49238cc516223baa0c9c0a91e2200ec7d3833f0b8615246a38da68153002401d80a926660d9a054c0a91f5200ec7d3854900323e840048f9f067e170c0008f350be6064c69a80830f2e22042b4419380a24a32054c0090076000c66f853c81070104907401980123e7c01d8fa700060cfc2e184650a7a04bc00c8eb90a963a9443e88552296339c200885d1f52247c7d14019801200ec29e812f1f3e0fcc7d3846523723cd41e991bd1f51002601d8fa700123e840418fa509a2376c0548fa3003234d425184988033020c00c40a981063e940048fa100763e9c8458d3508da020c7d2908b1a6a13446ed80091f4223f43cb87e5110200ec7d38003067e170c75285691d72151c09491b91f5233f405440838012020a054cf1111263cd2041cfa100763e9c234833f0b86020c69a80fb015221cc3ca887f1f563f142b68f6b0e3e18b42148686815303ec01d8fa708d2138419f85c30a25020e7d0803b1f4e11a42518ab7093a3eaa004c05f000200240548d348013002423f8fa4801300246ed804780763e9c23a93b2801300ec7d384d1099e3e947d184df032634d407d8475008e21cc438879510ce3f1403e80831ed6002415482a3096a4c8c12e89608327017c00080a9890a0222023c4d11f4a00ec7d3833f0b8603ec23a81fe807f3e947d584f5218900ee01f8ddb0002473469a803b08c24eca01dc03b1f4642e4023403b80763e9400091cd1a6a137c0d8403b80020cfc00191cd1a6a00fc6ed803b008e170c2f585dd0bd2121c79a8fa90396352498a81931e2242e4928812b081e062a01fc001067e473469a80a91ed600fc1028fa50bd617742668e251e6a3ea47d182ab054a03dc0e584e9012e3e547c982bb198d081619f80470a0e15bc29d87ce81530cfc00091cd1a6a0ab40548e251f523e9427181b0808f00048e68d351f42011c7d284e10363011462140a98bbe491a023cc43067e17ac79a85dd1f5200048e68d3501ee3e84233804100fa1e446738eb90252462c1b68162808b0cfc2e1949723a24332001c33f0b86063c0018ddb00ae06c40d58f351e2207140228f9f008e3e9407f81f90fc61e54a4b80a91a69011e0228f9f0006376c0d88f3503563c440e281b7067e063c2e182051a6a010407b81f90fc61e5403e8473008d08160018ddb00ae000494688f31f4e01147cf80031bb606ac78881b7067e3e8423284cd0a323e8c8478fa90b2e151c76d40458006376c2688044810b422c69a40479c4a3e9a022c0031bb606c479a81ab1e220714049818f067e170c7d280ff03f21f8c3ca80471f4201b42709139008a34d46dd86691f8a0b9c22640459f4a011c7d084e10006376c0d88f35067e170c0c780ff000201147d384690109011e00080472a4634d2023c0031bb606c479a81ab1e22071419f85c3031e3e9407f81f90fc61e540db8077008e19a47e28f6b1c860aa49918483254107fe26783fd0a25011e19a8fa48007063c0018f9f008e34d40ff8f35040a3e94275833588ea0cd2102c0471a6a000c7cf8205066b14ec7d34205831e11fc7d0846d19fd07fe02380031f3e063c19f81a503fe0814788839b039a0cd42f285eb1f523e9c6d387bf0f963ba42be84cb1f450cd669a80ef00ce02447d28fab088e0cd427084df1f423e8c24190b8888f34d4077879d26e90cd60e6914b0f9221948a0936f05720e5418a8359077a3e72023c335088e3e9419f80031f3e011c00080451f4e063c2e181ed0be613c47d0846909c2021600a80851d7100560e384b70a9600543ef44f1890a4982223c0030367422c7cf404781ea00668458fa48007000c07780f1066a34d2001c18f067e170c00081b31f4e000c75c804711e60064a0e8fa51f42118427080be808f011c0c785c31a6a341c7d285eb088d000e0d98fa7067e063c2e18001025246f47d480851a6a341c7d285eb1e6a072c0fc87e30f2a000c47e41b3800206cc75c84f10a1a3c4419f85c308e623f43cb87e5112646e479a450d810a34d2278c1a51e6a06cc75c8047031e0cfc2e180a50f461f940fc81c924ca3e72223cf3524de12da0d9c047031e0cfc2e180a50f461f9425b81b31e69055e15c80ea810334d404088fd2646377c1548dda802b21548a58447002a055a275c0ff00764a5a24dc1cb01fe21cc43a8be30f2a1f9447e80831f8a3b2c6ed82e5089b3dac1548f948877507469a441987f23ab475084b505721ae43448fad0eb6402219fc33f1f4a10647d3843b09d6113455d44918a92126a226c4911f421134202833f1f4a10647d3843b0b8a126e92f8fa8889b13c469a833f1f4a10647d3843b09223e847cf93330936525c3cd88771a521132278c43b00025072275c00108de11d47cf8fab1a6a14e457e449188323e9c19f8fa508d210ec2518ab6887710647d3833f1f4a11847d584291f3e))) (q (ReplayFast.packedGroup 6 0x38f402580071f460ae435c8fad0a0a1b2c34480c10c3247ca0a0cf9f001e001c7d180091f42139c0018e3d0b8617747d280ff0032144c69a88710f3e0fdc086d4331bb5028e00780071f4600247d083f910ae028642680031c7a012c3d04081909a1e82007c103001e040c7cf80071f46170c2ee8fa5003234d42528faa801f07ec7cf8461000e3e8c0048fa107f2139c7d280ff1f56129469a949725b61e443ca863910aa211c23e84b50af21acc7d687550e9e141465984188013043428090cb081e000c65f8542800f000c71e8007001e3cd40048ddb03320cd4ada80091bb6003c79a80031c7a066419a80a11f3e012c0038a331a6a4f940514009899a3e940078f3500123ea42e484e302823e8407f8007010242e4289848f093634d2004c1411f42003c79a8007000638f485c800908c2123c24689a11e2234d447b857911fe437a0a0c00f1e6a13347d280031c7a02847cf8c97193205c47888093023a07140c8814102b605bc04f8001057203ac0f58f9d13060afc14f8f948283118c27083f300da03fc025886510b244f489c87b51096459c2e78141083a0f2c11d8d7c82e3056c0038171035e1d2c2ef815c82e305bc000809f02b60794075858f19fa33e41da818082b713347d280a11f3e118c270800f1e6a03fc0018e3d1f52056c0e585c903f2144c0c888731e22459c020890482df13347d280a11f3e118c270800f1e6a03fc0018e3d09fa12f47d4815b039617240fc8513031e06444378f1119ce386475c415b81423e7c00387e30f2a525c69a815b144a3e820adc7df010202847cf87e30f2a525c69a91671f52003c79a8007000624140208ce7014f029c75c408181423e7c230846321723e82007c0811bb613340038fa5001e3e8408690b8827715e4264400f81423e7c0078d35292e1e4442a879501f6019c00083cb02763ae402381db02ce3c44049815b03a2073c7d48f9d077205ba0adc4e1013e000442c82b902b603aa09dc4e1000e037c0508f9f001e34d4a4b879122961e5407d8067000212c47d485e102ba05bc78882b90126073442c40df800638f408c811b01bd003e00780818142001c0018e3d01023c440cb8335146604ec23090b927c904ee0018007014238f40408f11032e0cd45198d351f3e012c05140818122001c0018e3d008e3ae408d824d1f520754040891b05720e6c7d08c890aaa454c07780f31a6a3e5407ac1451f55020600380471d7209347d481d5000638f408d8069012202847cf804b00023e9407a813b09c63e8427d90b90fa61184247848d0572449c040413b88c6138409bc4b10aaa1f1c42f92728143001c0018e3d099e376c16c8fa109963e9419a80f50332065c79a8f11214a34d46dd8ed50f22011c75c8ce7049a3ea2023c1312569006e4278873133100463618fd8800f001c6ed80031e25001e0018e3d0142010c0038f3501e206640c98fa900223c4400d8eb910f6170c0ae401b8b1e081410e4011800e3cd40c98fa9000638f40cc83351f4e06c40f480110f72011a008c7e30035001e7d380071a6a04dc7d0846d11fa084c00384af07ce3ea42c790af095e001c1f38fa90b1e34d47d381371f4211b427e80ef1f4a0cd40c7821d215a004475c4137895e001c1f38fa903be00040b784fd1a6a027c001840d02e23c442c79511042e0cd40c79077030e062400f8137052a1a8409d4171800638f40cb817105cd001e003840d2112001c05484fb01423e9c0018e3d1f4a0cd40c781971e220fc475c90b904e63ea42c78161215909ce07a84e30a920a8a054c0012a45001e003800308c202a4265854481533e847d380031c7a3e9419a80f5031e065c78883f11d7200441398fa90b8a02a2008c54b09c2000c71e80010b8602a47d4858f02de179c67c82b90022074c3a583691f3902a627081d501510fc610e90b3143e42aa0c9c4af07ce000c71e8fa701e2072c0cc85c7066a07e426587e31f3e459c2ea819287cf34d40778fa71f46000c71e8d35007a0f9c7d284750b8a138c933807c8447000c71e81db03c2088c79a43e79a6a132c7d380031c7a00f47cf847300fa1e4442a85d51f420e6e20683e686cf000c71e803d09e613d47d18fa108da151c19fd4a300f90cd60018e3d066a3e9407a80031c7a010c8f143358236047439442e7800638f402180a28427084c78842d9890242e2151c091000638f4000811b03aa454c9c182b90f7e1f4c3cf83f71e69084e3c9879f000638f40cb8d52840b542c0c64173800638f408d819900861ef4a2a4047800638f40c8811d26ce011a096c3f71bb5006e000907509e6000c71e87cd244e006c7ca900f05a6199200dc0031c7a04740e287cd02e615e40009075040a3eb407e812d03f23e7416c82131f4e006c7d0840d090e437c9b1860d2571006e0e2809300da13bc00d42138b8613cc2e385c11f51081616a82e11f2a04b47ce41b1800638f40d88d3501ee084c02341b180063ae471e811d21163e7c9b387b5229645640c9d5631f4104b607e91fe8153046c487404789963e7a022c5d5202e4d9a020c5550d8900ee247808c8033525c8e88d28801342e44d09511091a23fa001c33f0076000c75c80092372180a004c0191f4213d402090cb00323e84004803b1aa9010600c8fa1007f12247d5400380323e840048f9f00763e9c19f80030066) (q (ReplayFast.packedGroup 6 0x94230848b09423e841e98fa6804b004c75c80031c7a009408c811d28763c42012c0131d72013c7ca909b1ed6031405e800f1f3e00240e580071f46000c71e8001004a3e4c4c182c704323e747d6804d2452242c3f2809b0132170c6e381f8804b004c75c804f1f2a0ae40078f9f0012000c71e809d004a3eb41668f9d03ce23c47d08069008a03d47d34069800638f40cc8014804b001c7d1800909d2000c71e8025121607842e18f110322201a027c001057e0aec1608f9d1f263eb404e92288027003c7cf80031c7a0024a2a80131a6a05cc6ed9433000638f408d80071f4613a4230848b026e3e82009d0c70f2e45543f180bd0572000c71e800f1f3e012c00481cb000201dc03e807b27ca118427a85210b8601a40fe400f8012072c0018e3d001e01c475c808328aa455486387e30f2e004c15c80bd03ee0efc8458d35009e01ea009c00900e23ae404180031c7a046c0098461000e3e8c27481cb012e454c4d580f71f2a53d469a40838aaa0daa038c01308c2003c0038fa3001213a40e58097211634d403380f700e23c4404d81e11f5602147d3847f01063e842bc83f91c3206340448cf51d5a169c8b3844f0c721a1439794188113026c00082b901d613e47d682cd058e245c7ce408581ee019c0038fa3001213a40e580970002171c1b3815719e9020e23f8fa1211601c478881ed0106001c7d1908b1a6a03dc033800909d2072c04b9580810704c40f0809b0006000415c80eb09f23eb416082cd058e3e547ce8f93255e4e541c3829f038101c669a80f7000638f4033800f000e3e8c00484e90396025c2be8dad05da450c3e487af0fbe0ae40fb8069877e013e17292af1f29004e00780131e22026c02781e1010a001c7d1800909d2072c0018e3d0002019c01e80f700fa1e443cb8855108e04e43f282b903f203ac27c84f51f5a3e841fc84011d42169c35d84b8809f00240018e3d1d72422c69a803d01ee01f43c88ce706d5004e00480071f46000c71e857d11ee0212007c0031c7a06642688dda8013001c7d18fa90012139c26f8fa11f4a01c418f8f9e8017000c71e8eb9023650cc6608dda801300247d4800b0026003c7d2401381423eb40048fa700162d7469a81b301423eb40048fa7001611842328bad1f41002e0098f9d0392001c7d18097000638f40058d35007a03dc907810d0f260afc4c1879f1f2a047c00ac29f1bb5002e0508fad00263e747d480010112002c02782bf13063e546628015078e3eaa00ac0031c7a3ea40508fad0002004c7ce80890016013c4c18cc503ca3c440c8811d03d23ae40e480091f4e3e942e883ad002a3e7c2788fa080173ea4034800b00da3ae47d084f101063e7a044c009000603c46ed93392865013e7d480a11f5a14140098f9d039200247d380071f46025c0018e3d000221643d58865109e1e7c3ef811f1bb60264027812d03223c440f280eb05aa3e541e081fd0b8617440448fa5210e125c7d081511f3d04b60e480071f46025c3d5879f10ca1f7c08f8ddb1426061208fc00313ad0436033811e814302846ed8141000638f407880711f3e004c7ce82cd03923ea40038fa3012e0c7c7d0806d0fe61eaa050c0711f3e00247d480a1001e0432050c0131f3a0b340e480071f46025c0018e3d014234d4033803d01ee047e893920e814301c47cf80131f3a0b340048fa71f5213c47d0806d014204362688fa48143001c7d1809701fe1744810887703fd020e0038fa307ea000c71e804b0836212c42888470f7612cc0a18579031e064470c8f1080e3002400191b68037019c23980f7224e020a009c0091f4e001c7d180031c7a01c47cf804b07ea004c69a847328e6020a009c0031c7a3ea400080131f5a200c7f78ddb0136330408e8f108027000c71e80711f3e012c7d481eb0002006c27b8fff1f2607b416380131fd2026c04c8f11037237246ed8907298d004e0038fa31f261a347cf8f951f5645747b5934d101221b400940718036021400d80091f4e01c4236836a80e303dc0018e3d007a006c90787930f3e13449728dda803700247d38fa9000e3e8c0018e3d00023e940a08ddb01323fbc7d6801b1a6a00f423a920f0f221b448bf8f95053e0aa47c98f6b0432418a00dc1411bb600247d38fa51f52000c71e80711f4202847cf801b02a102867d5849d02820432038c00101323fbc7d681eb0a0203ac169876e801f3e9c230846f08d23e7c9308fa080133ea4004800f014201c40a0810d1b7501c67d4800f000201c2050cfa9000638f4050815b1a6a00f407b807d0f261e7c08f84d10259047e0018e3d1f52056c69a803d01ee01f43c887c92296001c7d180091f42139c03680970282376c08f8eb90236071c0aa886502de07940f58f111f3a0e54913411f9f5202840a08ddb00b602640078ab700123e840038fa309ce0fe40018e3d02b634d401e80f700fa1e4442a84490e1a01b42af80970002325c64c81e902de071411481c91e223e7409893491fde0cec7d684090c7600dc10a8773023e0484377852882df02640038fa309ce0fe442a844900da025c0008865057203ac282810e82b70284007800129e505060018e3d03320cd2051c0f101ee2ce46ed40a18002028427b800f02821482050c0071f4600247d084e707f2003c7cf80a10146112403680971f4a03fc22186390006) (ReplayFast.packedGroup 6 0x4012401580da001c7d18097000638f408d83f900921ddc10a80091e6a077c2738867096a1a24488857908c2000400a8f9d03a6005c00d8025841e33b42f08fa508d23e9a00dc0031c7a01243cf80091e6a063c0d380ab1bb5005e1df839906b2269c9da401586e24dfa007c0071f463e8475c8013080211841fc84e70016000c71e811b00da002479a809700024e0c0ac84b110ba52640e183151f523c447ce857f1ed6012400784b510d21de410c8f93268e40a41b883d5079e0f5c2de8189036a0ada007c00101363fbc0048f35000e1a240074013800638f408d80071f460fe427380091e6a000442b885b10ce431c25a815909622174a4c8689062a3ea47888f9d01363fbc007d3e3065a4d1c1b883d70eb208d2005ceb91f42001c7d180031c7a34d401e800f0026002c2004013801e000c71e8d351d72046c0038fa31f420fe427380091e6a025c2308dbb08da3e9c7d583391f5a004c7d481d509621efc3e3886710be12d422793e30d76454c07c80ef002a3e52009c009213e3cd2007c00f1a6a3ae47d080091e6a15542a58fa91f4e004c230909f1b75004e0048f350bc2077c0018e3d007a001c7d18fa107f2139c00b8fa501f601f43c88855108e3a8448880130969005e7d080091e6a001c7d190af0af213444888ddb16ee21a2007c0031c7a34d401e8eb90236001c7d18fa107f2139c0048f351f3e4f9409b800f1f52152c7d385e1002e3e948578579122221a4427841d0c323eac24f80c0802f002479a81df000e3e8c273949701f61e4496d8847224211f4009c6b30af2411c7d6400f809649cc005c85b10be431c3cd80752705002600581411bb6003c004806716710026004800b1f4a172407f80071f4613a40e58097000638f400d801710b21eac89c87df22aa45ac0c78191033607f47888041001605046ed80131f3e016c7d28007001216940018e3d192e326420280451d7218f40128fa71f5a4bcc36886cd01ce3e5484292c9053e0aac6854045801605046ed80131f3e016c04c81311c324b4c01b883706b20dc410a91a91f25006e0098f9f001e006c75c804d008227cc7d682c1008a3e52020c00f001605046ed8fa1008250cc6dd4041800e3e8c1fc879522ce002c7d280ff000638f476280411a4e34d2026c00b0282376c0098f9f00b602640048fa50b9203fc0e585a5000e000c71e87e303f207f40c7819105d23c447ca829f055204c470c88db287e164a00dc2b9001600247d285c901fe072c000801b1f2a01147d6802522aa1f8c89b4025800638f408d80131f3e003c0128008808b002c0a08ddb058e0a7c7c9401b80163e94368801b1f59009625889f31f41006e0018e3d0236004c7cf800900163e942e480ff03960ba47d581fd04ba1f8c7d091550961004e007800b0282376c0048fa50b92001c7d180191671003e004800b1f4a172407f80071f4613a40018e3d08c2003c7cf804b07ea0c6a007c00f095a3e82007c461001605046ed80091f4a172407f80071f460fe40078f9f02063e9c2a38ec522ce21cc0ff400f800e3e8c1fc800900163e942e480ff09d200642898d3510e601048b38ec4801700240e580071f46000c71e800f1f3e012c009800b0036118425084871a6a3e8407b807d0f2a3ab200dc0031c7a003c7cf804b0012001c7d1801b1e2204740c8857d004a050a00dc00b0012072c0018e3d0036170c18b8ddb008a03f423d8f94808b000c71e80090396006c2e183171bb6002c0228eb90fc2170c00980031c7a003c7cf804b000e3e8c00484e90396169404b8d3500ce33d442c818f0f2a386403e859327ca14c492840458016006c2f485c30026000c71e800f1f3e012c0038fa3001213a40e58097023621ec8a9818f0aaa3e849288033081e4c540c5401b8016004c0038fa3001e3e7c1fa80031c7a012c00484e90396025c000852109ea3e8403680a310b21eac427879f08360fdc9f287e11bb5002e7d3800f1f3e001c7d180031c7a00240268f11009e025c27481cb0026006c69a800b008a15e470c818d1f560e0c0f687ed0381013e0038fa3012e003c7cf800909d2072c009801b1a6a0fd4230848b07a63e82022c0071f46025c0078f9f001213a40e580131f4e006c69a85c7009e21f40348461008a15a2034cfa7000638f40038fa30012003c7cf804d1e22025c27481cb0026006c69a83f5001601a41e6889510ce12ca034c1e10b4a001c2a393491f4213d4928845d081e4d442c98152809f001c7d1800f1f3e002427483f5108e12ca026c11d032215f49b3802598f20bb2009c0090002004c0128d35008a01047158fa0808300240018547008215540538fa6808b122c2508fa10a8e3e9a012c0130012009401f8fa10a8e08ca012c077001e001c01293e51f5613d422e86510caa3eb497083fb059a0b1c7ce83331f25009600780031f3e00240128fa12b724942012c0031c7a012c05e807d0f220ae40038fa309d2000496d8ce70c723ae4012810f09f209940604025800e3e8c0f089310445004e05e80031c7a003c7cf804b000e3e8c0098eb9004a34d4022804d1f424f9419f404d8572000427a925108ba00bc9528fab1f3a19441668fac808b000c71e800f1f3e012c0038fa3001213a4230807d0f221e5c42a888124e63e842438fa70b8e15a2012c0071f46003c7cf83f50012))))) (q (q (q (ReplayFast.packedGroup 6 0x12e53b8a3b0b4229bc2af8c8b163a1cfc49d8c9d14e9011e357804b009e29ec0268a7f14ee011c3b38a6f0e021d2c02a8a6d070628ec6d8820d28da157c2b98a711a2229cc6458445192901560268a7f14ee011c3b3871314de1d049bc86af009a29fc380855f0ae6016a027c04d14fe1d9c98886bf061600342e08de319b5012e0268a7f0ece1abc53787011276012c0278a7700aa29eca36911b0abe016e5388c8b0179015653e804d14fe1d9c35980690e95013e025804d187229fa025c04d009629fa026c71f009a029453d90d3009d0136026830b010a29ea026ca750e7e1abc22f804d0b3a359c539404d94ee24a402a804d14ea0db405783b080ab1c7c0528a7b00aa1dc4494836d0756240c1038558809b0134472805a809b1abc380873f11461da402640858e3e117c3578929014600a44738417015229d439f80ab0b3a167c53b8a3b010a0ec2055c6af0e022242054d3ed0a56373c038898881473ad453f404b8e0229f4355804b186228ec03a80a90d623aec70880a314e902a653e8cfb082e24ec38086ab278a40ac74640a38ece169453985250fd24c54536405b80b61c8a03aca3b0b3e01d2023c0c50b86012c53e883f14da1d042e18a6f0ece1c0435788a3107a420c023404b94ee1c04344873d0d5a02a402586b11902336c537838b1d4602f2025ca770ece29b42ff86ad0e02028c53780ab187e168402540ab94ee02ac062c5a1017b30c451d40ab8ece420c380873d0d5a1d1c3ee828114ee17fc51d8f391d460b8c1ae8e9119c60682054ca7714fa17fc356870106020ecc054876719b61ac4a0c8a3b0b42096461f40a986021c6c49480550402412a053c3570195015653f80a514f6013e02786b100b629f42ff8ed70e46105c47288eb11721e24348404f9a761c7453e86ad0e7a013c6ff8a72809f01540278a76814b29fc53e85ff0d5a1c1c83d82391d5e332435982e3050201a415740a392520d2c1f440a180ba0bba041c42b0142388c53d870717da29f4494845114ea3154539808314ed02862af842b1c463ee428c84db2436256204ec3010cb502261d08d9c810f4ffc21994ef1d1d021628e911681071c246988e890103141c03ec4af21e101ee2d385250b0101c602b812b0356052a034c07d00f601a451d85a100e229da03dc06914761d24344892900f629fc03e85a10b3e2df453b8a751ba614ac98a838514e229cc61d84172666150c1ec8bf480f701a403d807d8d5a17fc39e87011d1a1a642578417278e134a03dca3b0b42167c53b8075977e29d2038c68900d228ec2cf8a751a762efc53f40698e92420a033c2530005015649485c30b42167451d8a750a56398c8698c31017205e453f94c300aa0e4482088a91616376411586171072300202dc70914e5013e1c8871b0fa21da453a804d8b3e012e8418a3a808f36c4a458a52808b0bac5294043871202e42e58f2080831c1c72e8646807f359413c8fe68077520c6b240258d5e0bac624903b0dca320a00dc3b304d9006611c9478802f1abc11e861d0dce51e200ac6b305d639b2009c5a90ce5003e33f84aa80173fcc004c5b50fa20b844dd400793c2195c8018d8f04f63e42001c0010016000c2568f9e8007000423080031c7a003c69a803d0016001c7d18373007e3e92000c019002e3e9400a80131f3e003c69a80091e6a000423991d91f4d006600b8fa5002a000c71e800f1a6a002479a80191a4e23f407c8ddb068e3e5200cc0071f46004c7cf83f5000638f40078d35007a02043c94017800e3e8c0098f9f07ea003c69a80fb08e224b4a46401580263e7c0078d350016001c7d184f50a023e947d48471292e006455b87910b4e33aa009c00b080a432c7a3912300123cd400980c7244213140834013801614047d4847f1f4a3eb426e86391d720054009876e802b003c69a80fb1f5a001c7d180971f264f8c16394131132264a009cfad001614047d48eb903aa003c69a80031c7a00f403380091e6a004c7ce82cd053e17bc6ed401381d24ab2007c00b0152003c0018544801f002c000803a8017004c00780091e6a002c0ed80071f46000495a8047003e04d490b820b1e223ea42cd85eb215215f46dd856f1571003e0048f350016076c0038fa3000638f40c7800f1a6a00f400980df008e059c78880150bc217ac7d48fa51b7607442be80fb104100560048f35000232a4108401380123cd400581db0006059c262853e801f002479a92b700173e840048f3500023ae4005800f0aaa152c7d48fa7242e063c90d8ddb14660cd2007c00b000638f475c80071f463e840048f350026100400787bf10ce1e7c4888579002a3ea42be8f11002e063c0d38ddb008602aa00bc0091e6a07642308087030d00567d080071f463ae4009800f0f7e219c48885790f8a1fc43cf87cb0802002479a800103be00546628f930036005c3ad8f9d004a3c440c38cf9003e00cc1bf8c2a804b0b141df81cd251d006e0c7802500363c42012c18f00123cd40018e3d0136069c82a8ddb1f2a010c07980a48037002479a81df000233147c980031c7a046c93f87a6802b3e840038fa307f2139c75c8013089e003c3df8867096a180448887c50fe21004230800b000638f408d806d012e000464b8c991f5a4f8c35d863f0d1615fc7b580490eee086c00a857b1e21005e0048f3503be) (q (ReplayFast.packedGroup 6 0x10a400d8ae1159e157c04185bf031e348ca2e931921a602e42c79171037901d600d857300ea2bac052932115b10296020856f0ae6006c5708acf0abe2eba03ec703008901d6020856f0ae6006c5708acf0abe01d4257931f010501d6020857300362b3c2b78ae100ea22fc446906d15b24c6c600813d00f901d60208573003633bc5748719008a01d4711838b15ce49c43588e35156a02940708aa4814b01042b7857300362b84567855f2636020e5d78ad880fb01144f88aa480eb33bc57487191c461d947c58ae68083006c2b9856f15c229447bc804115ce01d4295807d0b4a4c7c2578083264a2baa041c6af0e021cf474686b10d662ba438c8e350eca256c55a407d803615cc2af856f14a20104573807d15d62b8435787010e7a2734040d0d3156901f603a801b0ae6010457386af0e0215bc7bc8ae10abe32745528741238e141c21490ec80eb006c2b98ad9003615cc2b78ae1159e14942d3804115ce1abc380855f0e7e3de477791c7095e020a020c01b0ae615bc7bc8a5115c22b3c4af855f085e010456c85250b4e01143818b7d00ea04f403e86ab15d6094477190e1025620444ef8aa480fb1cfc7778081238d01d600d857312be3022020c42f003615cc2b78f791b9e04f4020889d1142205c0228703062608e41288aeb0e7a3712020c42f1b9e14ac00d85730ade3de40208ef9008a052c381812b0b3212bc7118ae908a2362c5754041885e373c295801b0ae615bc7bc855f0c6609445748aeb0d5601045528733095e33bc45e8cb5008901061288aeb0d561cf46e7813d1ef201045498fed008901062958f7914a22b8402283010c021aac359870308261f64140819f1b3e2ad200dc56f0abe01d4563864311d61e240528adf0d565294359860118e6030c02280410a0e092c03e8adb1a760d7c38d8a9d0702006a052c55f0ade01d40528adb294a1abc1428239008a0d7c5848a9c814b157c2b7857300ea2b1c32188e5102e321c303804d0472049430380c7008a0d5c70d80cb018a2a2a03ac5730abe01d405280ab015e02f421792690c0e18bc092849f0e4e239440b80c706ae032c06280451c361c9c477884515062954a4590d903e60e2c2638a3c819701148c28e1b061a2a0417b871b269d031e02291850c0e3c6470d830d15020bdc38d8dd707d90316a4e83570b5902f639388e5102e01148c294a7153e386c41f8a8c815f02ac02280a500ea157c39388e5017a157c39380af11c902f640b9185114e4e145848aa08157157c393823911ca02ac057c075190e2b24443842901522b4c698902b20d902ae11c8045047a1abc472857300ea011405286ff0ade157c58480ab15962a849dc89650b3a04f405e40ab80ea2c24357804506be295a052c075009a0294306856f0abe1afc38c80af015619aa057c0750abe0294384872111c621e447288870ade15cc35780af07161dec73784af02ba41b422f87190d7e1d7c3b58e6f0b4a01143848357029a50bc4c48a5e815f1abc38c80750c1a1afc335855f014a1c2439088e5110e15cc230845f279e02bc1ab877b1cde403427e849f094a276c1ee91ab120102be38c80450c1a0cc43bd8b0b285e12bc8368a5e8157092c02287090e42238c40f88e5110e02ac1c58fdb151a4f3c55782bd14c502ae3bd8e6f095e0574836923f15a5029603a856f0abe388c1858ac9164e2b14357873f1ad101d62af8075159a01140528acb1c462b24705823d14b9029603a8acd0abe445463988eb095e1e2406180838a0e10a426940758abe01d4384872111d61e2404180a50b421d1436a8507015e02aa05ecc0115a902ae4188a4e814b1c2405280ab0abe5302057c55f08524c645f68a4c814b01142b983bf0abe1c2439088ef108a15bc05294c1130e05e453385d32915020e2af85730e1215bc04180af0d56261c36780ab02f23794527408380ea02f426182eb14ce157c384872111ca01d42ce85a1017a0efc1c880450d662b5452688a90a6605e404140bd81561acc8698ab0815f029402240aba1a62aca052cdbd1ace04f439f873d18022b5a03ac55f0ae6388c21489870e12011405290d300ea2acc59b8aa30c9614cc52740a5808a261c384872111c6239437f807501064ee44b287830b3a04f42ff8dcf15a5020e02288a7153e37dc52b4075a1a601560538390809b10bc02a404b8a8a50241774045a1a6012c53f804d14f2020c331872711de211447587fb14de05e451d80750f861c6411c804514a60d5c50e83c904fa0e2c860824b1e6e26ec86b839080eb012c53f804d14f2020c33184330e4e23ac3c48a7b1f66347c53e404b8096519c03a404b8ece1c4c494804714f2012c3558a7d0147181c03dc74b12e63022025ca71008e29e43b38713086638045398e8514f6111403d8ce121de021c653804a80f7011c53c84331c0229ec3b3874b0e2629bc52982eb00f615c47f180858a8a18a44b9407b94e629c40238a79086629dc2878fbf115e1b6c53e88cd11aa02a444388a100f629d203ac04714f100061a682dd04a60002034cef507660c0412a81350b99016e29585951b9e3be473040558cee4a4a027c6750975011e0268a7f21a6011c027922b071201d2027c04d14fe15c40268a7f14de0154022804e80ab1cfc53a871313cd013e0268a7f0d5e1c043a3930b108a141c1e481ed1459) (ReplayFast.packedGroup 6 0x4942d0859f1576002455c412581a235a44aa855f047234e208cc9ef0147028c004812a8147006c0518a610b42049200dc01b00ea04ac0048576803729a405187450036298c08c8a650bfa1c1c7678eb5005208e447288e3082e028c0228783266614f42a28a5715f61bec2968fc91aed046608c801b008a298c5348a670cda04ae0518a5f15f616741c4922b14c1046635f8615014624941858b1f15f5028e022801b14c6434c52c811914d2028c05c812d0a66295c095813d1b7a37c435682390656299a095d0d314b20464534801b14c604b439388ef108a028c17f8ebe81470464534801b14c601140518131027a04aa098c55f0261028e09a8a57023229a402280a3210104d68698a59023229a400d8a63008a117c180812d0e4e23bc42280a31b7a37c435682391d92299a051d0d314b20464534801b14c61c9c477884511da22840518a39008a0d5c491813d027e04d403a8a5b017a04dc530820d1c8e2ccc87f940507923454288850903ae0afc4a74137a1b6328c8cb4135803640d499c910914ba436c52f8a611c8e101a096c1190abe04b409e8131a67227d452d412d8036298c08c8a69008a04ae3578cac8147028c98a8a5681470464534801b14c601143a082fb014631146b482831ef9046608c8125986228e208cc11914c2002452f892514ba149439f876d0036298c98a8a5702da15c419e85a50b06221433341199862170c86980450036298c51c8e470232295c3a082fb0d5e434c52c80450036298c380840b1efa0e2c09e8e5729aa169452d8b0314b9046686985c31c8e028c08c873f0e7a297c64e8a668233434c52c80450036298c38088a311b2102c41e838b0b520f2466d823905c61ac458483810c3e299a051c01b0d5e298a00dc11914ba028c5348709003628a42178e93027a1c8c37b88e5231e205c11c83130089046600d8769262a028c5348a5b13ea29743848118823f15d482f40a38036021691587130ae210cc69c80851651006e00d87670e26298452e80a328ce296c28780450e06116452f801b28ce296c530843308a2380453388af14c9028e49286ab0146299a00dcbf114d2006c11c8a69008a1c9c087c8e5102e043a00dc01b1a7104660228a6914ae36846138e2e821f32c421985450037006c2bb410d8c0e4ffa083c23912a90036006841481134e5c044410588961af2081c7091d1104062178c5481fb1bc450d40fba9de302207cc5ed0e210036360800c81eb182c23c40f389f22cd2078cab705f61c246a78c0881df1ab455e40df98fa061a066c1790745032e3b387131625031e2958dcf27da114c0d58988818b4c5454e40c399be531205fc5eb1afd02f6a19808d28022012055c6af047a0c42054c69b0dca3122048d18f00730d5c01c40738e3a4272035c8131d7e105c09e8dbf18e9018e11e82eb04fe3b043fc402795c6463a005c675229100263b485b5128e48740048719123a0fac5e183d11e5e1b24358855f07162efc0138063165e14ac98b931f1b9e2c2c51a8f0d02d6078c25784170996133c3a585fb01d6244c1b4800b03da1cb411c806b1d6e29f47198bb280d71c9ca0388e5114e31d455740278ed2420c00480270c0a1c6488240278b6a476c0048bc3123a14ec0318b2f0296014429580270a9d018e0048bc50a56009e004891d0d9216d43b483d1128e25f40f190428017044408a89128013002c48980090b6a4c7c2658dce8013009c03180270016244c79685b50ed2145c00486f312fa3894035876303c60da499d406b8016244c28b80090de625f40138769017a039498a933a8013002436587d0804f14ac4be81ad2455002e4a385b50ed2009c0358203034a25f42cb86f300120e94005406b8b6a1da403587c10be101ae2da80730de6164c4d086f1004e01ac5df91cf243a17ac1a8853b0ade016c8c78e0280e7009c90e89e700121f44703853b01521b2a035c5b5004e1da41b68e9926764c5a013c0271c221c6c4a3806b0156002a035c0270b6a1da474c8b2f0e3635bc0c18b0a804f28d490e89470b6a1da40138e5713761d8c37986b10b2625f4257934903b2032c361807300d60244283839115d202fc33f940a817f2a445ec893e8123395c1a7406b8b6a395c90e87690ec626ec379897d03b2251c36183910b2601cc9a489a1095e1ac4063806b018219f40488351281502465748c6d15222f2c32288b118d501ae3b485b50ec626ec379859309fe030c15c921d12fa07644a386c3072201cc9a484af0d62395c2e1857908c208240628351031e05fc080806b1be640bc811900b063213840be8bdb017e38ca035c00300d604042e180df1db236e476984e30122075c06640df800601ac08085c301be407c6488ded09c602fc5488e3317b5037e0ea84ed0aaa280c8b440cb804e16d44dd86f30ed2164c4d08e57146a4874089810b06a232bc7014027818e487401380d501ae041474a876901961f44379897d06d21d2a065cdab0d95009e0ee921d128e16d4065802705c213fc1de8ccf0411032e0ee80c7243a1f44379897d268e4fa410440c7a43a251c0638e1f1a19031e08885b50ed226ec3b186f305aa164c27f80c2818b069c72040c3928e16d43e9802712da25f205ec0630d9502be7b38f6108ce3482055c5bd21f90296631823d16f1020e3a886a280eb15cc2b7804100ea))) (q (ReplayFast.packedGroup 6 0x12e023806d0ef60e143a49083041a170c1ef8e07018219f403984d7054a3fd4025815880e70e143a49083041a17ac2f28b6700e60db484583551cfa0282039c135016e1362036c06d013e011c03986850f861d2484182a1048a18b40718c1b01ea43843274073821a011a036c3850e92420c10686871a860d5c0608d63204a3a5c233846d0bd6132c829404b8d121bc438d86a324420d543ab8755204a40347e990371dbe01b4162809509da075c2aa85b1112a225c8b587af050e03b43e98288808f0e143a49083041a012c02385eb055a0024212404b808e0ab43a49083070a381c02580730a7e1bcc29684c909ae0e1410687490bca2d9c06c897880e7011c3a4908300b223e2025c0470e92420c8849333086623e2023c74921060e141ef8e07041a0e04023804b27a64c5c2db90070bc23fd41589109053200c4435404b8e92420c1c2820d00961094039804b0e92420c1c283df041a0e042f585e5026a2d9c0108299020d01ce025874921060e141ef820d017e17ac2f28b6703b6077484583810e92420c1c280731b02041e8d582b080e74abc1588299004200c40a5853f00e61bcc12a9378817f012c3a49083070a1094106407386ae0462025c74921060e141ef8e07041a3fd40ee81df009626546e98b7d016e350c86584c900e610cc26880c11d2e0f443414073870a1d2484184d3017e04d2025c3850e92420c106857121ea13442a28c070269011e3e9877d022225fa003c9190e7a011c003855f00962fac69c82390d5625547dc404b92321cf402380070abe19bc0008e270d5601140838d38808f2464003855f0d5a33ec20b8545027a32b402340298e360e047a283b31e7a3a640f283770ebd001e09780090abe001c94c8029082e35da014c55f025e001c02584d50002159469d8941163e4a6430c87450e3e00a456589ed00e5012e2af812f000e135402581679c4e0302025c71f29de34e47ee843300964c9c4a482250ee234241c8415d9a7214b42978ee2800f05bc30c812f000e15940b3400782ba001a0b7c15d0abe05bc0b88059167505c62cf8059188d05be097855f0aca01640b3c66f01810576004812f8abe057409785670ac62be48878ab6825f05742af81670b464a643848565008a33448868429267204bc09e94d305f62a74739837b1dd5059e2af871f221e36420aec55f02ba4424999813d008a105c7c78b65085e370c5f5415d8e3e36442af9299085235da0adc825153905663b485bb1f9a3c8a0abc2eb155d05561758b2482a7194492f8eba82a30b546a5414d9a8245c20a0ccd51ab904fe6a089b0826f0cdc2208e6482633cc479f82751e9104b609e80fa8247533453e410fa7d60e5a068c17b0c26020ea0c89e9010630aa050c355206901f638a911880b310cc02c80a11a71012e94c84330a8a39cc0db874a804f01f40258a9d004e0114042812b153d01f60258a9d004e01ee3b392630aea10a42a285190a3e2562025ca9900fa012c55186ab166e01ec51f85a1004e1d9c389810f0002519c54f80d10145043e2b0880a81a3012c551807b147e1684087404b804e012c6708075004e012c670855f00f628fc2d087670e260004287810d153e1c04357880b20ca32ac185892b24a22a6457b8aa08097034454f84330246034454f860700f6012a091c02701a22a7c33d80010a1e1d9c2af8e6b1536048c128874b153226bc9f7412381a210cc54f40d1804e034405186791542048c3fb906482471c0403d8a3f0b4204c46be40d18d5e1c0403d8a3f0b42009c3b387130002048c068880a82470004013906506162a645fd8aa10ac211146528735193d043e5d3804481a3158454c407b9862009e5528045021e048c54f87691532009c38d893521a603ec01c807a804f002454d90650e121bfc54082f9191e009c51f859f11221aac0688aa2804f2a0448483910c0e009a087ca9902462a7c0228139154a34e411c8a9d021e154a091caa51532011409b8a9d1e0204e422f8a990aa62394499892f02462a6c884813d025a19c209cc0750aed048e18a855311ca221c40b906d0b4e222420385250ab643241fc914102461efc3e5922706260bf411f8776826f1c2437f800920ca2a6c39188e5049e28fc2cf9204802b1aac00a413585de1512095c6af0eda4c54051823d0012434c618813502560094175903b1bee293c2cf8ad6826b1c4c051823d017a1abc3b68619026a0bac81d85712532372c8778625069a1a0420b836d1ad60fac9f390431a9904d6004823d152a290455582fb02da52044638b07156104ae54a89d11565001e562859f1489000602280011586001c560893d0182033454b82fb000e2b04068c6071b8205e48c780fb086608e496a82ee8003512c0688007158203046468abf062a000405140d1950a1d9c06080071582181c38b893d00f5001e86980c1000e028c55382eb0d5604ac0688675157e1acc36b88cd11ae205c42280450e06522c451813507020e2454b8943148504d60f7812a800f028c55382eb0d5604ac3448135157e180435986d7119a233c40b88b911661a4c85e8281150a1c5c022825f01820e2c5968007047246141868cb9152d001e31882f30dee1d0c0034135818204ac49e93d11c0204d45b1834c826b43a40954131847a0112096c23d014504ae06081791586290c02286ab0182) (q (ReplayFast.packedGroup 6 0x3c9407d404b81c2294406f802700f22b6439f8045077e1c0c11c804b15c23d642f1813d012a53446c88001172e2b9a025c0df004e038411c812f00963f2a097c07915b229442cf816d008a0bec39f93c906c204f441794d102e62b9a025c76900f22b640708a510b3e0114381895f07620db406a80b10a3a415c25f84db095e1d2c2198acf00962b9c29285f70d5e3cca070c3bf177205e457386af01be03841c58027008a0bec03c8ad928f22064574859d1e6e36d2070c02701c2011206fc95f025e037c1c1807915b203142ce8139a4562b82062c079018a2b6206fc95f01be04be0668ae681bf01e456c8a510b3e031639f8045189229a203cc07915ce14ac0048139264d01e6004804500f2009c3a082fb018a300409e86af1ef903160228079004e14ac004895f1ef2398c062931f262e4af4260803701c20e2405c8cf307163f2c0be90410e36232c7c08348818b00247bc8079004e14ac6008139028e4a648418045027a00247bc895f0e9a20ec1b24079801201e47bc931b206650643a9949480f3002409c852b12be4ccc94c896b082e01e467d8aea812f04f4021409580ea4ce202dc5190bd215c429b84330bba38941568095010e016c1c7409588661a14049908321c2016c3278e730542517a049d08316f9023e06f80c5011e239404b87230e1204bc0498095107e271c4c589f9034e268a06fc0c5011e2394391870706c6388c062808f11ca1c8c65d812f018a023c472817f0e461c1c1b186bf0e1220f406f806f071643644c540df818a023c47287270ace1c8c38489f6812f023c47280de811f04bc04b883f011e037e06281ab0e45025e0478827018a1c8c38489a3199a271a047c045011e209c09780970472037c0d2843304a1037e0478097104e333406f4097904e33340628887102e229c0978093012e0c4c186813d0dd61bb437180fb034a188483d84170e8a031c2c389c881bf08f44c0408f82fe23bc4228817025e023c1498613222604bc1c08c9d02fe0634149823906260c3409e82f713be4c3466e838b078a07b49a080de831b0d6c11c812d062504be0cb80c5025e0634983412f818a05fc1df83910126025c0d88a2300121da40c88a0f11ca209c443819f13fe04bc74c41b1818a05fc0cb8a7d0d5e06c44bd93010b42001c6a841b1818a065c357817f0c1e08e405d82e309861c1469e8cac831b22ec473818c832f065c1b1819111ca209c0628095036233240cf41b18362065c1b1819111ca1f5c062817f012a33241c0922b14464c040bc897a8363065c1b180c5012a332451541978322239445c8887104e03140bf83bf07221c6c0498097012a065c51581a506020ecc34a86ab0d621a5c0da87650dd206c45034197904e03140bf83bf0722023c0db819706023fac21f83011e7a4acc1be874919be0f420dbc827018a05fc1df83910766065a0dac19111ca22e4062817f077e0e4438d8097012a14ac5858feb0bf628ac355869683671cf41c941b18b4a16220d5c0c50e161c244db41a7847a37720d2c9ad199a272a0cfca7d199a273a0c8c0c5031b001c393412f8b4a2302062c95d025e025c0cf8767031a03144b8897512ce25bc836888f105e333498a8968818b067c4a290d3031a25743b38097018a27744ec906d111e20bc98a8190818b167c0c6895d008a1d9c0498097034a27dc2928587111e20bc66680c4834b167c0498097260207cc3ea87db110a210c49b858483431d9c014418d833e04bc0d0818d1352167c4b3418d811e257438981a10ae21edc2d28767033e04bc0c6931512d2167c4e4418d92ba024c04b8ccd031a20b409e888d0fde148c2c4894483432574389819f011e024c04b85710f6e16940d0888f0b0a25120d0c95d0ece4c544178197832e009a0cfc95d0ece067c98a8026833f04bc0cf8967031a04f4666882921e603ec4bb94a112c5067e0cf80091295067e0bf93010faa45cc0cbcccd008905fe869893882e71c046c6412f849e30c451389b302fe28540cb888f105e04bc66689d2825f30c40b989c11366289c0bf8a150b3a1cfc3818197111a237c41f812e832f024c8d68a0282ff30c40b989c102fe22a44e9417fa1a630c44f189b301260254666818d1bba209c09e8239107a3afa0b9cc31136630c4513808f032e274c0cf859d142a02e464994c302fe05240a38172833f30c404b8095033e28dc5058179145d067e618819713a60be495d8725145e285439f85d906c61c3c3578d131c0a3df42918cb6832f30c48698d0513c5064e4ef829306120de41db80108323270c666899e831b27ec666418b8ca64cfa03fc29300fe1d443524189a0e251c454788c8830f134c26d80b502dd007600e8c76830b0e9c1d44183808a2094013415b82b601120c0c355041a3d547ac81951b5d05f68dd82b682e700dc7c3947682e33bdc124416f813e124a0acc30d008904be0bc8c6c82331514028813481db03b492f41078e262e72076c50124da19e485a40e381aa46fa05fd3f90a890286a80854480971d2484183851c0e01b40258d4101420e143a49083041a381c036804b008e0f7c9118ff5022604442b887492106338438984db00be052c018930329921a7a050c3850e92420c1068e0700da012c1ef87ef10c635047fa80c900e703ec340406d9186432a025c06d008e1dec02593ef18e1) (ReplayFast.packedGroup 6 0xe2c79b899683470c540ca82eb169d00e62958a3100720e04180871b0aae3cf20cfc5032495065e35782eb1d82312441e88cd1e061b6a021c13d0085064e0ac8d7682f703d405640b39b821c6c8c780f5048a1a147f293eb114902b6342808681333deca788d2e81071c3c86c910321f5014e1838e8680230e0c69d8689031e434c38f92bb052617640088dab056a4ea433f834f184a0e5c63e8fd31bea000c161821f24ba358c029808280230e0c04c80ad0166064c0bd81770021064605c8bee82ff0fac3b48d6b06da00242ac904301624bc482b417397022e4c5c48fb51441057e1808fba82bb1d84282875e82b3102480241398e360eec5b4876080d71abc035412f85f21c2c70d82391a9e5342095c38305ad04961dd815f0b990486302871d06021bf4a718c1b048a1fd207ac6050e3a37040bc812e80df1c8c393806f000e1c2437180f50ed204849e78f3707160ecc0928c0d17e62db43a590d90f1e0b2a092c60d216248ac150918e82431c9c037872318a227f42af815d264d03d639187270e0e1c2407a8b15189d03d6037872717d61c9c003804d1f1d01be39380070e461c1c38486af00de2e942ec87230e121c9c0038707174a1afc4d286e10dfe2e247dc83b106da002471b81f5014a3ed42d28f0715fd01be393800701ea1764357942f0e4e001c07a86bf285218342af87230e121b8c36e86df16ae1854351828100de0c3c09e8545018a14fa037c55f1036205440e88ab22e605cc63a925b082e0e2c0378545266614f465e8af281eb1abc39187070e1250bc5b740f18ace4172047c08f0f5d038680d8e452049031621a8fe4818316e416740ab83c6079472b40a98122021456940918ece02ac022809105d6297a048cac5002e1d9c0488ad10a1e158405480aba1a22aaa054c5271862291a048c01708c204aa031c2eb1699010632990d6804b434ca364017802e018c012838121a605e40208e23184a03341c8871b07663cf49d6809c808301140bc8025015227ac6168b2b019a168461986ab0249009601290d3008a01044f580f117d1010602080ab1c4607c2020c391000e1c9c472881701221b8c0f8804106190246060823901225342060c72311ca205c839831281571c8c4728817190e49a411c8313085e04f407a40a9808a07d4a1a80a917221da46438dd10df21bc4304883320d22e7a054cbe905f61c8ca698d3311c9018e00b80c100c614646ad8236814b035406b903880c7030401290d3008a226c0318c11014a02a485f883f16122b8c5e740a9988e02941c08c571412154c2b188e511da23bc40b88a1108a02a47258bcf07663cf41808bd10fd60a2c09040a998ae2cf454481f30da652fa052cc5717ee311c2b180a912c9018e06080450d5e018c0548cac80c7030422f8063014a1abc8698045294e08e4062883f000e02ac39388e511d6229c3c493f50852204c78b40c597c2164458c40ab882e0114a53823f0472117c05286af000e1c9c47288eb11721e240558813163102ae1c083b31f623cf41808bd105020a3c1458d4502423c5a052c04503ea2a743918381107e3cf447294a718b60a0445c823f1a8a3bb2031c6af008a50bc5b8804521a61abca178b5f00c6158c5b540638d5e50bc3a091970a662bca00bd0d3002d010611c8ca0802f009461a804500822de40528063002e318c122824700ea3b7203bc8170319018e0528b79182e285c0708c6300c601dc1cb80750862092430a84290d7e003a052c0a5015304f404a4017802e312457485d91ea102965bc8a17190e318c11e869b015201d435486eb15d202ac35f84170c2a029429e8cbd0a89029611b8b468087010c3c78ebe8083009461a804518ca010463180a501890486929817b19ed031660b8b7905d620ac8858df70d6622b442287fd103a522c86c81c9018902960128045186a0104052404980ea10a494c8e728083023c63286ab1ee6305c5088a17113618647118ae901c21d1c47a8291103a0a0402088b717f233bc1c08f3d17a60be475980151fda4f5c0248219048604841ff877e8083319450b80e10d563dcc17d88191efa08e40bc813d00821502070c17902022d1a06fc7670e261d845c58c3721ad009601280df21a6300a06fc0250ece03046188b2b173627ac2198a5b05d603ec7459315027a306c5f48de70a7a07cc2b88ad0804b011401290d328ce1d9c3578a0916e63044175908329aa1d2c59e813d07022fdc11b8ee51bcd00962b990a121a61d9c88d9467004a037c1a6898d0ece446c06580e081bf0bac6098c1129020bec17c80de804b15cc85090d30ece446c01280cb06990096012898d01c32d6417d87410ece53548418237027a2bcc7be4025a1a61d9c88d946701c2283462f8c13004a420c59f85a1046e3162070d0d30ece446c070946715a50386a408e9d05f60be481d80df97c2032c5dd40c584fa461411082c9073a0fbc1304081808a4ba40ac4067a30a2ed40338b568097012c04040798096487455a404b80f22b64025859d0b3e3a7c570404b80960314573404b80962bac355807915b21cfc022870302f229442cf889121e604b40c1807915b21cfc022817914a2167c0258aeb0d5604b466582390e061d1c1c081a30271012e03c8ad9008a037c01380e114a205b42cf804b118e20647e586af0e362b9c3038dc1025f)))) (q (q (ReplayFast.packedGroup 6 0x13640b7804880a7052421493fb070600d405c8e73052e0344029407180fe0e0c21484d51d5614640b08147030e01c4029407f80b2002c0078429286a012c869845f1a764fec98a80cd00fe068c2578bd502062f1a03ccd3b21a6127c949818080b301d4887400f80ea10a49fd8059221e4ce486980790aba301c29e86f719d2015c02e82b1051a392415b874919a60d0400783572236321409c400fa6721574214853d0dee502408c910f0de6016428c873b1f36003a03cc53d0dee4a649fd80b907122c7c6bb805b99d205f202cd0d300f210a45de921b12b215cc02c84a90cfe03ec05b931927f6182c210812918362df402d83570e361a3a03cc0791c462ef405b842909a64fec98c8b7d00b6020c3068aef0d7e1852041c1350ae6486c86f84c9095203a407384ff0086024429b8071010e020c1cf83568123150c7828e08810f14dc669829901060d5c1c2888b0565020e761864d1f5d01e638e8e23177a02c405b842927f6134c98c90ed1b9e14ac3fb841f097a37ac465803702520ebc63e807906ae425c1344079870a06143a5834306920f846c08bc8801f4a64214800e80d70c0405c871b1152064a02dc6fb18fe410202cc429090e2f02021d17502c614bc2a1401180d6022c021806b00221c7c02d83911c2e016202dc43325260d4c30380010d0a10e407d82ef1e4a3d5c32a805b109101de22b84f51ed9010e008871f015a004469d8087137a00440218ea680d700443e18a870c6d004622f90d3155e2a34869871f07221c2c03580111ce21c8487b88e30502207ca38824b1c520d543c0401180d6434c738870b0e4223bc42288e5102e068c0088e4b171d01ae869824f0345010e08289c4803321240004017847a065a005c0171862002a00bc079002e00648698043072201bc47288b9114e002c53e8c7b00ee2ea411c85ff18524fd200bc01921a6010c1c8806f11ca22e4453800b002e304460a8c0b0e1203ba00bc0190016434c021839100de23bc42288eb0f12239440b88a7002e3184357806a802f0064021800b002e434c1c8806f11d622d435580831412311c3228c5f0122315c07882eb16e502461b68559014e0292041c6ab0032002c8698043072201bc477884511d61e244728817114e01ae307823900d501de0918ba8808701e400c804308be010c5b98bcf003238ec477884511c6207c47288270e16434c608868900ee2fdc18e818880ef002c00880188087002c8698077003201bc477884511ca205c03c8c1116e62ea417583c307162c5c5fb91850472010a03bc0770472434c24a800a80ef006403788eb0f12239445390d3001601dc5ca8b4d05d61abc36d86250a0e105c98c4077a94e0066005801700ee4c543b58769182e3174287817918c61abc04188cd00321b6a041c00b02f2318c5d581a516f101de03b8c5d17562fe47a8800b00f2318c8698c17008608e40cb8b788087010c1b2407982f2002a03bc24f001701dc00580a900f101de03b8195003701bc472871f008a069400d4077808a002c0fa8ad329de03ec7458c1b027a4c9c2af8e2f286a009a031c38d0f15005669c8e7729a1002e00590d31555002e568800b16022e8c00b850f0ac2018c293400b80162b4452385a103e6005400b850f010601dc04885270bb60bac44e881716b22dcc09688248123143c2b08b6b03e616847ef82eb1082210c3c488a10db241442eb407798c62fe409681f31bce00661758b78802b024438186af03e6168400b850f00322fe458280150e362f4a00cc1951ada01ba00ac6af03e643e42d087411a1e16cc205400b833a002c06190d3003200540c68b8317762f345e98fdf032a20f403b8bce831b063486981a3025e01120c6c019002a434c0058c17175631747ef883d102e06940c68c628033434c44d800b01860e447b98c65182e317435580171916158462540158016030c8698019172a305c00a8bba8033005c00c8b0f179a2f4c0f980838a1e159c44f4019802e434c02282f90106068c6318c5d0d5e07cc28790f905c617641ed801915d1020e0978b788017030c8698b01161a002c5a18015825e068a005c0c3161a2bc40058b0121a62c840488767167a323459f808307160e04493400ba1a62c845788b0d1682005459f809100162cf2061c71b0766069c18081a1018631720d0c1a7034206ac0ce8b4683570ecc0d581b1113606cc58b8c6483631c6c1d983010187336c72b8bd1045e0274065865d018506ae44e80170a1e0ecc41f81ab15e207cc2ed85d70ac2169472b8c4a8357233441e850f05d6522c36d81f30d562d020d0d0d30342305a0d3d0d30dfe01bc472883f034e06c459181b31829069e37f90d300de239441f8381008a06ac62d8a01034e069457941b1800e005c03788ed1142239437f850f03621d148268af2836306cc2ed81f3168106ae0d98c5a834f316407a8c56834b08f476041a3862a02540ca8aae812b025431c871f0cfe01143858315032a0e4439188e5104e386c7ae823903462cec5358b0917e5068e38f83151eba04f40d18eab0301068e38f8315012a3d7409e8c410c72000422d8445069e409204ac315032a0e44385872311ca209c0d18e1b1eba08e404a8b4914d62c245fe4095862a0e447ae813d0e3e1c6404a86870f31068e3858315032a1c8c47788450722068c5d883c30792) (q (ReplayFast.packedGroup 6 0x4afa054c0090a7d029e04a9030814b13dc95f407b801201ea000c463000102762348000812f119c000409588d60002048c46d0001023e2388000811311cc00040878a1e0002042c4650001020e23a800080df111400040678ac20002030c5791045002e2cc800a80b3166c00540558cf2054a029c04f027d01363b381068097013c3d240498e2e28cc39b4039a43602349fc810b01a62f7200dcf4d0e6a3d9200ac0af000100460228a4f0c46292a006d0bb02e1001e003804a801314ac0054007801200441c4922b0e3e003c2bb8011001e006c00390d30712309400a8167001a1c7c1ab8d98802b1c7c30380b28023003c006871f0d0a001c08680150036434c008800900de23bc422803916762aa47ef8c4c8073001c004871f001a003c341806f11ca006c00a90d3002220fc477884500722fec73888ed114223ac430888715b6003c000804d13ca01240058c1d0c36031a026c00102aa3dbc2878ff91b26416a024c9e5280a441c005403997ca2a747ef8b1a80230024003871f21a600341b6867f1b660ec406a800f208600045fd8357017a3a5a006c00f0022001c38f86870019004607a8011009a001a004c00f0021001e004804900720054127800721a6006c69d806f11de21144758789062a01146338c1914321aac175948b209a436436b81c901fe1ad435b808f106a14cc1ce4009809200e469d806f11de2114472881721a6005400d86ff0012319c60c8b45291606cc0cd806702b50026024871f21a6001c6d98d3b0e3600543b4836d00aa003c3a58687001203a407985b9087a0572004c00900a605fc1b6876901d61ecc16a82df0d620b6c02c82b104b615fc3c38d8880b30ab4a1982f280a7035c058851d04b501260448d3a807334ec86980871a7601bc4728827102e434c00a801b007201245cc805900a62f9202ccc1f0b86019a024cd3b000e012403788e500361bfc0d98ae4809301bc477884529161d142e7904c807334ec03788e521a6006c37f8039164a2d2c0aa84c3036500e669d806f11de21142d08fdf1a7601bc47290d300361bfc0d98c1e802b021400a83810e3e003c0088301024201841ba90d30e360ecc0bc80390139005600a801b21a62d84024809116b6020c00780010ace14ca024c083002a006c57a85a10b86434c5b081a303e62d4c03788ed1142003c0008e711cb10056048808300b201240078001002201bc47288ed102e228400a8aed0b42434c72d8b548093020c2b3804880b31c7c00780588123024400780890021024600d8b4e8107020c0428089a1a6021e007871f0866394c468800101ea2fec342835701c1021600d8a62802b461411c80148107434c041801b07221a244c8808502020042042c083008a04bc5a8408380362dec5a9801b16c2093c04a407f9b9e002a00dc01b08bd01ee2c9800a80d710dc315402987662f441c0871b0ece032c66d8e57005216340af40678d561cf41c0819d1cbe1c6c5e883b31e7a05ac1478067001601ac54481b311be2394446806f18a646b4634406b87021d2ca718301017201ac0ac84350375019e00785771ae9019686980a68073538c01c406187020c04122828f1f0a4d0c131405ba032404c2be8f1a809f1db402d924700c2016c2b890a119c2013c66d8ebb228a02141cb806700ca3a9c28c868080cb016c042804f1d7600241cb90b70ae2013c75d805b21423384042839700ce002403090af19b645148c984d90d024d643088e30809f016c2b8804f048a091c76e404f809e01842dd857119c2016c9df807b0d021474363404f8ae2013c3b685f4809f15c403084f900b61db46a085e5022635e419e93bf009e0992030c0610ae2016c6708065072e019c0cf8eba80cf1db407640658eda013c08f8e8480c301fc02d857119c2434c389876d0102018431693bf072e092485d822b145a019c2308065248e03243404081822e129c000407f80b615c4670920922ba28b202dc57100b601fc08a8111145901fe02d815100f3434c17a405b8e26243403c82b100b601fc2b887b680ff00242dd80c080b715c403c80bb0a3a016c26d40798ae2243419e85b90b7601fc06a807900121c4c1678f2080ff3fd40758109145901e6869876d00e2134405b813480e338fc2fc405b80b6019e03d800080b700941b680090e26016c1d98bd10702032c66d907702bd016e012846100121c4c1b690f50b720ac416780d5248a3384850876d00b61dd477080670d7e194c3ad8aad0691019e66d83251d01016e67084611229007600e90430bf101660bd801080a746144128239012d0126000800f809215cc869800f28d9012603f80710abe012c0078e2301f21c844728827102e016c029804900b2002c21490d31a7601e41aa825104de134c11c84af0102040c0b98067159501fe007804b08be014c86981a3151901c602984290a7a4ce409a86f72811016e75584bf00ae15bc2ae80538852014c2a1852f009201641c4819080a701c44848053005a05240a389e9085202e498c838900b501c60298035085201646bb405388524fec03a8b1e8093016403f8071009210a428d93fb0a86310437b852f00a6382405c93fb07060704739812b052e254a029c4290a861bec620851b070610b405a91570a2a39cc0df81770fa6084414a8088809301fc05c807f085201640298149028e) (ReplayFast.packedGroup 6 0x324036800500a601d406480e1004a003437b853500ee38c43d48018804b028c01289ee800b014c036816900ea035c03c80450146310486580a700ca001420b8535001a27bc08c803d00364c54010c0210225001606b805300ea3104865804501a605a403f8019002a150c39f8109022639fc0028095149101e6036805302d201d40ba853b11f2432c00c8015023227bc086406d9372014a01fc05300ea334c29d826b01aa03a40368521003100ee097805300ca4c5409540358c0a025c9ff40318d020302016c0cd00a5000e09b8003007e00ec3209452804b04f403c40118022500405f8011802203da010cd71004d00460088e8b0d0100460128267004200d4016904101a600c4008816328f90046008802504ce00d406b802d0062008428580fb01061d6c0709041010e1bf204ac0170155021e08480d7006a002426c810702750046041851d005a00c4010850b01c200d4012904104ce035c07b86fd0716432c0848115012e027406984170a72154400484c51dc203bc02280a3018e4c5411c8227004e38a446382fb02da0042041c02504ce008401a802d208203dc018850b01c2027406b80d301f61ac430186fd00124afc004873f012e011438181071b6a261c043401b817a020c04a801a813b013c075908302d10246048809d1a59024667890eb012234aa056c3230cbd001e00386808017346c0618f68800f03c429c808900be189c213874b0dfa3c940d6830320820c8473c800b24d2001a053d0d3014d004e8698012800f02b4003401d803a001a09fc1ef000d006e00d8006817b02f400340498092001a09ec151000d04960928006826f434c59840df81be001a076c0ed000d015602a80068267434c0a68006809b0134003407d80fa001a097d0d32292001a034c069000d04b62e680068257001c86983e28253434c70741239862001a090cd41000d047e86991aa823b434c732411b85ba001a08cd0d31b25045e39c800681b7434c06d4113a1a636ba025c04b000d044686989b4821b434c723410b9fae001a083d311000d0416869899a820741f40034101a1a63dd2012c025000d03fe75d800681f7237400340f99cae001a07bcce1000d03d69fb800681e7336c00340f18e6e001a077c731000d03ae3b3800681cf1cac00340e58e2e001a070c715000d02ae8698a40812f19d40034089a1a60d32042c735000d0196397800680c70a743a5403d800e3aa401e4053a142001a01ec03d205a018c029901e80c7018c0328d3f1ab90196031803d205a0224891901480c7001c01e87150e761d240f74053812202146ae9401202900f68698007012e39542b8806517f6407c01e80192866014c6f78f4f033203842a181b90156154201ec00721a601945fd901f0ae2025c72a855f01821cbc0688d5d007a03940f6820d031e03bc0378add1562039c78f811d02861ed48a587c901d63b640e6914126de2edc03140eba1a603ac10640efa1a608340c78e55007a039c78f811d02861ed48a5885d1db203ae1c489be81cf06a43a540e5800e434c0328bfb203e15c47a780e5031e39940378b3081cb001c7a7809700ca2fec80f857101c20a9c003857100ca2fec80f8f4f01c2025c0688d5d01ca030439781af0e9503967a780f71caa00f46f7819901c206e46798ed90236478a070d0d31cca01bc52640d1aa020306874800680cb001c874800721a6019429a87150ae2025c2af80450cea5004051800d1aba36cc7bf814104f608f40018fe1155e2b6c8d58e0f1c3e0b4429380eb1c3a292a032c00721a615c404b804500fe1d9c87487390146019400c90e3028a0302032c0070ece1c546f480550eba1d7c22a8064812f001c87480070146025c9fc872b0a6e2fec33a86591dfa09da04bc53b27f2006200ac0070abe005439a801b1a3a025c7a540b7a4c202da066c571000d032ea0093f900fd027604e90ea800b00146e68097198502e6681800680033e0c7c680011f11023e04780b9209d023e0478d73000235ea05cd05b012e3612047c08f012a412202dc0b900b5021e043859d2789032600387150cea2dfc70040a7a04a4c8c6c980a68173340404b80b88027028c1a6804504aa1c0c009838b22022aba063d0d3041a04da027c04f000d02ce04d80b2816f42e403d407182ba4afa032c1eb257d011ea278b74803b105c33a86790e2a512c0f7864f0dfa2dd43a4838107121ec42fd817100ca1cd429f813d02520d340238349140a00741588071016d030e0488f62803b04f439a838907021d2420b867523560b4c00e80b6817b347468d809d1a3102de0518045130e2cdc0c18703053620745f3874680cb1c5433c83810e921cec29d80bd00ca0d1405189ef1c9a336a03bd0b900ee134a032c7490e2a1cec2b8867901861bdc81f84c50a6a3b8432c80651b4602da061c7490e2a1cec679838916fa0e142b8820d0cea36cc1c082f1018605c401b81330146009c0228b7513de1d041558dc91492290400b8a4a818700c4465816481833f847bf823d02ad02ee4ce92c080e3134403840af815e340404a80b9a0463c742be901c814f029c6b1406580ca355c04a901080cb00040478d58805301940278028816f40546ae8097203d02d638d88a48167027c00540af815e409a04cc0991f1a02547c440afa05e15f478f40ad8ece395c83e814f01ca))) (q (ReplayFast.packedGroup 5 0x29407680d7239a0202011c003000203dc0728007004a0c8401090930a7a1bf4313800101d6008a003c0030002008407b804f01d6039406c8b8707760494079825506821afc003853c8043000c00080f701d6039419280f303160b7c3298cd9223a053c010853900570944011c00f01e9008600180e5000203dc19280f30316447407c80210096203432980eb05be053c118822d0152151401281210d4e133c0dc40218006000407b832501e6194c07580e505be053c0c58231045a336466980a90a8a009408f82b1099e1a9a00ac00301d603941938b87004900361c481008003000c006800124ae028c042804f01d601d429a8015016602dc01189e105c604a405c90831d8e011404c823d0866044a00ac003000214d403a800d24ae105c051808501ca0054010810301e600949228257023e2782010c003009e03ac1d9832513c204a48418ec70042011200ac43300010036001800101ca14d4006806b0c56036405983210049000603a8000800b04f408840018006028c042804f01ca0c540008005026604646d18043002a01fc01280a5064a03fc27c85210162255a00ac003009e038c08c81330146021407580e50a6e00547288ed1021e3bf48419251006a0474766806f026d005600180e5080602b40114005800a0006001804f0146021407580e52436350c024812701960234a78808b002a034c012832502620114000823d273a044a002c7cf0009009602780eb0049008e001832504ae03ca00cc089000500160018081010a023a001c05300ea03040018053000a00645eb8022804b01c407c4023800a108c0028053000614d400c803111960304011803720820072011c43500090066002804f00a6026c017809f019e03742908535021603448658024800b030400180e50032001406f80f9008203ca00cc053013600bc04f80dd0216162c03d90cb00b5001600183bb0056058c016812316fa00140188ee3231d0016027806d0046006400183bb0182001437d80090c92029407f402381822fec02a852d000b03ac08b8003077600ac060804f01ca011c019802300aa02ec3639331000900ce001802b119603ac04980368057000c015801f006614bc05a802d24ca150a016c0c1000603f45c68002804b02bc02c4015a4ae00e2001c12300da0094029802d02d201d400180d501ae09c422e803b0a7601e400c8015023204344f7932300ba18a40738f248077014c012800301aa09c403a80d708ba00b401d4003804a00b408d805300ea000c620845b0077028c03980a68007014c0b4807502ea14ec01f845b0032005408c852109f2000c086402580a600b403a80e10076) (q (ReplayFast.packedGroup 4 0x1ffa006c00d0002001c2a2400f8226005c62485a10155003602780091b6a028c00080eb00fa0084006800f1a5a0244033836f2106041419b400f8006000407b8009012e00840068ea7130e105c01480270e8201140278239027e4d6423b8389119600545f38012801b000400480f7080a0152004c0290012001c000804f015214fc297800f07760184006401580060c9c07c80eb01ca2e1c00080f7237a35847704009800e000407b80a1001e0114014802705f6028c1c580070002005411c830d102a205c8b9883d00122e1405440158006003c190804d01460ee4193804f000e008400080c701b6090404080150a7e50fc062401581d6018a007c00f002a03e40038021000246f412a853e802b000c01080e5060a0cbc1a4400f800e008400080e50df20d2400a80a8800f048c0034009a1b202aa003c00302ea334c02780070002008407b80eb01ca003c0a591cb00be014402b896b0dee1bec0048069027204b40168f4101fe067c04083e50561003e0ba8cd3000e000407b80e5003e0c142979303026a189c00e8616800f000401080f7000e002429e8023001e1a0405b8ea68047000407b800901ca14f40598627086e3012003c003000e000407b804f01d6039401280230a5a14e401681070056420c194402b800203ac015402da57e) (ReplayFast.packedGroup 2 0xc80210012000c753800101d601f46b58029000e486c002808d011600444c240078052009c3a0804f001236d4051804500060004075807d01ee025c6b5800d02520904003800f0036002a001c0030002002407b80e500aa1944208832101e5001e0008029000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42391 : (runProg 6 (evenMask 217) (s42391,get4 s42391 0) p42391).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [60] 0 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 36] [60] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 51] [57] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 34] [57] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 34] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h56 h64 h76 h84 h86 h90 h102 h106 h107 h110 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u118 := (R u126 (R u102 (R u86 Z2818 86) 102) 126)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s42391 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3519,(R Z7728 u52 52),(R u1 Z3 1)⟩,⟨Z798,(R Z4614 u107 107),Z798,Z798⟩,⟨(R u1 Z1678 1),(R Z5589 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u57 Z2518 57),(R Z7020 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R Z165 u12 12),Z3729,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1023,(R (R Z4799 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1846,(R Z6021 u52 52),Z1846,Z1846⟩,⟨(R (R Z2715 u84 84) u120 120),(R Z7170 u52 52),(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z344 7),Z3879,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1274 121),(R Z4944 u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2021 71),(R Z6769 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7288 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z637,(R Z4135 u84 84),Z637,Z637⟩,⟨(R u126 (R u86 Z1535 86) 126),(R (R Z5318 u90 90) u107 107),(R u126 (R u86 Z1535 86) 126),(R u126 (R u86 Z1535 86) 126)⟩,⟨Z2316,(R Z6872 u52 52),Z2316,Z2316⟩,⟨Z3326,(R (R Z7529 u28 28) u52 52),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3574,(R Z7750 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z825 1),Z4658,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u106 Z1740 106),Z5648,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2584 u52 52),Z7061,(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u86 Z1107 86),(R (R Z4821 u12 12) u76 76),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1862,(R Z6559 u28 28),Z1862,Z1862⟩,⟨(R (R Z2766 u118 118) u125 125),Z7195,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z3978 u12 12) u76 76) u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1368,Z4983,Z1368,Z1368⟩,⟨(R Z2081 u120 120),(R Z6791 u52 52),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R (R Z3092 u52 52) u64 64),(R (R Z7360 u28 28) u52 52),(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z4278 u90 90) u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1581,(R Z5361 u90 90),Z1581,Z1581⟩,⟨(R u62 Z2364 62),Z6892,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3375,(R Z7590 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3617,Z7787,(R u1 Z39 1)⟩,⟨(R Z885 u22 22),(R (R Z4738 u12 12) u76 76),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1770,Z5696,Z1770,Z1770⟩,⟨Z2632,Z7102,Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z3809,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1139 7),(R (R Z4845 u12 12) u76 76),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1902 102),Z6731,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨Z2863,Z7223,Z2863,Z2863⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4016 u12 12) u76 76) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1389,Z5032,Z1389,Z1389⟩,⟨(R (R u106 Z2186 106) u122 122),Z6815,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7434 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z704 u110 110),Z4363,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1614,Z5447,Z1614,Z1614⟩,⟨(R Z2449 u107 107),Z6912,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3425,(R Z7616 u52 52),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3656,Z7837,(R u65 Z71 65)⟩,⟨Z943,(R (R (R Z4761 u12 12) u76 76) u84 84),Z943,Z943⟩,⟨Z1818,Z5824,Z1818,Z1818⟩,⟨Z2656,Z7147,Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3854,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1175 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u7 Z1984 7),Z6748,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2940 57),Z7260,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4050 u84 84),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R Z1470 u30 30),(R Z5121 u84 84),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2247,(R Z6845 u28 28),Z2247,Z2247⟩,⟨(R u127 (R Z3260 u125 125) 127),(R Z7466 u52 52),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨(R u71 Z742 71),Z4462,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1650,Z5513,Z1650,Z1650⟩,⟨Z2487,Z6975,Z2487,Z2487⟩,⟨Z3470,(R Z7692 u28 28),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3525,(R Z7737 u28 28),(R u1 Z7 1)⟩,⟨(R Z805 u76 76),Z4628,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u65 Z1694 65),Z5596,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2541 121),Z7038,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R Z190 u84 84),Z3737,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1049,(R (R Z4805 u12 12) u76 76),Z1049,Z1049⟩,⟨Z1850,Z6073,Z1850,Z1850⟩,⟨Z2719,(R Z7178 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u71 Z364 71),Z3899,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1280 121),Z4952,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2035,Z6774,Z2035,Z2035⟩,⟨(R u57 Z3021 57),Z7299,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z649,(R (R Z4154 u84 84) u107 107),Z649,Z649⟩,⟨(R u126 (R u86 Z1546 86) 126),(R (R Z5331 u90 90) u107 107),(R u126 (R u86 Z1546 86) 126),(R u126 (R u86 Z1546 86) 126)⟩,⟨Z2321,(R Z6879 u52 52),Z2321,Z2321⟩,⟨Z3335,(R Z7550 u52 52),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3593,(R Z7755 u28 28),(R u65 Z27 65)⟩,⟨(R u65 Z845 65),Z4675,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5675 u107 107),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2590,Z7074,Z2590,Z2590⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3778,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u86 Z1114 86),(R (R (R Z4829 u12 12) u76 76) u107 107),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1867,(R Z6647 u52 52),Z1867,Z1867⟩,⟨(R Z2771 u125 125),(R Z7200 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z3988 u12 12) u76 76) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1374,(R Z4993 u107 107),Z1374,Z1374⟩,⟨(R u57 Z2099 57),Z6799,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3102,Z7379,Z3102,Z3102⟩⟩,⟨⟨Z681,(R Z4283 u90 90),Z681,Z681⟩,⟨Z1585,(R Z5391 u90 90),Z1585,Z1585⟩,⟨Z2406,Z6896,Z2406,Z2406⟩,⟨Z3382,(R Z7594 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3627,(R Z7801 u52 52),(R u1 Z43 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4744 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1788,(R Z5791 u107 107),Z1788,Z1788⟩,⟨Z2640,Z7121,Z2640,Z2640⟩⟩,⟨⟨(R u7 Z315 7),Z3825,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1146 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1923,Z6735,Z1923,Z1923⟩,⟨(R u127 Z2869 127),Z7241,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4022 u12 12) u76 76),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨Z2196,Z6825,Z2196,Z2196⟩,⟨(R u126 Z3203 126),(R Z7442 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4391,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5476 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2463,(R Z6922 u28 28),Z2463,Z2463⟩,⟨Z3441,(R Z7628 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3665,(R Z7849 u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z961,(R (R (R Z4766 u12 12) u76 76) u84 84),Z961,Z961⟩,⟨Z1823,Z5841,Z1823,Z1823⟩,⟨Z2660,Z7154,Z2660,Z2660⟩⟩,⟨⟨(R u71 Z332 71),Z3861,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u56 Z1191 56),(R (R Z4896 u12 12) u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R u7 Z1992 7),Z6752,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7268,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z545 u107 107),Z4067,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1476,(R Z5136 u84 84),Z1476,Z1476⟩,⟨(R (R Z2264 u12 12) u42 42),Z6852,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 (R u126 Z3293 126) 127),Z7479,(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩⟩,⟨⟨(R u71 Z749 71),Z4483,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1654,Z5524,Z1654,Z1654⟩,⟨Z2497,(R Z6990 u52 52),Z2497,Z2497⟩,⟨Z3489,Z7698,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3548,(R Z7741 u28 28),(R u1 Z14 1)⟩,⟨(R Z809 u76 76),Z4641,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u65 Z1701 65),Z5626,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2548 121),Z7045,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3742,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u86 Z1056 86),(R (R Z4809 u12 12) u76 76),(R u86 Z1056 86),(R u86 Z1056 86)⟩,⟨Z1854,Z6219,Z1854,Z1854⟩,⟨Z2740,Z7185,Z2740,Z2740⟩⟩,⟨⟨(R u71 Z368 71),Z3919,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1312 u28 28),Z4961,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2048,Z6780,Z2048,Z2048⟩,⟨(R u57 Z3034 57),(R Z7322 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z653,(R Z4168 u84 84),Z653,Z653⟩,⟨Z1558,(R Z5340 u90 90),Z1558,Z1558⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,⟨Z3351,(R Z7566 u52 52),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3606,(R (R Z7761 u28 28) u52 52),(R u65 Z31 65)⟩,⟨(R u65 Z853 65),Z4695,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u106 Z1753 106),Z5682,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z7080 u52 52),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3786,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R (R u86 Z1125 86) u118 118),(R (R Z4833 u12 12) u76 76),(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z1883,Z6715,Z1883,Z1883⟩,⟨Z2825,Z7210,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z3994 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1378,Z4997,Z1378,Z1378⟩,⟨(R u121 Z2126 121),Z6806,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3115,(R Z7409 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z689,(R Z4306 u90 90),Z689,Z689⟩,⟨Z1591,(R Z5403 u90 90),Z1591,Z1591⟩,⟨(R Z2426 u63 63),Z6900,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3388,Z7605,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3637,Z7812,(R u65 Z63 65)⟩,⟨Z924,(R (R Z4749 u12 12) u76 76),Z924,Z924⟩,⟨Z1792,(R Z5802 u107 107),Z1792,Z1792⟩,⟨Z2645,(R Z7126 u52 52),Z2645,Z2645⟩⟩,⟨⟨(R u71 Z319 71),Z3829,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1161 71),(R (R Z4876 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u102 Z1963 102),Z6740,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u56 Z2888 56),(R Z7246 u52 52),(R u56 Z2888 56),(R u56 Z2888 56)⟩⟩,⟨⟨Z509,(R (R Z4027 u12 12) u76 76),Z509,Z509⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5095 u84 84),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2204,Z6835,Z2204,Z2204⟩,⟨(R u127 Z3246 127),(R Z7449 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨(R u7 Z720 7),Z4408,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1637,Z5483,Z1637,Z1637⟩,⟨Z2472,Z6928,Z2472,Z2472⟩,⟨Z3447,(R Z7647 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3690,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z968 u84 84),(R (R (R Z4787 u12 12) u76 76) u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1831,Z5959,Z1831,Z1831⟩,⟨Z2664,Z7160,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z336 7),Z3866,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u86 Z1210 86),(R Z4913 u84 84),(R u86 Z1210 86),(R u86 Z1210 86)⟩,⟨(R u7 Z1997 7),Z6757,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2955 121),Z7273,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,Z4091,Z620,Z620⟩,⟨Z1487,(R Z5165 u84 84),Z1487,Z1487⟩,⟨(R u106 Z2280 106),Z6860,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨(R u126 Z3306 126),(R Z7499 u52 52),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z773,Z4495,Z773,Z773⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R Z2501 u110 110),(R Z6997 u28 28),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3501,Z7712,Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3566,(R Z7745 u28 28),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),Z4649,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1733 u38 38) u42 42),Z5632,(R (R Z1733 u38 38) u42 42),(R (R Z1733 u38 38) u42 42)⟩,⟨Z2560,Z7050,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3756,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1075,(R (R (R Z4817 u12 12) u76 76) u107 107),Z1075,Z1075⟩,⟨Z1858,(R Z6411 u28 28),Z1858,Z1858⟩,⟨Z2757,Z7191,Z2757,Z2757⟩⟩,⟨⟨Z387,(R (R Z3973 u12 12) u76 76),Z387,Z387⟩,⟨Z1358,Z4972,Z1358,Z1358⟩,⟨(R u102 Z2067 102),Z6786,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7346,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z663,(R Z4182 u84 84),Z663,Z663⟩,⟨(R Z1577 u63 63),(R Z5346 u90 90),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6888,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3357,Z7584,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,Z3613,Z7773,Z35⟩,⟨Z864,(R (R (R Z4733 u12 12) u76 76) u84 84),Z864,Z864⟩,⟨(R u106 Z1758 106),Z5688,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2613,Z7090,Z2613,Z2613⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3803,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1129,(R (R Z4841 u12 12) u76 76),Z1129,Z1129⟩,⟨Z1897,Z6724,Z1897,Z1897⟩,⟨(R u56 Z2832 56),(R Z7217 u28 28),(R u56 Z2832 56),(R u56 Z2832 56)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z3999 u12 12) u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1385,(R Z5022 u107 107),Z1385,Z1385⟩,⟨(R u106 Z2171 106),Z6810,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3119 u122 122),Z7416,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨(R Z700 u110 110),Z4342,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u127 Z1597 127),Z5424,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),(R Z6907 u28 28),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3415,Z7612,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3645,Z7824,(R u65 Z67 65)⟩,⟨Z938,(R (R (R Z4755 u12 12) u76 76) u84 84),Z938,Z938⟩,⟨Z1814,Z5818,Z1814,Z1814⟩,⟨Z2649,Z7140,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z324 71),Z3833,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1169 71),(R (R Z4881 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z6744,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7252 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z517 u12 12),(R (R Z4036 u12 12) u76 76),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1447,(R Z5107 u84 84),Z1447,Z1447⟩,⟨Z2209,(R Z6841 u28 28),Z2209,Z2209⟩,⟨(R u127 Z3256 127),Z7461,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4435 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1643,Z5495,Z1643,Z1643⟩,⟨(R Z2479 u64 64),Z6942,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3454,(R Z7688 u28 28),Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z160,Z3716,Z160,Z160⟩,⟨Z976,(R (R (R Z4793 u12 12) u76 76) u90 90),Z976,Z976⟩,⟨(R Z1842 u52 52),Z6001,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2700,(R Z7165 u52 52),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z340 7),Z3875,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1239 57),(R Z4938 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2013 71),Z6761,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z629,Z4103,Z629,Z629⟩,⟨(R Z1497 u125 125),(R Z5170 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2295,Z6866,Z2295,Z2295⟩,⟨Z3321,Z7518,Z3321,Z3321⟩⟩,⟨⟨(R Z780 u12 12),(R Z4599 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u1 Z1672 1),Z5564,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2506 u110 110),Z7016,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3509,(R Z7716 u52 52),Z3509,Z3509⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3521,(R Z7732 u52 52),(R u1 Z4 1)⟩,⟨Z799,(R Z4615 u107 107),Z799,Z799⟩,⟨Z1680,Z5590,Z1680,Z1680⟩,⟨(R u57 Z2524 57),Z7027,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R Z166 u12 12),Z3732,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R Z1044 u22 22),(R (R Z4800 u12 12) u76 76),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z1847,(R Z6023 u52 52),Z1847,Z1847⟩,⟨(R Z2716 u84 84),Z7173,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 Z361 71),Z3881,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1276 121),(R Z4945 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2022 71),Z6770,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7290 u52 52),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z644,(R Z4136 u84 84),Z644,Z644⟩,⟨(R u126 Z1536 126),(R Z5319 u90 90),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2318,Z6874,Z2318,Z2318⟩,⟨Z3327,(R Z7544 u52 52),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,(R Z7751 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z827 1),Z4659,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u106 (R u102 Z1743 102) 106),(R Z5672 u107 107),(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2585,Z7065,Z2585,Z2585⟩⟩,⟨⟨(R Z268 u22 22),Z3763,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u86 Z1108 86),(R (R Z4822 u12 12) u76 76),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1863,(R (R Z6563 u28 28) u52 52),Z1863,Z1863⟩,⟨(R (R Z2767 u118 118) u125 125),Z7197,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z3979 u12 12) u76 76) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1369,Z4984,Z1369,Z1369⟩,⟨Z2083,Z6793,Z2083,Z2083⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7370,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z4279 u90 90) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1582,(R (R Z5382 u90 90) u107 107),Z1582,Z1582⟩,⟨(R (R Z2370 u38 38) u42 42),Z6893,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3376,(R Z7591 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3618,Z7798,(R u1 Z40 1)⟩,⟨(R Z887 u22 22),(R (R Z4739 u12 12) u76 76),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1771,Z5703,Z1771,Z1771⟩,⟨Z2633,Z7103,Z2633,Z2633⟩⟩,⟨⟨(R u7 Z309 7),Z3822,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1141 7),(R (R Z4847 u12 12) u76 76),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1903 102),Z6732,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u127 Z2865 127),Z7224,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R (R Z4018 u12 12) u76 76),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨Z1390,Z5034,Z1390,Z1390⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R Z6816 u52 52),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R u62 Z3181 62),Z7436,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z705,Z4371,Z705,Z705⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5448,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2454,Z6913,Z2454,Z2454⟩,⟨Z3427,Z7623,Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z87,Z3658,Z7843,Z87⟩,⟨Z954,(R (R (R Z4762 u12 12) u76 76) u84 84),Z954,Z954⟩,⟨Z1819,Z5826,Z1819,Z1819⟩,⟨Z2657,Z7149,Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3858,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1182,(R (R Z4889 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u7 Z1986 7),Z6749,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2941 57),Z7262,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4051 u84 84),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),(R Z5130 u84 84),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2248,(R (R Z6846 u28 28) u52 52),Z2248,Z2248⟩,⟨(R u127 (R Z3261 u125 125) 127),Z7469,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨(R u71 Z745 71),Z4463,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1651,Z5514,Z1651,Z1651⟩,⟨Z2488,(R Z6982 u28 28),Z2488,Z2488⟩,⟨Z3471,(R Z7693 u28 28),Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R Z7738 u28 28),(R u1 Z9 1)⟩,⟨(R Z806 u76 76),Z4631,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u65 Z1695 65),(R Z5617 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2542 121),Z7040,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3738,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u86 Z1051 86),(R (R Z4806 u12 12) u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1851,Z6075,Z1851,Z1851⟩,⟨Z2722,Z7180,Z2722,Z2722⟩⟩,⟨⟨(R u71 Z365 71),(R Z3903 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1282 u90 90),Z4954,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u56 Z2036 56),Z6775,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R u57 Z3022 57),Z7300,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z650,(R (R Z4155 u84 84) u107 107),Z650,Z650⟩,⟨Z1553,(R Z5332 u90 90),Z1553,Z1553⟩,⟨Z2332,Z6880,Z2332,Z2332⟩,⟨Z3337,Z7557,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3594,(R (R Z7757 u28 28) u52 52),(R u65 Z28 65)⟩,⟨(R u65 Z847 65),Z4679,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1750 102),(R Z5678 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2596,Z7075,Z2596,Z2596⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3780,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u86 Z1116 86),(R (R Z4830 u12 12) u76 76),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1868,(R Z6683 u52 52),Z1868,Z1868⟩,⟨(R u62 (R u56 Z2774 56) 62),Z7202,(R u62 (R u56 Z2774 56) 62),(R u62 (R u56 Z2774 56) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3990 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1375,Z4994,Z1375,Z1375⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6801,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3105,Z7388,Z3105,Z3105⟩⟩,⟨⟨Z683,(R Z4286 u90 90),Z683,Z683⟩,⟨(R u127 Z1586 127),(R Z5395 u90 90),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2408,Z6897,Z2408,Z2408⟩,⟨Z3384,(R (R Z7595 u28 28) u52 52),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3632,Z7808,(R u1 Z44 1)⟩,⟨Z917,(R (R Z4745 u12 12) u76 76),Z917,Z917⟩,⟨Z1789,(R Z5794 u107 107),Z1789,Z1789⟩,⟨Z2642,Z7122,Z2642,Z2642⟩⟩,⟨⟨(R u7 Z316 7),Z3826,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1148 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u102 Z1951 102),Z6737,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2874 u120 120),Z7243,(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4023 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,Z5043,Z1427,Z1427⟩,⟨Z2198,(R Z6829 u28 28),Z2198,Z2198⟩,⟨(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R Z7445 u28 28),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4399,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1633,(R Z5479 u107 107),Z1633,Z1633⟩,⟨Z2465,Z6924,Z2465,Z2465⟩,⟨Z3443,(R Z7632 u52 52),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3666,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z964 u84 84),(R (R (R Z4784 u12 12) u76 76) u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1825,Z5855,Z1825,Z1825⟩,⟨Z2661,Z7155,Z2661,Z2661⟩⟩,⟨⟨(R u71 Z333 71),Z3862,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u56 Z1200 56),(R (R Z4899 u12 12) u76 76),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u7 Z1993 7),Z6753,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7269,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4076,Z599,Z599⟩,⟨Z1481,(R (R Z5157 u84 84) u107 107),Z1481,Z1481⟩,⟨(R (R Z2266 u12 12) u42 42),Z6856,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R Z7491 u28 28),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R u71 Z751 71),Z4484,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1655,Z5525,Z1655,Z1655⟩,⟨Z2498,(R Z6992 u28 28),Z2498,Z2498⟩,⟨Z3495,Z7707,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3550,(R Z7742 u28 28),(R u1 Z15 1)⟩,⟨(R Z810 u76 76),Z4642,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u65 Z1703 65),Z5627,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2550 121),Z7046,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3750,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u86 Z1058 86),(R (R Z4811 u12 12) u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z1855,Z6271,Z1855,Z1855⟩,⟨Z2741,(R Z7186 u52 52),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z369 71),(R Z3939 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4966,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R Z2052 u38 38),Z6782,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7325,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z654,(R Z4170 u84 84),Z654,Z654⟩,⟨Z1559,(R (R Z5343 u90 90) u107 107),Z1559,Z1559⟩,⟨(R (R Z2342 u110 110) u125 125),Z6885,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3352,(R Z7568 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3609,(R Z7763 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z4702,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5683,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R Z2610 u122 122),Z7082,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u86 Z290 86),Z3787,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R (R u86 Z1126 86) u118 118),(R (R Z4834 u12 12) u76 76),(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨(R Z1893 u38 38),Z6716,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u56 Z2826 56),Z7211,(R u56 Z2826 56),(R u56 Z2826 56)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z3995 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1379,Z4998,Z1379,Z1379⟩,⟨(R u121 Z2128 121),Z6807,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3116,Z7412,Z3116,Z3116⟩⟩,⟨⟨Z690,(R Z4307 u90 90),Z690,Z690⟩,⟨(R u127 Z1592 127),(R Z5406 u90 90),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R Z2427 u63 63),Z6902,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3390,Z7607,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3641,(R Z7813 u52 52),(R u65 Z64 65)⟩,⟨Z926,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z926,Z926⟩,⟨Z1797,(R Z5805 u107 107),Z1797,Z1797⟩,⟨Z2646,(R Z7130 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R u71 Z320 71),Z3830,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1163 71),(R (R Z4877 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R u102 Z1971 102) u110 110) u118 118),Z6741,(R (R (R u102 Z1971 102) u110 110) u118 118),(R (R (R u102 Z1971 102) u110 110) u118 118)⟩,⟨(R u56 Z2894 56),(R Z7248 u28 28),(R u56 Z2894 56),(R u56 Z2894 56)⟩⟩,⟨⟨Z512,(R (R Z4030 u12 12) u76 76),Z512,Z512⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5096 u84 84),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2206,(R Z6837 u52 52),Z2206,Z2206⟩,⟨(R u127 Z3247 127),(R Z7450 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨(R u7 Z722 7),Z4415,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1638,Z5486,Z1638,Z1638⟩,⟨(R Z2475 u64 64),(R Z6936 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3449,(R (R Z7650 u28 28) u52 52),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3691,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R (R (R Z4790 u12 12) u76 76) u90 90) u107 107),Z969,Z969⟩,⟨Z1833,Z5961,Z1833,Z1833⟩,⟨Z2665,(R Z7161 u52 52),Z2665,Z2665⟩⟩,⟨⟨(R u7 Z337 7),Z3868,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u86 Z1222 86),(R Z4914 u84 84),(R u86 Z1222 86),(R u86 Z1222 86)⟩,⟨(R u71 Z2007 71),Z6758,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2956 121),Z7274,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,Z4094,Z621,Z621⟩,⟨Z1490,(R Z5166 u84 84),Z1490,Z1490⟩,⟨(R u106 Z2282 106),(R Z6861 u52 52),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3317,(R Z7512 u28 28),Z3317,Z3317⟩⟩,⟨⟨Z774,Z4508,Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z5553 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2502 u110 110),(R Z6998 u28 28),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3503,Z7713,Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3568,(R (R Z7746 u28 28) u52 52),(R u65 Z19 65)⟩,⟨(R u1 Z819 1),Z4650,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1734 u38 38) u42 42),Z5633,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2570,Z7055,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3757,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u86 Z1103 86),(R (R Z4818 u12 12) u76 76),(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z1859,(R Z6443 u52 52),Z1859,Z1859⟩,⟨Z2758,(R Z7192 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z3974 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1361,Z4973,Z1361,Z1361⟩,⟨(R u102 Z2069 102),Z6788,(R u102 Z2069 102),(R u102 Z2069 102)⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z7354 u28 28),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z665,(R Z4254 u90 90),Z665,Z665⟩,⟨(R Z1578 u63 63),(R Z5355 u90 90),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3359,(R Z7586 u52 52),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3614,Z7776,(R u1 Z36 1)⟩,⟨Z873,(R (R (R Z4735 u12 12) u76 76) u90 90),Z873,Z873⟩,⟨Z1765,Z5689,Z1765,Z1765⟩,⟨Z2625,Z7096,Z2625,Z2625⟩⟩,⟨⟨(R u7 Z304 7),Z3805,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),(R (R Z4842 u12 12) u76 76),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1898 102),Z6726,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨Z2838,Z7219,Z2838,Z2838⟩⟩,⟨⟨Z436,(R (R Z4002 u12 12) u76 76),Z436,Z436⟩,⟨Z1386,(R Z5023 u107 107),Z1386,Z1386⟩,⟨(R u106 Z2177 106),Z6811,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z3120 u122 122),Z7418,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨(R Z701 u110 110),Z4346,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u127 Z1598 127),Z5435,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),Z6909,(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3417,Z7613,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3647,(R Z7825 u52 52),(R u65 Z68 65)⟩,⟨Z940,(R (R (R Z4756 u12 12) u76 76) u84 84),Z940,Z940⟩,⟨(R Z1815 u107 107),Z5819,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2651,Z7141,Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3835,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1171 71),(R (R Z4883 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R u102 Z1976 102) u110 110) u118 118),Z6745,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R u102 Z1976 102) u110 110) u118 118)⟩,⟨(R (R u56 (R Z2904 u52 52) 56) u64 64),(R Z7253 u28 28),(R (R u56 (R Z2904 u52 52) 56) u64 64),(R (R u56 (R Z2904 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R (R Z4042 u12 12) u76 76),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1458,(R Z5109 u84 84),Z1458,Z1458⟩,⟨Z2210,(R Z6842 u28 28),Z2210,Z2210⟩,⟨(R u127 Z3257 127),Z7463,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u71 Z736 71),Z4442,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1644,Z5497,Z1644,Z1644⟩,⟨(R Z2480 u64 64),(R Z6961 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3456,(R Z7689 u28 28),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3722,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z982,(R (R (R Z4794 u12 12) u76 76) u90 90),Z982,Z982⟩,⟨(R Z1843 u52 52),Z6003,(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2706,Z7166,Z2706,Z2706⟩⟩,⟨⟨(R u7 Z341 7),Z3876,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1242 57),(R Z4939 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2016 71),(R Z6762 u52 52),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2963 121),Z7283,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z631,Z4107,Z631,Z631⟩,⟨(R Z1498 u125 125),(R Z5172 u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2304,(R Z6867 u52 52),Z2304,Z2304⟩,⟨Z3322,(R Z7520 u52 52),Z3322,Z3322⟩⟩,⟨⟨Z782,(R Z4603 u107 107),Z782,Z782⟩,⟨(R u1 Z1674 1),Z5567,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2507,Z7017,Z2507,Z2507⟩,⟨Z3512,Z7723,Z3512,Z3512⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3522,(R Z7734 u28 28),(R u1 Z5 1)⟩,⟨Z800,Z4624,Z800,Z800⟩,⟨(R u65 Z1689 65),Z5591,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2535 121),Z7031,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3733,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R Z1046 u22 22),(R (R Z4801 u12 12) u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1848,Z6029,Z1848,Z1848⟩,⟨(R (R Z2717 u84 84) u120 120),Z7174,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z3895 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1277 121),(R Z4946 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2023 71),Z6772,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3018,Z7294,Z3018,Z3018⟩⟩,⟨⟨Z646,(R Z4142 u84 84),Z646,Z646⟩,⟨(R u126 (R u86 Z1541 86) 126),(R Z5320 u90 90),(R u126 (R u86 Z1541 86) 126),(R u126 (R u86 Z1541 86) 126)⟩,⟨Z2319,(R Z6876 u52 52),Z2319,Z2319⟩,⟨Z3328,Z7547,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3589,(R (R Z7752 u28 28) u52 52),(R u65 Z25 65)⟩,⟨(R u65 Z840 65),Z4666,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1744 102),(R Z5673 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R Z2586 u52 52),(R Z7066 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R Z269 u38 38),Z3775,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u86 Z1110 86),(R (R Z4824 u12 12) u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1864,Z6639,Z1864,Z1864⟩,⟨(R (R Z2769 u118 118) u125 125),Z7198,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z3980 u12 12) u76 76) u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1372,Z4985,Z1372,Z1372⟩,⟨(R u57 Z2095 57),Z6795,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7377,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z679,(R (R Z4280 u90 90) u107 107),Z679,Z679⟩,⟨(R u127 Z1583 127),(R (R Z5385 u90 90) u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2401,Z6894,Z2401,Z2401⟩,⟨Z3378,(R Z7592 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3619,Z7799,(R u1 Z41 1)⟩,⟨(R u86 Z897 86),(R (R (R Z4742 u12 12) u76 76) u107 107),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1773,(R Z5789 u107 107),Z1773,Z1773⟩,⟨(R Z2634 u52 52),Z7104,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z312 7),Z3823,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1143 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1905 102),Z6733,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2866 127),(R Z7225 u52 52),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R (R Z464 u12 12) u42 42),(R (R Z4019 u12 12) u76 76),(R (R Z464 u12 12) u42 42),(R (R Z464 u12 12) u42 42)⟩,⟨Z1391,Z5036,Z1391,Z1391⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6819 u28 28),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨(R u62 Z3191 62),Z7437,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4386 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5452,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2459,Z6914,Z2459,Z2459⟩,⟨Z3428,(R Z7625 u52 52),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z88,Z3661,(R Z7844 u52 52),Z88⟩,⟨Z956,(R (R (R Z4763 u12 12) u76 76) u84 84),Z956,Z956⟩,⟨Z1820,Z5833,Z1820,Z1820⟩,⟨Z2658,Z7152,Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3859,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1187,(R (R Z4890 u12 12) u76 76),Z1187,Z1187⟩,⟨(R u7 Z1987 7),Z6750,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2942 57),Z7265,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4058 u90 90),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1472 u30 30),(R Z5131 u84 84),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2250,(R Z6847 u28 28),Z2250,Z2250⟩,⟨(R u127 (R Z3263 u125 125) 127),Z7470,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4478 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1652,Z5515,Z1652,Z1652⟩,⟨Z2489,Z6984,Z2489,Z2489⟩,⟨Z3472,(R (R Z7695 u28 28) u52 52),Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3546,(R (R Z7739 u28 28) u52 52),(R u1 Z12 1)⟩,⟨(R Z807 u76 76),Z4632,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u65 Z1698 65),(R Z5619 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2544 121),Z7042,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u86 Z1053 86),(R (R Z4807 u12 12) u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z1852,Z6149,Z1852,Z1852⟩,⟨Z2735,Z7181,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z366 71),(R Z3911 u90 90),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4958,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u56 Z2038 56),Z6776,(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3032 57),Z7303,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z651,(R Z4160 u84 84),Z651,Z651⟩,⟨Z1554,(R Z5333 u90 90),Z1554,Z1554⟩,⟨Z2334,(R Z6881 u52 52),Z2334,Z2334⟩,⟨Z3339,(R Z7559 u52 52),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3595,(R Z7759 u28 28),(R u65 Z29 65)⟩,⟨(R u65 Z849 65),Z4686,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1751 102),Z5680,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2602,Z7077,Z2602,Z2602⟩⟩,⟨⟨(R u86 Z287 86),Z3783,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u86 Z1119 86),(R (R Z4831 u12 12) u76 76),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1870,Z6713,Z1870,Z1870⟩,⟨(R u62 Z2777 62),Z7204,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z3992 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1376,Z4995,Z1376,Z1376⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6802,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3106,Z7398,Z3106,Z3106⟩⟩,⟨⟨Z684,(R Z4291 u90 90),Z684,Z684⟩,⟨(R u127 Z1588 127),(R Z5397 u90 90),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2423,Z6898,Z2423,Z2423⟩,⟨Z3385,(R Z7596 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3633,Z7809,(R u1 Z45 1)⟩,⟨Z919,(R (R Z4746 u12 12) u76 76),Z919,Z919⟩,⟨Z1790,(R Z5796 u107 107),Z1790,Z1790⟩,⟨Z2643,Z7123,Z2643,Z2643⟩⟩,⟨⟨(R u7 Z317 7),Z3827,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1149 7),(R (R (R Z4872 u12 12) u76 76) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z1954 102),(R Z6738 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u56 Z2881 56),Z7244,(R u56 Z2881 56),(R u56 Z2881 56)⟩⟩,⟨⟨Z493,(R (R Z4025 u12 12) u76 76),Z493,Z493⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2200,Z6832,Z2200,Z2200⟩,⟨(R u127 Z3243 127),(R Z7446 u28 28),(R u127 Z3243 127),(R u127 Z3243 127)⟩⟩,⟨⟨(R u7 Z716 7),Z4403,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1634,Z5481,Z1634,Z1634⟩,⟨Z2467,Z6925,Z2467,Z2467⟩,⟨Z3445,(R Z7633 u28 28),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3670,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z966 u84 84),(R (R (R Z4785 u12 12) u76 76) u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1827,Z5858,Z1827,Z1827⟩,⟨Z2662,(R Z7156 u52 52),Z2662,Z2662⟩⟩,⟨⟨Z334,Z3863,Z334,Z334⟩,⟨(R u56 Z1202 56),(R Z4907 u84 84),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨(R u7 Z1995 7),(R Z6754 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),(R Z7270 u52 52),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z609,(R Z4086 u107 107),Z609,Z609⟩,⟨Z1484,(R (R Z5159 u84 84) u107 107),Z1484,Z1484⟩,⟨(R (R Z2268 u12 12) u42 42),Z6858,(R (R Z2268 u12 12) u42 42),(R (R Z2268 u12 12) u42 42)⟩,⟨(R u126 Z3302 126),Z7494,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z758,Z4492,Z758,Z758⟩,⟨Z1656,Z5526,Z1656,Z1656⟩,⟨Z2499,(R Z6994 u28 28),Z2499,Z2499⟩,⟨Z3498,Z7708,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3563,(R Z7743 u28 28),(R u1 Z16 1)⟩,⟨Z811,Z4643,Z811,Z811⟩,⟨(R u65 Z1704 65),Z5628,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2551 121),Z7048,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3752,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1064,(R (R Z4813 u12 12) u76 76),Z1064,Z1064⟩,⟨Z1856,Z6323,Z1856,Z1856⟩,⟨Z2743,Z7188,Z2743,Z2743⟩⟩,⟨⟨(R u71 Z370 71),Z3947,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1341,Z4967,Z1341,Z1341⟩,⟨(R u102 Z2057 102),(R Z6783 u28 28),(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R u121 Z3046 121),Z7328,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z656,(R Z4172 u84 84),Z656,Z656⟩,⟨Z1564,(R Z5344 u90 90),Z1564,Z1564⟩,⟨(R (R Z2344 u110 110) u125 125),Z6886,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3353,(R Z7578 u28 28),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3610,(R (R Z7764 u28 28) u52 52),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z4703,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5685,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R (R Z2611 u118 118) u122 122),Z7084,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R u102 Z291 102),Z3789,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R (R u86 Z1127 86) u118 118),(R (R Z4836 u12 12) u76 76),(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z1894 u38 38),Z6718,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u56 Z2828 56),Z7212,(R u56 Z2828 56),(R u56 Z2828 56)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z3996 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1381,Z5000,Z1381,Z1381⟩,⟨(R u106 Z2164 106),(R Z6808 u28 28),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3117,(R Z7413 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z692,Z4322,Z692,Z692⟩,⟨(R u127 Z1594 127),(R Z5422 u107 107),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2430 127),Z6904,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3412,Z7608,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3642,(R Z7821 u52 52),(R u65 Z65 65)⟩,⟨Z928,(R (R (R Z4753 u12 12) u76 76) u84 84),Z928,Z928⟩,⟨Z1803,(R Z5809 u107 107),Z1803,Z1803⟩,⟨Z2647,(R Z7132 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u71 Z321 71),Z3831,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1165 71),(R (R Z4878 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6742,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R (R u56 (R Z2899 u52 52) 56) u64 64),(R Z7249 u28 28),(R (R u56 (R Z2899 u52 52) 56) u64 64),(R (R u56 (R Z2899 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z4032 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5102 u84 84),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2207,(R Z6839 u28 28),Z2207,Z2207⟩,⟨(R u127 Z3254 127),(R (R Z7451 u28 28) u52 52),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u7 Z723 7),Z4423,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1640,Z5488,Z1640,Z1640⟩,⟨(R Z2477 u64 64),Z6938,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3451,Z7667,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3692,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z971,(R (R (R Z4791 u12 12) u76 76) u90 90),Z971,Z971⟩,⟨Z1836,Z5963,Z1836,Z1836⟩,⟨Z2694,Z7163,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z338 7),Z3873,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4915 u84 84),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u71 Z2010 71),Z6759,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2957 121),Z7275,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z625,Z4095,Z625,Z625⟩,⟨(R Z1495 u125 125),(R Z5167 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2285,Z6864,Z2285,Z2285⟩,⟨Z3318,Z7514,Z3318,Z3318⟩⟩,⟨⟨Z778,(R Z4594 u107 107),Z778,Z778⟩,⟨(R u1 Z1666 1),Z5559,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u110 110),(R (R Z6999 u28 28) u52 52),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3505,Z7714,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3570,(R Z7748 u28 28),(R u65 Z20 65)⟩,⟨(R u1 Z821 1),Z4654,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R Z1735 u38 38),Z5638,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2581 u52 52),(R Z7058 u28 28),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3759,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u86 Z1104 86),(R (R Z4819 u12 12) u76 76),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1860,(R Z6527 u52 52),Z1860,Z1860⟩,⟨Z2761,Z7193,Z2761,Z2761⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z3975 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1363 u28 28),Z4974,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u102 Z2071 102),Z6789,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3059 121),(R Z7355 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z670,(R Z4258 u90 90),Z670,Z670⟩,⟨(R Z1579 u63 63),(R Z5356 u90 90),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u62 Z2351 62),Z6890,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3372,(R Z7588 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3615,Z7777,(R u1 Z37 1)⟩,⟨Z879,(R (R Z4736 u12 12) u76 76),Z879,Z879⟩,⟨Z1767,Z5691,Z1767,Z1767⟩,⟨Z2629,(R Z7097 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z305 7),Z3806,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),(R (R Z4843 u12 12) u76 76),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1899 102),Z6727,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2851 u63 63),Z7220,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z440,(R (R Z4004 u12 12) u76 76),Z440,Z440⟩,⟨Z1387,Z5030,Z1387,Z1387⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),Z6813,(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7419,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z702 u110 110),Z4351,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1600,(R Z5445 u107 107),Z1600,Z1600⟩,⟨(R u127 Z2441 127),Z6910,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3422,Z7614,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3649,(R Z7828 u52 52),(R u65 Z69 65)⟩,⟨Z941,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z941,Z941⟩,⟨(R Z1816 u107 107),Z5821,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2652,(R Z7143 u52 52),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3839,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1172 71),(R (R Z4884 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1977,(R Z6746 u52 52),Z1977,Z1977⟩,⟨(R u57 Z2938 57),(R Z7254 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z519,(R (R Z4043 u12 12) u76 76),Z519,Z519⟩,⟨Z1461,(R Z5115 u84 84),Z1461,Z1461⟩,⟨Z2212,(R Z6843 u28 28),Z2212,Z2212⟩,⟨(R u127 (R Z3258 u125 125) 127),Z7464,(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨(R u71 Z739 71),Z4443,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1646,Z5501,Z1646,Z1646⟩,⟨Z2485,Z6964,Z2485,Z2485⟩,⟨Z3458,(R Z7690 u28 28),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3725,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R (R Z4795 u12 12) u76 76) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1844 u52 52),Z6005,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2713 u120 120),Z7167,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 Z342 7),Z3877,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1244 57),(R Z4940 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2018 71),Z6764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7284,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z632,Z4114,Z632,Z632⟩,⟨(R Z1499 u125 125),(R Z5313 u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,Z6868,Z2310,Z2310⟩,⟨Z3323,(R Z7524 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z783 u12 12),(R Z4604 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1675 1),Z5572,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u57 Z2509 57),Z7018,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3515,(R Z7725 u52 52),Z3515,Z3515⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3524,(R Z7736 u28 28),(R u1 Z6 1)⟩,⟨Z804,Z4627,Z804,Z804⟩,⟨(R u65 Z1692 65),Z5592,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2538 121),Z7037,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z189 u76 76),Z3735,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1047 u22 22),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z1047 u22 22),(R Z1047 u22 22)⟩,⟨Z1849,Z6031,Z1849,Z1849⟩,⟨(R (R Z2718 u84 84) u120 120),Z7175,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨(R u71 Z363 71),Z3898,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z4947 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2030,Z6773,Z2030,Z2030⟩,⟨(R u57 Z3020 57),(R Z7297 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z647,(R Z4144 u84 84),Z647,Z647⟩,⟨(R u126 Z1542 126),(R Z5322 u90 90),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2320,Z6878,Z2320,Z2320⟩,⟨Z3333,Z7548,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3591,(R Z7754 u28 28),(R u65 Z26 65)⟩,⟨(R u65 Z843 65),Z4667,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u106 Z1746 106),(R Z5674 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2589,(R Z7072 u28 28),Z2589,Z2589⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3776,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u86 Z1113 86),(R (R Z4826 u12 12) u76 76),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1866,(R Z6645 u52 52),Z1866,Z1866⟩,⟨(R (R Z2770 u118 118) u125 125),Z7199,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z3986 u12 12) u76 76) u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1373,Z4986,Z1373,Z1373⟩,⟨(R u57 Z2097 57),(R Z6796 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7378,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z680,(R Z4282 u90 90),Z680,Z680⟩,⟨Z1584,(R Z5390 u90 90),Z1584,Z1584⟩,⟨Z2402,Z6895,Z2402,Z2402⟩,⟨Z3380,(R Z7593 u28 28),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3620,Z7800,(R u1 Z42 1)⟩,⟨(R u86 Z909 86),(R (R Z4743 u12 12) u76 76),(R u86 Z909 86),(R u86 Z909 86)⟩,⟨Z1787,(R Z5790 u107 107),Z1787,Z1787⟩,⟨(R Z2635 u52 52),(R Z7105 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z314 7),Z3824,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1914,Z6734,Z1914,Z1914⟩,⟨(R u127 Z2868 127),Z7240,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u106 Z473 106),(R (R Z4020 u12 12) u76 76),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1392,Z5040,Z1392,Z1392⟩,⟨Z2194,Z6822,Z2194,Z2194⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7440,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4387 u107 107),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5475 u107 107),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2461,Z6919,Z2461,Z2461⟩,⟨Z3430,Z7627,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3663,Z7845,(R u7 (R u1 Z89 1) 7)⟩,⟨Z958,(R (R (R Z4764 u12 12) u76 76) u84 84),Z958,Z958⟩,⟨Z1822,Z5839,Z1822,Z1822⟩,⟨Z2659,Z7153,Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3860,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u56 Z1189 56),(R (R Z4892 u12 12) u76 76),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R u7 Z1990 7),Z6751,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2944 57),Z7267,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4059 u90 90),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1475,(R Z5134 u84 84),Z1475,Z1475⟩,⟨Z2259,Z6849,Z2259,Z2259⟩,⟨(R u127 (R u126 Z3291 126) 127),(R Z7472 u52 52),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨(R u71 Z748 71),Z4481,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1653,(R Z5523 u107 107),Z1653,Z1653⟩,⟨Z2490,Z6985,Z2490,Z2490⟩,⟨Z3475,(R Z7696 u28 28),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3547,(R Z7740 u28 28),(R u1 Z13 1)⟩,⟨Z808,Z4635,Z808,Z808⟩,⟨(R u65 Z1700 65),Z5625,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2547 121),(R Z7043 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z194,Z3741,Z194,Z194⟩,⟨(R u86 Z1054 86),(R (R Z4808 u12 12) u76 76),(R u86 Z1054 86),(R u86 Z1054 86)⟩,⟨Z1853,Z6151,Z1853,Z1853⟩,⟨Z2738,Z7183,Z2738,Z2738⟩⟩,⟨⟨(R u71 Z367 71),Z3915,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4959,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u56 Z2047 56),Z6779,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3033 57),Z7313,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z652,(R Z4162 u84 84),Z652,Z652⟩,⟨Z1556,(R Z5334 u90 90),Z1556,Z1556⟩,⟨Z2336,(R Z6883 u52 52),Z2336,Z2336⟩,⟨Z3341,Z7561,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R Z7760 u28 28),(R u65 Z30 65)⟩,⟨(R u65 Z851 65),Z4687,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u106 Z1752 106),Z5681,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2607 u118 118) u122 122),Z7079,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R u102 Z288 102),Z3784,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R (R u86 Z1124 86) u118 118),(R (R Z4832 u12 12) u76 76),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z1871,Z6714,Z1871,Z1871⟩,⟨(R u62 (R u56 Z2783 56) 62),Z7208,(R u62 (R u56 Z2783 56) 62),(R u62 (R u56 Z2783 56) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z3993 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1377,Z4996,Z1377,Z1377⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6804 u52 52),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3114,Z7400,Z3114,Z3114⟩⟩,⟨⟨Z686,(R Z4295 u90 90),Z686,Z686⟩,⟨Z1590,(R Z5398 u90 90),Z1590,Z1590⟩,⟨(R Z2425 u63 63),(R Z6899 u52 52),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3386,Z7598,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3635,(R Z7810 u52 52),(R u65 Z62 65)⟩,⟨Z922,(R (R Z4747 u12 12) u76 76),Z922,Z922⟩,⟨Z1791,(R Z5797 u107 107),Z1791,Z1791⟩,⟨Z2644,Z7124,Z2644,Z2644⟩⟩,⟨⟨(R u71 Z318 71),Z3828,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z1957 102),Z6739,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u56 Z2882 56),Z7245,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨Z506,(R (R Z4026 u12 12) u76 76),Z506,Z506⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5082 u84 84) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2202,Z6834,Z2202,Z2202⟩,⟨(R u127 Z3245 127),(R Z7448 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨(R u7 Z719 7),Z4407,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1635,Z5482,Z1635,Z1635⟩,⟨Z2469,Z6926,Z2469,Z2469⟩,⟨Z3446,Z7636,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3689,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z967 u84 84),(R (R (R Z4786 u12 12) u76 76) u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1829,Z5957,Z1829,Z1829⟩,⟨Z2663,Z7158,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z335 7),Z3864,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1203 u22 22),(R Z4909 u84 84),(R Z1203 u22 22),(R Z1203 u22 22)⟩,⟨(R u7 Z1996 7),Z6756,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2948 57),Z7272,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z615,(R Z4087 u107 107),Z615,Z615⟩,⟨Z1485,(R (R Z5160 u84 84) u107 107),Z1485,Z1485⟩,⟨(R u106 Z2279 106),Z6859,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨(R u126 Z3303 126),Z7497,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z761,Z4494,Z761,Z761⟩,⟨Z1657,Z5528,Z1657,Z1657⟩,⟨Z2500,(R Z6996 u28 28),Z2500,Z2500⟩,⟨Z3500,Z7709,Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3564,(R Z7744 u28 28),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),Z4644,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1712,Z5630,Z1712,Z1712⟩,⟨Z2556,Z7049,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3754,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1067,(R (R Z4814 u12 12) u76 76),Z1067,Z1067⟩,⟨Z1857,(R Z6409 u28 28),Z1857,Z1857⟩,⟨Z2744,Z7189,Z2744,Z2744⟩⟩,⟨⟨Z386,Z3955,Z386,Z386⟩,⟨Z1355,Z4971,Z1355,Z1355⟩,⟨(R u102 Z2058 102),Z6785,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u121 Z3048 121),Z7336,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z657,(R Z4176 u84 84),Z657,Z657⟩,⟨Z1574,(R Z5345 u90 90),Z1574,Z1574⟩,⟨(R (R Z2345 u110 110) u125 125),Z6887,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3355,Z7581,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3611,(R (R Z7766 u28 28) u52 52),(R u65 Z34 65)⟩,⟨Z859,Z4715,Z859,Z859⟩,⟨(R u102 Z1757 102),Z5687,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2612 u118 118) u122 122),Z7088,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3801,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R (R u86 Z1128 86) u118 118),(R (R (R Z4840 u12 12) u76 76) u107 107),(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R Z1895 u38 38),Z6719,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u56 Z2829 56),Z7216,(R u56 Z2829 56),(R u56 Z2829 56)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z3998 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1384,(R Z5021 u107 107),Z1384,Z1384⟩,⟨(R u106 Z2166 106),Z6809,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3118 u122 122),Z7415,(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z695,(R Z4335 u107 107),Z695,Z695⟩,⟨(R u127 Z1595 127),Z5423,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2431,Z6906,Z2431,Z2431⟩,⟨Z3413,Z7609,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3644,Z7823,(R u65 Z66 65)⟩,⟨Z935,(R (R (R Z4754 u12 12) u76 76) u84 84),Z935,Z935⟩,⟨(R Z1813 u107 107),Z5817,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2648,Z7138,Z2648,Z2648⟩⟩,⟨⟨(R u71 Z322 71),Z3832,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1167 71),(R (R Z4879 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R (R (R u102 Z1974 102) u110 110) u118 118),Z6743,(R (R (R u102 Z1974 102) u110 110) u118 118),(R (R (R u102 Z1974 102) u110 110) u118 118)⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R Z7250 u28 28),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩⟩,⟨⟨(R Z515 u12 12),(R (R Z4034 u12 12) u76 76),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5106 u84 84) u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2208,(R Z6840 u28 28),Z2208,Z2208⟩,⟨(R u127 Z3255 127),(R Z7452 u28 28),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u7 Z725 7),(R Z4434 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1642,Z5489,Z1642,Z1642⟩,⟨(R Z2478 u64 64),Z6939,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3452,Z7668,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨Z973,(R (R (R Z4792 u12 12) u76 76) u90 90),Z973,Z973⟩,⟨(R Z1839 u52 52),Z5975,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2695,Z7164,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z339 7),Z3874,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1235,(R Z4937 u90 90),Z1235,Z1235⟩,⟨(R u71 Z2012 71),Z6760,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2961 121),(R Z7276 u52 52),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z628,Z4099,Z628,Z628⟩,⟨(R Z1496 u125 125),(R Z5168 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2293 u76 76) u107 107),Z6865,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3319,Z7515,Z3319,Z3319⟩⟩,⟨⟨(R Z779 u12 12),(R Z4595 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1669 1),Z5560,(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R Z2504 u110 110),Z7002,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3506,Z7715,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3572,(R Z7749 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),Z4655,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1739 102),Z5639,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2582 u52 52),Z7060,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3760,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u86 Z1105 86),(R (R Z4820 u12 12) u76 76),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1861,(R Z6543 u28 28),Z1861,Z1861⟩,⟨Z2764,Z7194,Z2764,Z2764⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z3976 u12 12) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R Z1364 u28 28),Z4979,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2074,Z6790,Z2074,Z2074⟩,⟨Z3071,(R Z7357 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R Z675 u30 30),(R Z4263 u90 90),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1580,(R Z5357 u90 90),Z1580,Z1580⟩,⟨(R u62 Z2358 62),(R Z6891 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3373,(R Z7589 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3616,(R Z7780 u52 52),(R u1 Z38 1)⟩,⟨Z884,(R (R Z4737 u12 12) u76 76),Z884,Z884⟩,⟨Z1768,Z5694,Z1768,Z1768⟩,⟨Z2630,Z7100,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z306 7),Z3808,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1137 7),(R (R Z4844 u12 12) u76 76),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1900 102),(R Z6729 u52 52),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2862 127),Z7222,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z457,(R (R (R Z4014 u12 12) u76 76) u107 107),Z457,Z457⟩,⟨Z1388,Z5031,Z1388,Z1388⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6814,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7421 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z703 u110 110),Z4362,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1606,Z5446,Z1606,Z1606⟩,⟨(R u127 Z2443 127),Z6911,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3424,Z7615,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3651,(R Z7830 u52 52),(R u65 Z70 65)⟩,⟨Z942,(R (R (R Z4760 u12 12) u76 76) u84 84),Z942,Z942⟩,⟨(R Z1817 u107 107),Z5823,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2655,Z7145,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3840,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1174 71),(R (R Z4885 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u7 Z1981 7),Z6747,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2939 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z531,(R (R Z4044 u12 12) u76 76),Z531,Z531⟩,⟨(R Z1469 u30 30),(R Z5119 u84 84),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2242,(R Z6844 u28 28),Z2242,Z2242⟩,⟨(R u127 (R Z3259 u125 125) 127),Z7465,(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨(R u71 Z740 71),Z4451,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨Z2486,(R Z6969 u52 52),Z2486,Z2486⟩,⟨Z3469,(R Z7691 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z164,Z3727,Z164,Z164⟩,⟨(R (R Z996 u28 28) u52 52),(R (R (R Z4797 u12 12) u76 76) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1845,Z6007,Z1845,Z1845⟩,⟨(R (R Z2714 u84 84) u120 120),(R Z7168 u52 52),(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u7 Z343 7),Z3878,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1248 57),(R (R Z4943 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2019 71),Z6766,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7285 u52 52),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z635,(R Z4131 u84 84),Z635,Z635⟩,⟨(R u126 Z1530 126),(R Z5315 u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2313,Z6870,Z2313,Z2313⟩,⟨Z3325,(R Z7526 u28 28),Z3325,Z3325⟩⟩,⟨⟨Z788,(R Z4607 u107 107),Z788,Z788⟩,⟨(R u1 Z1677 1),Z5582,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u57 Z2512 57),Z7019,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3517,Z7727,Z3517,Z3517⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42391 ok42391)
